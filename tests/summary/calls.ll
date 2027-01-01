target datalayout = "e-p:64:64"

; Callee-first composition across three bodies, including a phi and
; a shift whose count is constrained only by the return summary.
define internal i32 @bounded(i32 %x) {
entry:
  %k = and i32 %x, 15
  ret i32 %k
}

define internal i32 @choose_count(i1 %use_input, i32 %x) {
entry:
  br i1 %use_input, label %input, label %fixed
input:
  %n = call i32 @bounded(i32 %x)
  br label %join
fixed:
  br label %join
join:
  %count = phi i32 [ %n, %input ], [ 7, %fixed ]
  ret i32 %count
}

define i32 @use_count(i1 %pick, i32 %x) {
entry:
  %k = call i32 @choose_count(i1 %pick, i32 %x)
  %shift = shl nuw nsw i32 1, %k
  %q = sdiv i32 %shift, -3
  %test = icmp eq i32 %q, 0
  br i1 %test, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}

; Definedness on every finite returning path, without assuming termination.
define internal i32 @even_step(i32 %x) {
entry:
  %end = icmp eq i32 %x, 0
  br i1 %end, label %stop, label %again
stop:
  ret i32 1
again:
  %n = sub i32 %x, 1
  %v = call i32 @odd_step(i32 %n)
  ret i32 %v
}

define internal i32 @odd_step(i32 %x) {
entry:
  %end = icmp eq i32 %x, 0
  br i1 %end, label %stop, label %again
stop:
  ret i32 0
again:
  %n = sub i32 %x, 1
  %v = call i32 @even_step(i32 %n)
  ret i32 %v
}

define i32 @recursive_client(i32 %x) {
entry:
  %v = call i32 @even_step(i32 %x)
  %test = icmp ne i32 %v, 0
  br i1 %test, label %a, label %b
a:
  ret i32 1
b:
  ret i32 0
}

; Poison in memory defeats this selector proof. Successful returns still
; satisfy a nonzero interval useful to a separate caller.
define internal i32 @divisor(ptr %p) {
entry:
  %test = load i1, ptr %p
  br i1 %test, label %a, label %b
a:
  ret i32 2
b:
  ret i32 9
}

define i32 @use_divisor(ptr %p, i32 %x) {
entry:
  %d = call i32 @divisor(ptr %p)
  %q = udiv i32 %x, %d
  %r = srem i32 %x, %d
  %test = icmp ne i32 %q, %r
  br i1 %test, label %a, label %b
a:
  ret i32 %q
b:
  ret i32 %r
}

declare i32 @unknown(i32)
declare i32 @llvm.umin.i32(i32, i32)

define i32 @unused_response(i32 %x) {
entry:
  %ignored = call i32 @unknown(i32 %x)
  %m = call i32 @llvm.umin.i32(i32 %x, i32 6)
  %v = and i32 %m, 7
  %product = mul nsw nuw i32 %v, 2
  %test = icmp ult i32 %product, 4
  br i1 %test, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}

define i32 @untrusted_response(i32 %x) {
entry:
  %v = call i32 @unknown(i32 %x)
  %test = icmp ne i32 %v, 0
  br i1 %test, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}

; A nonzero packed pointer survives the response conversion. This fact
; alone gives no permission to dereference it.
define internal ptr @nonzero_address(i64 %x) {
entry:
  %offset = and i64 %x, 63
  %address = sub nuw nsw i64 64, %offset
  %base = and i64 %address, 31
  %positive = add nuw nsw i64 %base, 1
  %p = inttoptr i64 %positive to ptr
  ret ptr %p
}

define i64 @use_address(i64 %x) {
entry:
  %p = call ptr @nonzero_address(i64 %x)
  %n = ptrtoint ptr %p to i64
  %r = urem i64 %x, %n
  %test = icmp ne i64 %r, 0
  br i1 %test, label %a, label %b
a:
  ret i64 %r
b:
  ret i64 %n
}

; The hardware binding is arbitrary. Neither a prior store to a syntactic
; stack slot nor a global declaration establishes a poison-free response.
@flag = internal constant i1 true

define void @stack_read() {
entry:
  %slot = alloca i1
  store i1 true, ptr %slot
  %v = load i1, ptr %slot
  br i1 %v, label %a, label %b
a:
  ret void
b:
  ret void
}

define void @constant_read() {
entry:
  %v = load i1, ptr @flag
  br i1 %v, label %a, label %b
a:
  ret void
b:
  ret void
}

; Only the callee summary bounds %field by [1,16]. The OR result
; interval [33,48] then puts the shift count below 64.
define i1 @packed_count(i32 %x) {
entry:
  %k = call i32 @bounded(i32 %x)
  %field = add nuw i32 %k, 1
  %packed = or disjoint i32 %field, 32
  %wide = zext i32 %packed to i64
  %bit = shl i64 1, %wide
  %test = icmp eq i64 %bit, 8589934592
  br i1 %test, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; A second caller shares the same return bound. Its selector also
; requires the narrower upper endpoint, independent of packed_count.
define i1 @shift_byte_pair(i32 %x) {
entry:
  %k = call i32 @bounded(i32 %x)
  %count = trunc i32 %k to i16
  %mask = shl i16 1, %count
  %test = icmp eq i16 %mask, 256
  br i1 %test, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Both ends of the quotient interval matter to the caller. Taking a
; remainder by a larger constant must retain the nonzero lower bound.
define internal i32 @quotient(i1 %pick, i1 %large) {
entry:
  %n = select i1 %large, i32 63, i32 5
  %d = select i1 %pick, i32 2, i32 5
  %q = udiv i32 %n, %d
  ret i32 %q
}

define i1 @use_quotient(i1 %pick, i1 %large, i32 %x) {
entry:
  %q = call i32 @quotient(i1 %pick, i1 %large)
  %count = urem i32 %q, 32
  %shift = lshr i32 %x, %q
  %r = urem i32 %shift, %count
  %test = icmp eq i32 %r, 0
  br i1 %test, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define internal i32 @remainder(i32 %x, i1 %pick) {
entry:
  %d = select i1 %pick, i32 7, i32 32
  %r = urem i32 %x, %d
  ret i32 %r
}

define i1 @use_remainder(i32 %x, i1 %pick) {
entry:
  %r = call i32 @remainder(i32 %x, i1 %pick)
  %bit = shl i32 1, %r
  %test = icmp eq i32 %bit, 1
  br i1 %test, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
