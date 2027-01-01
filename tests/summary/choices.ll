target datalayout = "e-p:64:64"

define i32 @select_address(i1 %pick) {
entry:
  %p = select i1 %pick, ptr inttoptr (i64 4294967296 to ptr), ptr null
  %test = icmp eq ptr %p, null
  br i1 %test, label %zero, label %other
zero:
  ret i32 1
other:
  ret i32 0
}

define i32 @phi_address(i1 %pick) {
entry:
  br i1 %pick, label %left, label %right
left:
  br label %join
right:
  br label %join
join:
  %p = phi ptr [ inttoptr (i32 -1 to ptr), %left ], [ inttoptr (i64 -1 to ptr), %right ]
  %test = icmp eq ptr %p, inttoptr (i64 4294967295 to ptr)
  br i1 %test, label %equal, label %different
equal:
  ret i32 1
different:
  ret i32 0
}

define internal ptr @fixed_address() {
entry:
  ret ptr inttoptr (i128 18446744073709551623 to ptr)
}

define internal ptr @choose_address(i1 %pick) {
entry:
  %q = call ptr @fixed_address()
  %p = select i1 %pick, ptr %q, ptr inttoptr (i8 3 to ptr)
  %stable = freeze ptr %p
  ret ptr %stable
}

define i64 @use_choice(i1 %pick, i64 %x) {
entry:
  %p = call ptr @choose_address(i1 %pick)
  %n = ptrtoint ptr %p to i64
  %shift = lshr i64 %x, %n
  %rem = urem i64 %shift, %n
  %test = icmp eq i64 %rem, 0
  br i1 %test, label %zero, label %other
zero:
  ret i64 0
other:
  ret i64 %rem
}

define i32 @known_arm(i32 %x) {
entry:
  %c = and i1 false, false
  %n = select i1 %c, i32 poison, i32 5
  %shift = lshr i32 %x, %n
  %test = icmp eq i32 %shift, 0
  br i1 %test, label %zero, label %other
zero:
  ret i32 0
other:
  ret i32 %shift
}

define i64 @choose_count_in_block(i1 %pick, i64 %x) {
entry:
  %n = select i1 %pick, i64 1, i64 63
  br label %use
use:
  %shift = shl i64 %x, %n
  %test = icmp eq i64 %shift, 0
  br i1 %test, label %zero, label %other
zero:
  ret i64 0
other:
  ret i64 %shift
}
