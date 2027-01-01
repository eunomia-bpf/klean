; Scalar intrinsics, freeze and pointer comparisons.
define i32 @bounds(i32 %x, i32 %y) {
entry:
  %a = call i32 @llvm.umin.i32(i32 %x, i32 %y)
  %b = call i32 @llvm.umax.i32(i32 %a, i32 7)
  %c = call i32 @llvm.smin.i32(i32 %b, i32 -1)
  %d = call i32 @llvm.smax.i32(i32 %c, i32 %y)
  ret i32 %d
}

define i32 @bits(i32 %x, i32 %y) {
entry:
  %a = call i32 @llvm.fshl.i32(i32 %x, i32 %y, i32 5)
  %b = call i32 @llvm.fshr.i32(i32 %a, i32 %x, i32 %y)
  %c = call i32 @llvm.bswap.i32(i32 %b)
  %d = call i32 @llvm.bitreverse.i32(i32 %c)
  %e = call i32 @llvm.ctpop.i32(i32 %d)
  %f = call i32 @llvm.ctlz.i32(i32 %e, i1 false)
  %g = call i32 @llvm.cttz.i32(i32 %f, i1 false)
  %h = call i32 @llvm.abs.i32(i32 %g, i1 false)
  ret i32 %h
}

define i1 @same(ptr %p, ptr %q) {
entry:
  %n = icmp eq ptr %p, null
  %e = icmp ult ptr %p, %q
  %r = or i1 %n, %e
  ret i1 %r
}

define i32 @frozen(i32 %x) {
entry:
  %f = freeze i32 %x
  %b = call i32 @bounds(i32 %f, i32 %x)
  ret i32 %b
}

; A true flag makes a zero operand poison.
define i32 @zero_poison(i32 %x) {
entry:
  %r = call i32 @llvm.ctlz.i32(i32 %x, i1 true)
  ret i32 %r
}

define i32 @min_poison(i32 %x) {
entry:
  %r = call i32 @llvm.abs.i32(i32 %x, i1 true)
  ret i32 %r
}

define i32 @flag_open(i32 %x, i1 %c) {
entry:
  %r = call i32 @llvm.cttz.i32(i32 %x, i1 %c)
  ret i32 %r
}

define i32 @frozen_undef() {
entry:
  %r = freeze i32 undef
  ret i32 %r
}

; A false assumption is undefined behaviour.
define i32 @assumes(i1 %c) {
entry:
  call void @llvm.assume(i1 %c)
  ret i32 0
}

declare i32 @llvm.umin.i32(i32, i32)
declare i32 @llvm.umax.i32(i32, i32)
declare i32 @llvm.smin.i32(i32, i32)
declare i32 @llvm.smax.i32(i32, i32)
declare i32 @llvm.fshl.i32(i32, i32, i32)
declare i32 @llvm.fshr.i32(i32, i32, i32)
declare i32 @llvm.bswap.i32(i32)
declare i32 @llvm.bitreverse.i32(i32)
declare i32 @llvm.ctpop.i32(i32)
declare i32 @llvm.ctlz.i32(i32, i1)
declare i32 @llvm.cttz.i32(i32, i1)
declare i32 @llvm.abs.i32(i32, i1)
declare void @llvm.assume(i1)
