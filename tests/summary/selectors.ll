; Each body contains an actual dispatch. The input words are unconstrained.
define i32 @baseline(i32 %x) {
entry:
  %t = icmp eq i32 %x, 0
  br i1 %t, label %zero, label %nonzero
zero:
  ret i32 0
nonzero:
  ret i32 1
}

define i32 @masked_shift(i32 %x, i32 %n) {
entry:
  %count = and i32 %n, 31
  %v = shl i32 %x, %count
  %t = icmp ult i32 %v, 20
  br i1 %t, label %small, label %large
small:
  ret i32 1
large:
  ret i32 2
}

define i8 @guarded_count() {
entry:
  br label %loop
loop:
  %i = phi i8 [ 0, %entry ], [ %next, %body ]
  %again = icmp ult i8 %i, 127
  br i1 %again, label %body, label %done
body:
  %next = add nuw nsw i8 %i, 1
  br label %loop
done:
  ret i8 %i
}

define i32 @swap(i32 %x) {
entry:
  br label %loop
loop:
  %a = phi i32 [ 2, %entry ], [ %b, %loop ]
  %b = phi i32 [ 3, %entry ], [ %a, %loop ]
  %shifted = lshr i32 %x, %b
  %more = icmp eq i32 %shifted, %a
  br i1 %more, label %loop, label %done
done:
  ret i32 %b
}

define i32 @narrow_switch(i32 %x) {
entry:
  %n = and i32 %x, 7
  %s = add nuw nsw i32 %n, 1
  switch i32 %s, label %other [
    i32 2, label %pair
  ]
pair:
  ret i32 2
other:
  ret i32 0
}

define i32 @unknown_shift(i32 %x, i32 %n) {
entry:
  %v = shl i32 %x, %n
  %t = icmp ult i32 %v, 20
  br i1 %t, label %small, label %large
small:
  ret i32 1
large:
  ret i32 2
}

define i32 @poison_backedge() {
entry:
  br label %loop
loop:
  %ok = phi i1 [ true, %entry ], [ poison, %loop ]
  br i1 %ok, label %loop, label %end
end:
  ret i32 1
}

define i32 @extended_count(i8 %n, i32 %x) {
entry:
  %k = and i8 %n, 15
  %wide = sext i8 %k to i32
  %v = lshr i32 %x, %wide
  %positive = icmp ne i32 %v, 0
  br i1 %positive, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}

define i32 @offset(ptr %base, i64 %index) {
entry:
  %p = getelementptr i32, ptr %base, i64 %index
  %same = icmp eq ptr %p, %base
  br i1 %same, label %equal, label %different
equal:
  ret i32 0
different:
  ret i32 1
}

; The back edge fixes %next at 5. With mask 7 the test also exercises narrowing.
define i8 @bounded_cycle(i8 %limit) {
entry:
  br label %loop
loop:
  %n = phi i8 [ 0, %entry ], [ %next, %loop ]
  %low = and i8 %n, 10
  %next = add nuw nsw i8 %low, 5
  %amount = zext i8 %next to i16
  %shift = shl i16 1, %amount
  %small = trunc i16 %shift to i8
  %again = icmp ult i8 %small, %limit
  br i1 %again, label %loop, label %end
end:
  ret i8 %next
}

; [8,11] has a fixed high bit and two varying low bits. The packed
; denominator is in [12,15], including when the low bits are both zero.
define i8 @packed_divisor(i8 %x) {
entry:
  %bits = and i8 %x, 3
  %field = add nuw i8 %bits, 8
  %packed = or disjoint i8 4, %field
  %q = udiv i8 39, %packed
  %test = icmp eq i8 %q, 3
  br i1 %test, label %yes, label %no
yes:
  ret i8 1
no:
  ret i8 0
}

; The guard is the constant true on the first visit. The back edge changes %i,
; so widening must restore the exit edge.
define i8 @changing_guard() {
entry:
  br label %loop
loop:
  %i = phi i8 [ 0, %entry ], [ %next, %body ]
  %again = icmp ult i8 %i, 4
  br i1 %again, label %body, label %done
body:
  %next = add nuw nsw i8 %i, 1
  br label %loop
done:
  ret i8 %i
}

; %bit stays zero around the loop, so no execution enters %dead.
define i8 @dead_arm(i8 %limit) {
entry:
  br label %loop
loop:
  %i = phi i8 [ 0, %entry ], [ %bit, %next ], [ 0, %dead ]
  %bit = and i8 %i, 0
  %zero = icmp eq i8 %bit, 0
  br i1 %zero, label %next, label %dead
next:
  %again = icmp ult i8 %bit, %limit
  br i1 %again, label %loop, label %end
dead:
  br i1 poison, label %loop, label %end
end:
  ret i8 0
}

define i32 @dead_case(i32 %x) {
entry:
  %n = and i32 %x, 0
  switch i32 %n, label %dead [
    i32 0, label %live
  ]
live:
  ret i32 0
dead:
  br i1 poison, label %live, label %live
}
