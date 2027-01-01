; The upper endpoint is strictly below the threshold for every input.
define internal i32 @masked_count(i32 %n) {
entry:
  %low = and i32 %n, 15
  %ok = icmp ult i32 %low, 16
  %count = select i1 %ok, i32 %low, i32 poison
  ret i32 %count
}

define i32 @shift_by_mask(i32 %x, i32 %n) {
entry:
  %count = call i32 @masked_count(i32 %n)
  %result = shl i32 %x, %count
  %zero = icmp eq i32 %result, 0
  br i1 %zero, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}

; Disjoint ranges force the false arm.
define i32 @away_from_zero(i32 %x) {
entry:
  %low = and i32 %x, 7
  %d = add nuw i32 %low, 1
  %zero = icmp eq i32 %d, 0
  %v = select i1 %zero, i32 poison, i32 %d
  %q = udiv i32 %x, %v
  %flag = icmp ne i32 %q, 0
  br i1 %flag, label %yes, label %no
yes:
  ret i32 %q
no:
  ret i32 0
}

; Signed order reverses the unsigned order across the sign bit.
define i8 @negative_byte(i8 %x) {
entry:
  %low = and i8 %x, 7
  %neg = or disjoint i8 %low, -128
  %negative = icmp slt i8 %neg, 0
  %flag = select i1 %negative, i1 true, i1 poison
  br i1 %flag, label %yes, label %no
yes:
  ret i8 %neg
no:
  ret i8 0
}

; The upper endpoint equals the threshold, so the poison arm is live.
define i1 @touching(i8 %x) {
entry:
  %low = and i8 %x, 7
  %ok = icmp ult i8 %low, 7
  %flag = select i1 %ok, i1 true, i1 poison
  br i1 %flag, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
