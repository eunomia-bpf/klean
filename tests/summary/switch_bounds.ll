target datalayout = "e-p:64:64"

; Case 9 lies outside the mask and the four listed keys cover it, so neither
; the poisoned arm nor the default is reachable.
define internal i8 @masked_switch(i8 %x) {
entry:
  %k = and i8 %x, 3
  switch i8 %k, label %trap [
    i8 0, label %low
    i8 1, label %low
    i8 2, label %high
    i8 3, label %high
    i8 9, label %trap
  ]
low:
  ret i8 7
high:
  ret i8 8
trap:
  %b = udiv i8 1, 0
  %c = icmp ne i8 %b, 0
  br i1 %c, label %low, label %high
}

; Negative keys are the masked words 254 and 255.
define i8 @negative_keys(i8 %x) {
entry:
  %k = or i8 %x, -2
  switch i8 %k, label %trap [
    i8 -2, label %done
    i8 -1, label %done
  ]
done:
  ret i8 %k
trap:
  %b = udiv i8 1, 0
  %c = icmp ne i8 %b, 0
  br i1 %c, label %done, label %done
}

; The excluded default would return zero and void the caller's divisor.
define internal i8 @masked_divisor(i8 %x) {
entry:
  %k = and i8 3, %x
  switch i8 %k, label %zero [
    i8 0, label %low
    i8 1, label %low
    i8 2, label %high
    i8 3, label %high
  ]
low:
  ret i8 7
high:
  ret i8 8
zero:
  ret i8 0
}

define i1 @use_masked_divisor(i8 %x) {
entry:
  %d = call i8 @masked_divisor(i8 %x)
  %q = udiv i8 %x, %d
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Widening the counter must restore the poisoned arm.
define i1 @widened_switch(i1 %again) {
entry:
  br label %loop
loop:
  %n = phi i8 [ 0, %entry ], [ %next, %low ]
  switch i8 %n, label %low [
    i8 5, label %trap
  ]
low:
  %next = add i8 %n, 1
  br i1 %again, label %loop, label %done
done:
  ret i1 true
trap:
  %b = udiv i8 1, 0
  %c = icmp ne i8 %b, 0
  br i1 %c, label %done, label %done
}
