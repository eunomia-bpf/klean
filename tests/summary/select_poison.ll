target datalayout = "e-p:64:64"

; A false condition selects the defined false arm, so the poison true
; arm does not make the result poison. The return is therefore exactly 7.
define i8 @select_false_poison() {
entry:
  %v = select i1 false, i8 poison, i8 7
  %t = icmp eq i8 %v, 7
  br i1 %t, label %yes, label %no
yes:
  ret i8 %v
no:
  ret i8 %v
}
