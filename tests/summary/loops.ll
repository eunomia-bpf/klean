; Both initial edges matter. The longest path runs the loop three times.
define i8 @choose_trip_count(i1 %short) {
entry:
  br i1 %short, label %loop, label %long
long:
  br label %loop
loop:
  %i = phi i8 [ 1, %entry ], [ 3, %long ], [ %next, %loop ]
  %next = sub nuw i8 %i, 1
  %again = icmp ne i8 %next, 0
  br i1 %again, label %loop, label %done
done:
  ret i8 %next
}

; The second phi must see the old value of the first. Narrow register
; switches introduce a truncation on every visit in the emitted body.
define i8 @rotate_switch() {
entry:
  br label %loop
loop:
  %a = phi i8 [ 2, %entry ], [ %b, %loop ]
  %b = phi i8 [ 3, %entry ], [ %a, %loop ]
  switch i8 %b, label %loop [
    i8 2, label %done
  ]
done:
  ret i8 %a
}

; Neither a load result nor a successful store is required by the guard.
define void @copy_twice(ptr %src, ptr %dst) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %next, %loop ]
  %x = load i32, ptr %src
  store i32 %x, ptr %dst
  %next = add nuw i32 %i, 1
  %again = icmp ult i32 %next, 2
  br i1 %again, label %loop, label %done
done:
  ret void
}

; An opaque reply can keep the back edge feasible.
define void @poll_input(ptr %src) {
entry:
  br label %loop
loop:
  %busy = load i1, ptr %src
  br i1 %busy, label %loop, label %done
done:
  ret void
}

; The untaken edge leads to a cycle, even though the entry always returns.
define void @skip_cycle() {
entry:
  br i1 false, label %spin, label %done
spin:
  br label %spin
done:
  ret void
}

; A traversal with one short path and one infinite path cannot earn credit.
define void @optional_spin(i1 %stop) {
entry:
  br i1 %stop, label %done, label %spin
spin:
  br label %spin
done:
  ret void
}

; Overflow invalidates the candidate exit value.
define void @poison_count() {
entry:
  br label %loop
loop:
  %i = phi i8 [ 255, %entry ], [ %next, %loop ]
  %next = add nuw i8 %i, 1
  %again = icmp ne i8 %next, 0
  br i1 %again, label %loop, label %done
done:
  ret void
}
