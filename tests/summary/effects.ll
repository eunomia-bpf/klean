target datalayout = "e-p:64:64"

define internal i32 @count_bits(i32 %n) {
entry:
  %k = and i32 %n, 15
  ret i32 %k
}

; The shift count crosses both a return and an incoming phi edge.
define i32 @publish(ptr %p, i1 %choose, i32 %n) {
entry:
  %previous = load i32, ptr %p
  br i1 %choose, label %calc, label %join
calc:
  %k = call i32 @count_bits(i32 %n)
  br label %join
join:
  %amount = phi i32 [ %k, %calc ], [ 7, %entry ]
  %payload = shl nuw nsw i32 1, %amount
  store i32 %payload, ptr %p
  ret i32 %payload
}

; A poison store exists syntactically but the pointer is its own alias.
define i32 @identity_path(ptr %p, ptr %q) {
entry:
  %equal = icmp eq ptr %p, %p
  br i1 %equal, label %read, label %bad
bad:
  store i32 poison, ptr %q
  ret i32 0
read:
  %x = load i32, ptr %p
  ret i32 %x
}

define internal ptr @nonnull_value(i64 %n) {
entry:
  %small = and i64 %n, 7
  %addr = add nuw nsw i64 %small, 1
  %p = inttoptr i64 %addr to ptr
  ret ptr %p
}

define ptr @guarded_store(i64 %n, ptr %dest) {
entry:
  %p = call ptr @nonnull_value(i64 %n)
  %null = icmp eq ptr %p, null
  br i1 %null, label %bad, label %done
bad:
  store ptr poison, ptr %dest
  br label %done
done:
  ret ptr %p
}

; Every live successor after a store, including the loop, must stay marked.
define void @write_phase(ptr %p, i1 %again) {
entry:
  %word = load i32, ptr %p
  %value = freeze i32 %word
  br label %loop
loop:
  %v = phi i32 [ %value, %entry ], [ %v, %loop ]
  store i32 %v, ptr %p
  br i1 %again, label %loop, label %done
done:
  ret void
}

; Read order alone cannot discharge an untrusted payload.
define void @relay(ptr %p, ptr %q) {
entry:
  %raw = load i32, ptr %p
  store i32 %raw, ptr %q
  ret void
}

define void @unordered(ptr %p) {
entry:
  store i32 0, ptr %p
  %read = load i32, ptr %p
  ret void
}

; Repeating the block would perform a read after a write. The back edge
; is impossible for a defined register tested against itself.
define void @dead_backedge(ptr %p, ptr %q) {
entry:
  br label %body
body:
  %prior = load i32, ptr %p
  store i32 3, ptr %p
  %repeat = icmp ne ptr %q, %q
  br i1 %repeat, label %body, label %exit
exit:
  ret void
}
