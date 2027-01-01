target datalayout = "e-p:64:64"

@ops = internal constant [2 x ptr] [ptr @first, ptr @second]
@mixed = internal constant [2 x ptr] [ptr @first, ptr @bad]

define internal i32 @first(i32 %x) {
entry:
  %a = and i32 %x, 127
  ret i32 %a
}

define internal i32 @second(i32 %x) {
entry:
  %a = call i32 @first(i32 %x)
  ret i32 %a
}

define internal i32 @bad(i32 %x) {
entry:
  ret i32 poison
}

define void @save_table(ptr %p, i64 %i, i32 %x) {
entry:
  %slot = getelementptr [2 x ptr], ptr @ops, i64 0, i64 %i
  %fp = load ptr, ptr %slot
  %a = call i32 %fp(i32 %x)
  %sum = add i32 %a, %x
  store i32 %sum, ptr %p
  ret void
}

define void @reject_mixed(ptr %p, i64 %i, i32 %x) {
entry:
  %slot = getelementptr [2 x ptr], ptr @mixed, i64 0, i64 %i
  %fp = load ptr, ptr %slot
  %a = call i32 %fp(i32 %x)
  store i32 %a, ptr %p
  ret void
}

define void @save_frozen(ptr %p, i32 %x) {
entry:
  %a = call i32 @bad(i32 %x)
  %v = freeze i32 %a
  store i32 %v, ptr %p
  ret void
}

define void @save_caller(ptr %p, i32 %x) {
entry:
  %v = xor i32 %x, 3
  %unused = call i32 @bad(i32 %x)
  br label %after
after:
  store i32 %v, ptr %p
  ret void
}

define void @reject_loaded(ptr %p, i32 %x) {
entry:
  %v = load i32, ptr %p
  %unused = call i32 @first(i32 %x)
  store i32 %v, ptr %p
  ret void
}

define internal i32 @left(i1 %stop) {
entry:
  br i1 %stop, label %done, label %again
done:
  ret i32 7
again:
  %v = call i32 @right(i1 true)
  ret i32 %v
}

define internal i32 @right(i1 %stop) {
entry:
  %v = call i32 @left(i1 %stop)
  ret i32 %v
}

define void @save_recursive(ptr %p, i1 %stop) {
entry:
  %v = call i32 @right(i1 %stop)
  store i32 %v, ptr %p
  ret void
}
