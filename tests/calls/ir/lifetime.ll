; Lifetime markers bind no callee and run no code.
define void @marked(ptr %p) {
entry:
  call void @llvm.lifetime.start.p0(i64 8, ptr %p)
  call void @llvm.lifetime.end.p0(i64 8, ptr %p)
  ret void
}

define void @bad_marked(ptr %p) {
entry:
  call void @llvm.lifetime.start.p0(i64 poison, ptr %p)
  ret void
}

declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture)
