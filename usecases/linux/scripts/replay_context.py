"""Optional serialization for callers sharing a build directory."""
from contextlib import contextmanager
import fcntl


@contextmanager
def replay_context(path):
    if path is None:
        yield
    else:
        with path.open("a") as guard:
            fcntl.flock(guard, fcntl.LOCK_EX)
            yield
