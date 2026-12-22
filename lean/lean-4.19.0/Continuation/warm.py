"""Schedule one isolated Lean frontend process per request."""
import heapq

from lean_worker import Worker


class Slot:
    """Owns the compiler process for one module."""

    def __init__(self, pool):
        self.pool = pool
        self.process = None

    def close(self):
        if self.process is not None:
            self.process.close()
            self.process = None

    def compile(self, name, root, source, staged, deps, out, timeout, memory, rss):
        self.process = Worker(self.pool.cmd, self.pool.root, self.pool.env)
        try:
            return self.process.run(name, root, source, staged, deps, out, timeout, memory, rss)
        finally:
            self.close()


class WarmPool:
    """Compatibility scheduler for the historical --warm interface."""

    def __init__(self, cmd, root, env, digest):
        self.cmd, self.root, self.env, self.digest = cmd, root, env, digest
        self.slots = set()

    def take(self, ready, pending, free, reserve, stagger):
        if pending and (stagger or free is None or free < reserve + 3072):
            return None
        _, name = heapq.heappop(ready)
        slot = Slot(self)
        self.slots.add(slot)
        return name, slot, True

    def release(self, slot):
        self.slots.remove(slot)

    def close(self):
        for slot in self.slots:
            slot.close()
        self.slots.clear()
