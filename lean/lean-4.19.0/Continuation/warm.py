"""Schedule a bounded set of one-thread Lean processes by initializer order."""
import collections
import heapq
import subprocess

from lean_worker import Worker


class Slot:
    """Only the assigned compiler thread uses the slot until its future finishes."""

    def __init__(self, pool, profile):
        self.pool = pool
        self.profile = profile
        self.process = None

    def close(self):
        if self.process is not None:
            self.process.close()
            self.process = None

    def compile(self, name, source, staged, deps, out, timeout, memory, rss):
        if self.process is None:
            self.process = Worker(self.pool.cmd, self.pool.root, self.pool.env)
        status, peak = self.process.run(name, source, staged, deps, out, timeout, memory, rss)
        if status != "OK" or peak >= 5400 * 1024:
            self.close()
        return status, peak


class WarmPool:
    def __init__(self, plan, cmd, root, env, digest):
        self.cmd, self.root, self.env, self.digest = cmd, root, env, digest
        self.idle = []
        self.slots = set()
        roots = list(dict.fromkeys(["Init", *sorted(plan.remote)]))
        raw = subprocess.check_output([*cmd, "profiles", *roots], cwd=root, env=env, timeout=600)
        self.public = {}
        for line in raw.decode("utf8").splitlines():
            name, *profile = line.split("\t")
            self.public[name] = tuple(profile)
        if list(self.public) != roots:
            raise RuntimeError("invalid public initializer profiles")
        self.update(plan)

    def update(self, plan):
        # These predictions affect scheduling only. Lean checks the actual
        # ordered initializer list before reusing a process for any job.
        profiles = self.public.copy()
        unique = {}
        for name in plan.order:
            deps = ["Init", *plan.local[name][3]]
            seq = tuple(dict.fromkeys(k for d in deps for k in profiles[d]))
            profiles[name] = unique.setdefault(seq, seq)
        self.profiles = profiles

    def take(self, ready, pending, free, reserve, stagger):
        idle = {s.profile: s for s in self.idle}
        hit = min((item for item in ready if self.profiles[item[1]] in idle), default=None)
        if hit is not None:
            if pending and (free is None or free < reserve):
                self.evict()
                return None
            slot = idle[self.profiles[hit[1]]]
            self.idle.remove(slot)
            ready.remove(hit)
            heapq.heapify(ready)
            return hit[1], slot, False
        if self.idle:
            self.evict()
        if pending and (stagger or free is None or free < reserve + 3072):
            return None
        # Give the longest dependency chains a head start. Among nearly
        # equal chains prefer a busy group without an assigned compiler.
        counts = collections.Counter(self.profiles[name] for _, name in ready)
        running = collections.Counter(s.profile for s in self.slots if s not in self.idle)

        def rank(item):
            (height, index), name = item
            profile = self.profiles[name]
            # height is negative. A startup costs several warm jobs.
            return height - min(12, counts[profile]) + 21 * running[profile], index

        item = min(ready, key=rank)
        ready.remove(item)
        heapq.heapify(ready)
        slot = Slot(self, self.profiles[item[1]])
        self.slots.add(slot)
        return item[1], slot, True

    def release(self, slot):
        if slot.process is None:
            self.slots.remove(slot)
        else:
            self.idle.append(slot)

    def evict(self):
        slot = self.idle.pop(0)
        self.slots.remove(slot)
        slot.close()

    def close(self):
        for slot in self.slots:
            slot.close()
        self.slots.clear()
        self.idle.clear()
