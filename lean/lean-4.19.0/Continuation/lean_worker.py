"""Single-flight, monitored transport for ReplayWorker.lean."""

import secrets
import subprocess
import threading
import time


class Worker:
    """A coordinator leases a worker to one module at a time and closes it on retirement."""

    def __init__(self, cmd, cwd, env):
        self.process = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def close(self):
        # Kill before closing pipes so a blocked read or write can finish.
        proc = self.process
        if proc.poll() is None:
            proc.kill()
        proc.wait()
        try:
            proc.stdin.close()
        except BrokenPipeError:
            pass
        proc.stdout.close()

    def run(self, name, root, source, staged, deps, out, timeout, memory, process_rss_kib):
        """Return the one-request worker result and observed peak KiB."""
        proc = self.process
        nonce = secrets.token_hex(16)
        fields = [nonce, name, str(root), str(source), str(staged), *deps]
        if any(any(ch in field for ch in "\r\n\t") for field in fields):
            out.write(b"Invalid worker request field.\n")
            return "ERROR", 0
        request = ("\t".join(fields) + "\n").encode("utf8")
        marker = f"JSP960_DONE\t{nonce}\t".encode("ascii")
        deadline = time.monotonic() + timeout
        done = threading.Event()
        peak_kib = 0
        stopped = ""

        def monitor():
            # Pipe reads and writes are blocking on Windows. Keep the deadline
            # and RSS checks independent of any compiler diagnostics.
            nonlocal peak_kib, stopped
            try:
                while True:
                    peak_kib = max(peak_kib, process_rss_kib(proc.pid))
                    delay = deadline - time.monotonic()
                    if delay <= 0:
                        stopped = f"timeout after {timeout}s"
                        break
                    if peak_kib > memory * 1024:
                        stopped = f"RSS {peak_kib / 1024:.1f} MiB exceeded configured {memory} MiB"
                        break
                    if done.wait(min(0.35, delay)):
                        return
            except Exception as exc:
                stopped = f"monitor failed: {exc}"
            if proc.poll() is None:
                proc.kill()

        watcher = threading.Thread(target=monitor)
        status = "ERROR"
        reason = "unexpected worker EOF"
        watcher.start()
        try:
            try:
                proc.stdin.write(request)
                proc.stdin.flush()
                for line in proc.stdout:
                    if line.startswith(marker):
                        result = line[len(marker):].rstrip(b"\r\n")
                        if status == "ERROR" and result in (b"OK", b"FAIL") and line.endswith(b"\n"):
                            status = result.decode("ascii")
                        else:
                            reason = "malformed worker response"
                            status = "ERROR"
                            break
                    else:
                        out.write(line)
                exit_code = proc.wait()
                if (status == "OK" and exit_code != 0) or (status == "FAIL" and exit_code != 1):
                    reason = f"worker exit status {exit_code} disagrees with the response"
                    status = "ERROR"
            except (OSError, ValueError) as exc:
                reason = f"worker I/O failed: {exc}"
        except BaseException:
            self.close()
            raise
        finally:
            done.set()
            watcher.join()
        if stopped or status == "ERROR":
            out.write(f"\nCompiler stopped: {stopped or reason}.\n".encode("utf8"))
            return "ERROR", peak_kib
        return status, peak_kib
