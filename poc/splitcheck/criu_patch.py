#!/usr/bin/env python3
"""UNTRUSTED (the relay only moves jobs; it decides nothing). Patch the checkpoint tool (CRIU) before it is built:

    criu_patch.py <criu source folder>

At the end of a thaw CRIU lets every thread of every restored process go, one after another (PTRACE_DETACH). The
first thread let go runs at once; if it ends its whole process (a short-lived process that was about to exit),
the process's other threads are gone before CRIU reaches them, CRIU gets "No such process", calls the whole thaw a
failure, and kills the job (12-05, relay self-test, run 47501623222: "Unable to detach 400493: No such process").
A busy job always has such processes. The same is still in CRIU's development branch (12-05).

The change: first restore every thread's registers, then let them all go; a thread that is already gone by then
has done what its program did next, so "No such process" there is not a failure. Nothing else changes.
Exits 1 if the code to change is not found exactly once (a new CRIU version must be looked at again)."""
import os
import sys

OLD = """		for (i = 0; i < item->nr_threads; i++) {
			pid = item->threads[i].real;
			if (pid < 0) {
				pr_err("pstree item has invalid pid %d\\n", pid);
				continue;
			}

			if (arch_set_thread_regs_nosigrt(&item->threads[i])) {
				pr_perror("Restoring regs for %d failed", pid);
				return -1;
			}
			if (ptrace(PTRACE_DETACH, pid, NULL, 0)) {
				pr_perror("Unable to detach %d", pid);
				return -1;
			}
		}"""

NEW = """		/* relay patch (poc/splitcheck/criu_patch.py): registers of every thread first, then let them all go;
		 * a thread already gone (its process ended right after an earlier thread was let go) is not a failure */
		for (i = 0; i < item->nr_threads; i++) {
			pid = item->threads[i].real;
			if (pid < 0) {
				pr_err("pstree item has invalid pid %d\\n", pid);
				continue;
			}

			if (arch_set_thread_regs_nosigrt(&item->threads[i])) {
				pr_perror("Restoring regs for %d failed", pid);
				return -1;
			}
		}
		for (i = 0; i < item->nr_threads; i++) {
			pid = item->threads[i].real;
			if (pid < 0)
				continue;
			if (ptrace(PTRACE_DETACH, pid, NULL, 0)) {
				if (errno == ESRCH) {
					pr_warn("Thread %d ended before it was let go\\n", pid);
					continue;
				}
				pr_perror("Unable to detach %d", pid);
				return -1;
			}
		}"""


def main(src):
    path = os.path.join(src, "criu", "cr-restore.c")
    text = open(path).read()
    if text.count(OLD) != 1:
        sys.exit(f"criu_patch: the detach loop was not found exactly once in {path}; look at this CRIU version again")
    open(path, "w").write(text.replace(OLD, NEW))
    print("criu_patch: finalize_restore_detach patched")


if __name__ == "__main__":
    main(sys.argv[1])
