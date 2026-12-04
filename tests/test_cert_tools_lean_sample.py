#!/usr/bin/env python3
"""端到端回归：把生成器产出的片段交给真实 Lean 编译。

默认跳过。设置下面两个环境变量后才会执行：

    CERT_TOOLS_UPSTREAM_MODULE  goldbach-proofs 里带证书辅助定义的那个模块
                                （Conjectures/Cuts/Taskbae69ead3f01988b1d051b0c.lean）
    CERT_TOOLS_LEAN_PROJECT     已构建好 Mathlib 的 goldbach-proofs/lean checkout，
                                且 `lake` 在 PATH 上

之所以用环境变量而不是固定路径：CI 上没有 Lean，这条检查不能进 CI；本地想验证
生成结果时再显式打开。跑一次大约十几秒（辅助定义里的 2236! 已在 olean 里）。

运行：
  python -m unittest discover -s tests -p test_cert_tools_lean_sample.py -v
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import cert_tools  # noqa: E402

UPSTREAM = os.environ.get("CERT_TOOLS_UPSTREAM_MODULE", "")
PROJECT = os.environ.get("CERT_TOOLS_LEAN_PROJECT", "")
HAVE_LEAN = (
    bool(UPSTREAM)
    and bool(PROJECT)
    and Path(UPSTREAM).is_file()
    and Path(PROJECT).is_dir()
    and shutil.which("lake") is not None
)

TOP = 402_000
LO = 400_000
HI = 402_000
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _helper_block() -> str:
    """Take the certificate helpers from the upstream module (read-only)."""
    lines = Path(UPSTREAM).read_text(encoding="utf-8", errors="replace").split("\n")[10:152]
    return "\n".join(lines).rstrip().replace("5000000", str(TOP))


def _sample_source() -> str:
    table = cert_tools.sieve(TOP)
    segments = cert_tools.plan(LO, HI, TOP, lambda a, b, d: cert_tools.valid(a, d) and b - a <= 500)
    # The helpers in this sample were retargeted to TOP, so the height obligation
    # in the emitted text is retargeted the same way; the emitted proof itself is
    # left untouched.
    body = cert_tools.emit_segments(segments, TOP, table, LO)
    body = body.replace("≤ 5000000", "≤ %d" % TOP).replace("private theorem", "theorem")
    return ("import Mathlib\n\n" + _helper_block() + "\n\n" + body
            + "\nend MertensSquareTailCert\n\n"
              "#print axioms MertensSquareTailCert.square_tail\n")


@unittest.skipUnless(HAVE_LEAN, "needs CERT_TOOLS_UPSTREAM_MODULE and CERT_TOOLS_LEAN_PROJECT")
class GeneratedLeanCompilesTest(unittest.TestCase):
    def test_generated_fragment_compiles_with_standard_axioms(self) -> None:
        project = Path(PROJECT)
        # A unique name inside the project: never clobbers an existing file, and the
        # `finally` block can only ever delete the file created here.
        fd, name = tempfile.mkstemp(prefix="_cert_tools_sample_", suffix=".lean", dir=str(project))
        os.close(fd)
        target = Path(name)
        try:
            target.write_text(_sample_source(), encoding="utf-8", newline="\n")
            proc = subprocess.run(
                ["lake", "env", "lean", target.name],
                cwd=str(project),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        finally:
            target.unlink(missing_ok=True)

        output = (proc.stdout or "") + (proc.stderr or "")
        self.assertEqual(proc.returncode, 0, output[-4000:])
        self.assertNotIn("sorryAx", output)
        listed = {name.strip() for name in output.split("depends on axioms:")[-1].strip().strip("[]").split(",")}
        self.assertTrue(listed, output[-2000:])
        self.assertTrue(listed <= STANDARD_AXIOMS, "unexpected axioms: %s" % sorted(listed - STANDARD_AXIOMS))


if __name__ == "__main__":
    unittest.main()
