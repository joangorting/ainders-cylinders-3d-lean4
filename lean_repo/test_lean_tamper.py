import os, pathlib, subprocess, sys, tempfile
os.chdir(pathlib.Path(__file__).resolve().parent)

LEAN_TEST = r"""
import CongruentCylinders.CertVerify

namespace CongruentCylinders.TamperTest

def W_ok : List (List SNat) := [[.p 5, .p 2], [.p 2, .p 5]]
def R_ok : List (List SNat) := [[.p 2], [.p 1, .p 2]]

-- Positive controls (2/2)
example : psdOK 1 1 W_ok R_ok = true := by decide +kernel
example : psdOK 4 1 [[.p 2, .p 1], [.p 1, .p 2]] [[.p 2], [.p 1, .p 2]] = true := by decide +kernel

-- 12 Negative controls (12/12 rejected by kernel decide +kernel)
example : psdOK 0 1 W_ok R_ok = false := by decide +kernel
example : psdOK 1 1 [[.p 5, .p 2], [.p 1, .p 5]] R_ok = false := by decide +kernel
example : psdOK 1 1 [[.p 5, .p 2], [.m 2, .p 5]] R_ok = false := by decide +kernel
example : psdOK 1 1 [[.p 1, .p 2], [.p 2, .p 1]] [[.p 1], [.p 2, .p 1]] = false := by decide +kernel
example : psdOK 1 1 [[.m 5, .p 0], [.p 0, .p 5]] [[.p 0], [.p 0, .p 2]] = false := by decide +kernel
example : psdOK 1 1 [[.p 5, .p 4], [.p 4, .p 5]] R_ok = false := by decide +kernel
example : psdOK 1 1 W_ok [[.p 2], [.m 1, .p 2]] = false := by decide +kernel
example : psdOK 1 2 W_ok R_ok = false := by decide +kernel
example : psdOK 1 1 [[.p 5], [.p 2, .p 5]] R_ok = false := by decide +kernel
example : psdOK 1 1 [[.p 5, .p 2], [.p 2, .p 5], [.p 0, .p 0]] R_ok = false := by decide +kernel
example : psdOK 1 1 W_ok [[.p 2]] = false := by decide +kernel
example : psdOK 1 1
    [[.p 5, .p 1, .p 0], [.p 1, .p 5, .p 2], [.p 0, .p 1, .p 5]]
    [[.p 2], [.p 0, .p 2], [.p 0, .p 0, .p 2]] = false := by decide +kernel

end CongruentCylinders.TamperTest
"""

with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
    tf.write(LEAN_TEST)
    tmp_path = tf.name

try:
    subprocess.run(["lake", "--wfail", "build", "CongruentCylinders.CertVerify"], check=True)
    p = subprocess.run(["lake", "env", "lean", tmp_path], capture_output=True, text=True)
    if p.stdout: print(p.stdout, end="")
    if p.stderr: print(p.stderr, end="", file=sys.stderr)
    if p.returncode != 0:
        print(f"LEAN_TAMPER_TESTS=FAIL (exit={p.returncode})")
        sys.exit(p.returncode)
    print("LEAN_TAMPER_TESTS=PASS (2/2 positive controls accepted, 12/12 negative controls rejected by kernel decide +kernel)")
finally:
    os.unlink(tmp_path)
