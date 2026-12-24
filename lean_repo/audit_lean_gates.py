import glob, os, pathlib, re, subprocess, sys
os.chdir(pathlib.Path(__file__).resolve().parent)

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            nl = src.find('\n', i)
            if nl < 0:
                break
            out.append('\n')
            i = nl + 1
        elif src[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == '\n':
                out.append('\n')
            i += 1
    if depth != 0:
        raise RuntimeError('unclosed Lean block comment')
    return ''.join(out)

files = sorted(glob.glob("CongruentCylinders/*.lean")) + ["CongruentCylinders.lean", "Solution.lean"]
forbidden = [
    ("sorry", r'\bsorry\b'),
    ("admit", r'\badmit\b'),
    ("native_decide", r'\bnative_decide\b'),
    ("decide +native", r'\bdecide\s*\+native\b'),
    ("Float", r'\bFloat\b'),
    ("axiom", r'\baxiom\b'),
    ("unsafe", r'\bunsafe\b'),
    ("implemented_by", r'implemented_by'),
    ("extern", r'@\[extern'),
    ("debug.skipKernelTC", r'debug\.skipKernelTC'),
]

failed = False
for path in files:
    raw = open(path).read()
    clean = strip_comments(raw)
    for name, pat in forbidden:
        if re.search(pat, clean, flags=re.M):
            print(f"FAIL: forbidden token '{name}' found in {path}")
            failed = True
    if path == "Solution.lean" and re.search(r'\bimport\s+Challenge\b', clean):
        print("FAIL: Solution.lean imports Challenge!")
        failed = True

ch_clean = strip_comments(open("Challenge.lean").read())
df_clean = strip_comments(open("CongruentCylinders/Defs.lean").read())
syms = ["abbrev E", "def CylRot", "def CongruentPacking", "noncomputable def upperDensityCong",
        "noncomputable def deltaCong", "def BisectorShellNonpos", "noncomputable def evalMonoList"] + [
        f"def coeffs_{t}" for t in ['h3_4', 'h9_10', 'h1', 'h11_10', 'h5_4']]
for sym in syms:
    m1 = re.search(rf'({re.escape(sym)}\b.*?)(?=\n(?:abbrev|def|noncomputable|theorem|end)\b)', ch_clean, flags=re.S)
    m2 = re.search(rf'({re.escape(sym)}\b.*?)(?=\n(?:abbrev|def|noncomputable|theorem|end)\b)', df_clean, flags=re.S)
    if not m1 or not m2:
        print(f"FAIL: symbol '{sym}' missing in Challenge or Defs")
        failed = True
    elif re.sub(r'\s+', ' ', m1.group(1).strip()) != re.sub(r'\s+', ' ', m2.group(1).strip()):
        print(f"FAIL: symbol '{sym}' differs between Challenge and Defs!")
        failed = True

mn_clean = strip_comments(open("CongruentCylinders/Main.lean").read())
for thm in ['upper_bound_h3_4', 'upper_bound_h9_10', 'upper_bound_h1', 'upper_bound_h11_10', 'upper_bound_h5_4']:
    m1 = re.search(rf'(theorem\s+{thm}\b.*?):=', ch_clean, flags=re.S)
    m2 = re.search(rf'(theorem\s+{thm}\b.*?):=', mn_clean, flags=re.S)
    if not m1 or not m2:
        print(f"FAIL: theorem '{thm}' missing in Challenge or Main")
        failed = True
    elif re.sub(r'\s+', ' ', m1.group(1).strip()) != re.sub(r'\s+', ' ', m2.group(1).strip()):
        print(f"FAIL: theorem '{thm}' signature differs between Challenge and Main!")
        failed = True

try:
    # Rebuild project before axiom check so stale .olean objects cannot pass
    subprocess.check_output(["lake", "--wfail", "build", "CongruentCylinders", "Solution"], text=True, stderr=subprocess.STDOUT)
    out = subprocess.check_output(["lake", "env", "lean", "AxiomAudit.lean"], text=True, stderr=subprocess.STDOUT)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for thm in ["CongruentCylinders.deltaCong_le_of_cert", "CongruentCylinders.bisector_shell_reduction"] + [
            f"CongruentCylinders.{t}" for t in ['upper_bound_h3_4', 'upper_bound_h9_10', 'upper_bound_h1', 'upper_bound_h11_10', 'upper_bound_h5_4']]:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        if not m:
            print(f"FAIL: AxiomAudit missing '{thm}'")
            failed = True
        else:
            used = {x.strip() for x in m.group(1).split(",") if x.strip()}
            if not used.issubset(allowed):
                print(f"FAIL: '{thm}' uses non-standard axioms: {used - allowed}")
                failed = True
except Exception as e:
    print(f"FAIL: AxiomAudit execution error: {e}")
    failed = True

if failed:
    sys.exit(1)
print(f"STATIC_AND_AXIOM_LEAN_GATES=PASS ({len(files)} files checked, 0 sorry/admit/native_decide/Float/custom-axioms/skipKernelTC, Challenge==Defs==Main verbatim, standard axioms only)")
