import ast
import sys
from pathlib import Path


def audit_file(path):
    tree = ast.parse(Path(path).read_text(encoding='utf-8'), filename=str(path))
    float_lits = 0
    float_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ('float', 'complex'):
            float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            true_divs += 1
    return float_lits, float_calls, true_divs


def main():
    targets = sys.argv[1:] or ['scripts/verify_zero_float.py']
    for t in targets:
        counts = audit_file(t)
        print(f"AST {t}: (float_lits, float_calls, true_divs) = {counts}")
        assert counts == (0, 0, 0), f"Nonzero float/div AST counts in {t}: {counts}"
    print("AST_ZERO_FLOAT_OK (0, 0, 0)")


if __name__ == '__main__':
    main()
