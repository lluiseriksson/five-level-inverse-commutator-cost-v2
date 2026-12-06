"""AST-based static zero-float audit for exact symbolic verification scripts."""
from __future__ import annotations

import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {"numpy", "scipy", "matplotlib", "mpmath"}
FORBIDDEN_CALLS = {"float", "evalf", "N"}


def audit_file(path: Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden method .{node.func.attr}()")
    return violations


def main(argv: list[str]) -> int:
    target = Path(argv[1]) if len(argv) > 1 else Path(__file__).parent / "verify_five_level_v2.py"
    violations = audit_file(target)
    if violations:
        for v in violations:
            print(f"VIOLATION: {v}", file=sys.stderr)
        return 1
    print(f"ZERO_FLOAT_AST_CLEAN: {target.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
