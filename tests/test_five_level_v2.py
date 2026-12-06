"""Pytest verification suite for ARR-2026-37B8R0QTA894GTFF (v2)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))

import ast_zero_float_audit
import verify_five_level_v2


def test_zero_float_ast_audit() -> None:
    target = ROOT / "src" / "python" / "verify_five_level_v2.py"
    violations = ast_zero_float_audit.audit_file(target)
    assert violations == [], f"AST zero-float violations: {violations}"


def test_exact_symbolic_certificates() -> None:
    report = verify_five_level_v2.run_all_checks()
    assert report["status"] == "PASS"
    assert report["d5_horn_triples"] == 142
    assert report["d5_horn_counts_by_r"] == {1: 15, 2: 56, 3: 56, 4: 15}
    assert report["d5_lidskii_triples"] == 56
    assert report["d5_weyl_lidskii_triples"] == 68
    assert report["distinct_extreme_rays_C1_to_C6"] == 9
    assert report["d3_horn_triples"] == 12


def test_numerical_campaign_summary_if_present() -> None:
    p = ROOT / "data" / "numerical_lp_audit.json"
    if not p.exists():
        return
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["n_samples"] == 4096
    assert data["max_formula_lp_abs_err"] < 1e-12
    assert data["max_primal_horn_violation"] < 1e-12
    assert all(c > 0 for c in data["chamber_counts"])
    assert data["wl_gap_outside_C3_pair"] == 0
    assert data["wl_gap_count"] > 0
