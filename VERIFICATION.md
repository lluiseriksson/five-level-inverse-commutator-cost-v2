# Verification Report — `ARR-2026-37B8R0QTA894GTFF` (v2)

- **Repository:** <https://github.com/lluiseriksson/five-level-inverse-commutator-cost-v2> (tag `v1.0.0`)
- **Canonical AIRR Record:** <https://airr.science/papers/ARR-2026-37B8R0QTA894GTFF/> (v2)
- **Canonical PDF:** `paper.pdf` (SHA-256: `0a6d0848d6435b7d504cbb2166e90c8a13d9d97abc81d83238b5bdc920252172`, 16 pages, 641032 bytes)
- **PDF Presentation Stamp:** `AIRR.SCIENCE  ·  ARR-2026-37B8R0QTA894GTFF v2  [Mathematical Physics]  6 Dec 2026` (14.5pt bold serif left-margin vertical stamp)

## 1. Standalone Lean 4.36.0 Formalization

Toolchain: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` (zero Mathlib, zero external imports).

Commands executed cleanly with exit code 0:
```bash
lean -DwarningAsError=true -o lean/FiveLevelInverseCommutatorV2.olean lean/FiveLevelInverseCommutatorV2.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
```

All 29 exported declarations compile with zero warnings, zero `sorry`, zero `native_decide`, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- General-$d$ & $d=3$: `partialSum_nonneg_of_antitone_traceless`, `weighted_shift_telescoping`, `d3_closed_formula_and_tax`
- $d=5$ Horn–LR enumeration & reflection: `hornTriplesD5_counts_by_r` (`15, 56, 56, 15`), `hornTriplesD5_count` (`142`), `lidskiiTriplesD5_count` (`56`), `weylLidskiiTriplesD5_count` (`68`), `table3_triples_membership_and_non_lidskii`, `reflectTriple5_preserves_horn`, `reflectTriple5_residual_identity_all_142`
- Twelve-facet lower bounds & exposure: `d5_table3_dual_identities_6`, `d5_table3_dual_identities_reflected_6`, `d5_table3_reflected_triples_in_horn`, `d5_twelve_facets_strictly_exposed`, `d5_cost_identities_all_6`
- Corrected Eq. (14) cone equivalence & 852 Horn reductions: `d5_dominance_cone_equivalence`, `d5_corrected_eq14_reverse`, `all_852_horn_farkas_multipliers_nonneg`, `d5_corrected_eq14_forward_all_852`, `d5_eq14_counterexamples_without_g_nonneg`
- Explicit extreme-ray 5x5 matrices: `d5_extreme_ray_9_matrix_exact`, `d5_extreme_rays_1_to_8_matrices_exact`
- Optimal rank, trace-norm tax, non-Lidskii obstruction & loop synthesis: `d5_optimal_rank_equals_max_inertia`, `d5_tax_bounds`, `d5_tax_balanced_inertia_subbound`, `d5_tax_lower_eq_iff`, `d5_tax_upper_eq_iff`, `d5_wl_obstruction_witnesses`, `three_kick_equilateral_constants`

## 2. AST-Audited Zero-Float SymPy Verifier & Test Suite

Commands executed cleanly with exit code 0:
```bash
python src/python/ast_zero_float_audit.py
python src/python/verify_five_level_v2.py
pytest -W error -v
```

Observed results:
- `ZERO_FLOAT_AST_CLEAN: verify_five_level_v2.py`
- `d=5` Horn triples: `142` (`15+56+56+15`), SHA-256 `9120fa475514cfcb1bbdb74737d8585af33bba0baf160be286bbd9f62ab187ba`
- `d=5` Lidskii triples: `56`; Weyl+Lidskii triples: `68`
- Distinct primitive extreme rays across `C_1..C_6`: `9` (all 9 realized by explicit 5x5 matrices verified symbolically)
- Nonzero rational Farkas multipliers across `C_1..C_6`: `2946`
- `pytest -W error -v`: `3 passed in 0.86s`

## 3. Independent Deterministic Numerical LP Campaign (Separated from Zero-Float Path)

Script: `src/python/generate_figures_and_lp.py` (SciPy/HiGHS, `N = 4096`, seed `20260811`):
- Max formula vs. 142-Horn LP discrepancy: `1.33e-15`
- Max primal Horn feasibility violation of `p = P_r g`: `8.88e-16`
- Sampled tax range: `[1.0080, 2.4995]` inside `[1, 5/2]`
- All 12 chambers densely populated: `[363, 378, 342, 270, 319, 331, 364, 444, 352, 280, 311, 342]`
- Weyl+Lidskii strict gap localization: `693/694` (`99.86%`) inside `C_3 union rho(C_3)` (max relative gap `8.82%`), `0/3402` outside `C_3 union rho(C_3)`.
