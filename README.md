# The Exact Five-Level Inverse Commutator Cost (`ARR-2026-37B8R0QTA894GTFF`, v2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical AIRR Record:** <https://airr.science/papers/ARR-2026-37B8R0QTA894GTFF/> (v2)  
**Companion Four-Level Paper:** <https://airr.science/papers/ARR-2026-3M1EEG1T689ADSMW/> (v2)  
**License:** Code & Lean 4 formalization MIT; manuscript CC-BY-4.0; metadata & data CC0-1.0.

## Summary

For any traceless Hermitian five-level target $F \in M_5(\mathbb{C})$, we determine in exact closed form
$$\kappa_5(F) := \inf\bigl\{\|A\|_{\mathrm{HS}}\|B\|_{\mathrm{HS}} : A = A^*,\; B = B^*,\; -i[A,B] = F\bigr\} = \max_{q \in Q} q \cdot g,$$
across twelve exposed Horn--Littlewood--Richardson facets, prove ten-chamber Lidskii--Wielandt sufficiency versus unique non-Lidskii localization to $(C_3, \rho C_3)$ via $(\{1,2,4\};\{1,2,4\};\{1,2,5\})$, establish the boundary-complete optimal rank law $\min \operatorname{rank} C = \max\{n_+(F), n_-(F)\}$, prove the sharp trace-norm tax interval $1 \le \kappa_5(F)/(\|F\|_1/2) \le 5/2$ with balanced-inertia ceiling $2$ and complete equality loci, and derive the balanced three-kick loop perimeter $\min S_2^2 = 12\sqrt{3}\,\kappa_5(F)$.

## Reproducibility

### 1. Standalone Zero-Mathlib Lean 4.36.0 Verification
```bash
lean -DwarningAsError=true -o lean/FiveLevelInverseCommutatorV2.olean lean/FiveLevelInverseCommutatorV2.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
```
All 29 exported declarations compile with zero `sorry`, zero warnings, zero `native_decide`, and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 2. AST-Audited Zero-Float SymPy Verifier & Test Suite
```bash
python src/python/ast_zero_float_audit.py
python src/python/verify_five_level_v2.py
pytest -W error -v
```

### 3. Independent Deterministic Numerical LP Campaign & Figures
```bash
python src/python/generate_figures_and_lp.py
```

### 4. Manuscript Compilation
```bash
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```
