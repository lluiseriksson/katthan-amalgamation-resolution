# Complete Resolution of Katthan's Lattice Amalgamation Conjecture

**Author:** Lluis Eriksson
**Target:** Lukas Katthan, *Stanley depth and simplicial spanning trees*, *Journal of Algebraic Combinatorics* 42 (2015), no. 2, 507-536, doi:10.1007/s10801-015-0589-y (`arXiv:1410.3666v2`, Conjecture 8.3 / `conj:amal`).
**License:** MIT

## Summary

For finite atomistic lattices $L_2 \subseteq L_1$ (with $L_2$ a bounded $0,1$-sublattice of $L_1$) satisfying $\operatorname{spdim}_{\mathbb{Q}}(L_2) < \operatorname{spdim}_{\mathbb{Q}}(L_1)$:

1. **Positive threshold ($p \le 2$):** If $\operatorname{spdim}_{\mathbb{Q}}(L_1) \ge 2$ and $L_2 = \{\hat{0}_{L_1}, \hat{1}_{L_1}\} \cong B_1$, then $\operatorname{spdim}_{\mathbb{Q}}(L_1 \# B_1) = \operatorname{spdim}_{\mathbb{Q}}(L_1)$ unconditionally. In particular, Conjecture 8.3 holds whenever $p = \operatorname{spdim}_{\mathbb{Q}}(L_1) \le 2$.
2. **Counterexample at $p = 3$:** The strictly atomistic pair $L_2^{\mathrm{ab}} \subseteq L_1^{\mathrm{ab}}$ ($|L_2^{\mathrm{ab}}| = 9$, $|L_1^{\mathrm{ab}}| = 24$, $|L_1^{\mathrm{ab}} \# L_2^{\mathrm{ab}}| = 33$, all three finite atomistic) yields $\operatorname{spdim}_{\mathbb{Q}}: 2 < 3 < 4$, with a six-step obstruction proof on a five-face core.
3. **Disproof for all $p \ge 3$:** Taking Cartesian products with Boolean lattices $B_{p-3}$ yields finite atomistic bounded $0,1$-sublattice counterexamples with $\operatorname{spdim}_{\mathbb{Q}}: p - 1 < p < p + 1$ for every integer $p \ge 3$.
4. **Six-variable non-atomistic witness:** The underlying $K_{2,3}$ pair $(L_1^{\mathrm{base}}, L_2^{\mathrm{base}})$ ($|L_1| = 22$, $|L_2| = 7$, $|L_1 \# L_2| = 29$) gives a three-step obstruction proof with $\operatorname{spdim}_{\mathbb{Q}}: 2 < 3 < 4$.

## Verification Layers

- `scripts/check_ast.py scripts/verify_zero_float.py`: AST audit `(0, 0, 0)` (no float literals, float/complex calls, or true division `/`).
- `scripts/verify_zero_float.py`: exact integer/SymPy verification of lattice axioms, atomisticity, bounded `0,1`-sublattice closure, amalgamation order, canonical realizations, LCM-lattice isomorphisms, HVZ interval partitions, facet-superset characterizations, and torsion-free $\mathbb{Z}$-homology Smith normal form Betti numbers.
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check of Hilbert series (numerical cross-check only, not a proof of exactness).
- `tests/test_katthan_amalgamation.py`: `pytest -W error` test suite (6/6 passing).
- `lean/`: pure-`Init` Lean 4.36.0 formalization compiled with `-DwarningAsError=true`, `AuditAxioms.lean` (57 audited declarations, all axioms within `{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero `native_decide`), and `leanchecker --fresh KatthanAmalgamation` exit 0.
- `scripts/check_tex_parity.py` & `paper/main.pdf`: exact parity check of tables and axiom lists, compiled cleanly to PDF.
- `SHA256SUMS`: LF-normalized SHA-256 checksums verified in CI.
