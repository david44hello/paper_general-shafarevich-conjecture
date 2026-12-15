# Audit Notes & Scope Boundaries

## 1. Statement-Lock Manifest (`lean/FROZEN_STATEMENTS_SHA256SUMS`)

Before proof development, the six files defining all concrete objects, typed interfaces, theorem statements, build pins, and comparator configuration were frozen under a single SHA-256 manifest (`lean/FROZEN_STATEMENTS_SHA256SUMS`, manifest SHA-256 `677acc45fba1df2519f3c459add0318e10e9500ab9593e966cea31030ab7914c`):

| File | Frozen SHA-256 |
|---|---|
| `lean/GeneralShafarevich/Core.lean` | `f23b60d3e0286c789e67de7fa90adcf6cb9124c7d1a0b784bfd0b7817bfa4284` |
| `comparator/Challenge.lean` | `fa5f28d125a66b1dd05b8745a9665830e507861af076a4ab017e45cdf08f58c7` |
| `comparator/comparator.json` | `664bbcbbfce6f1f91dd6c45ce317e281b5d96634e6d113e0ad37d9b5ee2bf247` |
| `lean/CLAIM_MAP.tsv` | `d6b432007c21c37b05f5880db6ae0367e89bfb25c63c9da83be429bc9a4749ec` |
| `lean/lakefile.toml` | `4cdc61df11930e8d502f0e430cf25578d01398a0012e26bbc142397f414750d0` |
| `comparator/lakefile.toml` | `92d32fcd6b325a9c24ccdb5402ad1e18ad03565879165e6f628372c3f4896790` |

Verify integrity from the repository root with:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
```

None of these six files were altered during proof development.

---

## 2. Verification Stack

Every headline declaration is checked through four independent layers:

1. **Full Lean 4.35.0 compilation:** `lake build GeneralShafarevich` with `autoImplicit = false`, `relaxedAutoImplicit = false`, zero errors, zero warnings, and zero `sorry`s in `GeneralShafarevich`.
2. **Axiom audit (`lean/PrintAxioms.lean`):** `lake env lean PrintAxioms.lean` confirms that all 10 headline declarations depend solely on `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).
3. **External kernel replay (`leanchecker`):** `lake env leanchecker --verbose GeneralShafarevich` independently replays every `.olean` module in `GeneralShafarevich` through Lean's standalone kernel verifier (`12/12` modules).
4. **Lake Comparator (`comparator/comparator.json`):** Stages `Challenge.lean` alongside the compiled `GeneralShafarevich` library and verifies that all 10 declarations in `GeneralShafarevich` have types **definitionally equal** to the frozen statements in `Challenge.lean`, contain zero `sorry`, and use only permitted standard axioms. See `comparator/README.md` for exact commands.

The build summary together with the exact recorded `PrintAxioms.lean` output, `leanchecker --verbose` replay log, and Lake Comparator verdict are kept in `lean/AUDIT.md` (see `lean/README.md` for `lake build` vs. 2-thread `leanchecker` peak RSS notes). Shorthand summaries in rows 1 and 6 of the locked `lean/CLAIM_MAP.tsv` should be read together with the explicit qualifications in `lean/WHAT_TO_READ.md`.

---

## 3. Explicit Scope Boundaries (Paper Section 7 & Formalization Delimitation)

Consistent with Section 7 of *Shafarevich's Conjecture Holds for Canonically Polarized Varieties, Calabi-Yau Manifolds, and Non-Quadric Complete Intersections* (`v1.02`), the formalization makes the following scope boundaries explicit:

1. **Unconditional algebraic/arithmetic engines (Targets 1–6) vs. geometric proofs in the paper:**
   - Target 1 proves the concrete algebraic, polynomial, matrix, smoothness, and dual-number derivation core of Theorem 1.5 over `A = ℤ[1/2, s, 3t, t^2, t^3]` inside `B = ℤ[1/2, s, t]`; geometric constancy of `Aut(E_B/B)`, extension of `D` across infinity, and reduction of abstract `A`-scheme isomorphisms remain in the paper.
   - Target 3 proves the polynomial `2d + 1` cross-product lemma over any field; the general smooth projective curve line-bundle case remains in the paper.
   - Target 4 proves the degree window and graded-algebra multiplication-injectivity implication used in Lemma 6.1 (the Jacobian-ring and Griffiths residue identifications remain in the paper) plus the combinatorial classification of the numerical complete-intersection exceptions and normalized-point `PGL_3`/`PGL_2` implications; Benoist's geometric unramifiedness theorem (`[Ben13, Thm. 1.6]`) is an interface input in Target 9.
   - Target 6 proves the group-relation index equality (`Pic(A)` twist criterion), countability given an injection (`NS(X_0)` criterion), blowup Jacobian-order termination, zero-torus forcing `r_i = 1`, common-multiple existence, and finite integer volumes; the geometric `Pic`/`NS`/monomial-chart constructions remain in the paper.
2. **Typed-interface deductions (Targets 7–10):**
   - Theorems 1.1–1.4 and Proposition 5.3 are derived over four explicit typed records (`CanonicallyPolarizedModuliSystem`, `PolarizedMinimalModelsSystem`, `CompleteIntersectionAndPeriodSystem`, `FoundationalMechanismsSystem`) with explicit `Nonempty` consistency witnesses and zero custom axioms.
   - Uniform prime exclusion depending only on `h` or `(n, V)` in Theorems 1.1 and 1.2 remains in the paper.
   - In Target 9 part (iii), finite-component aggregation combines per-component height bounds `hComp_bound` under `0 ≤ rootDisc x` (so for a singleton `CompIdx`, `hComp_bound` already carries the inequality as input).
   - Target 10 verifies the algebraic/combinatorial bridges for the four mechanisms (Vojta `h_R`-cancellation, Newton power-sum trace nonvanishing, persistence induction, and finite-strata common-multiple aggregation); in `v1.02`, Theorem 5.1 explicitly assumes global quotient stacks.
3. **Paper-level mathematical scope (Section 7):**
   - Smooth canonically polarized (`ω` relatively ample) and fiberwise semi-ample minimal models vs. arbitrary smooth proper models;
   - Relative polarization classes `λ ∈ Pic_{X/A}(A)` vs. global line bundles (modulo `f^* Pic(A)` twists);
   - Qualitative finiteness and linear discriminant height bounds without computable effective constants, and without claiming Uniformizability Conjecture 1.6 or one-pointed geometric Shafarevich Conjecture 1.5 of `[JSZ24]`.
