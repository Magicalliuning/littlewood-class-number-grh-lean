module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Littlewood's $L(1, \chi)$ Bounds and Effective Imaginary Quadratic Class Number Lower Bound under GRH

This Challenge states two classical theorems of Littlewood (1928) explicitly conditioned on the
Generalized Riemann Hypothesis for Dirichlet $L$-functions (`GRHDownstream.DirichletLNonvanishingRightOfHalf`,
definitionally equal via `rfl` to `DirichletLNonvanishingRightOfHalf` in `lsernau/grh-lean@72fead10`,
`grh-compact/src/Statements.lean`):

1. `GRHDownstream.littlewood_LFunction_one_bounds_of_GRH`: sharp two-sided bounds
   $$c_1 / \log\log q \le \|L(1, \chi)\| \le c_2 \log\log q$$
   for all moduli $q \ge 3$ and all non-principal Dirichlet characters $\chi \pmod q$.
2. `GRHDownstream.imaginary_quadratic_classNumber_lower_bound_of_GRH`: the effective lower bound
   $$h_K \ge c \frac{\sqrt{|\operatorname{discr} K|}}{\log\log|\operatorname{discr} K|}$$
   for every imaginary quadratic number field $K / \mathbb{Q}$.
-/

@[expose] public section

namespace GRHDownstream

/-- The Generalized Riemann Hypothesis for Dirichlet $L$-functions in its right-half-plane
nonvanishing form: for every modulus $N \ge 1$ and every Dirichlet character $\chi \pmod N$,
$L(s, \chi) \ne 0$ whenever $\operatorname{Re}(s) > 1/2$ (except at the pole $s = 1$ of the
principal character). Definitionally equal (`rfl`) to `DirichletLNonvanishingRightOfHalf` in
`lsernau/grh-lean` (`grh-compact/src/Statements.lean`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **Littlewood's theorem (1928) under GRH**: there exist positive absolute constants $c_1, c_2$
such that for every modulus $q \ge 3$ and every non-principal Dirichlet character $\chi \pmod q$,
$c_1 / \log\log q \le \|L(1, \chi)\| \le c_2 \log\log q$. -/
theorem littlewood_LFunction_one_bounds_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        c₁ / Real.log (Real.log (q : ℝ)) ≤ ‖χ.LFunction 1‖ ∧
        ‖χ.LFunction 1‖ ≤ c₂ * Real.log (Real.log (q : ℝ)) := by
  sorry

/-- **Effective Littlewood lower bound for imaginary quadratic class numbers under GRH**:
there exists an absolute constant $c > 0$ such that every imaginary quadratic field $K$ satisfies
$c \sqrt{|\operatorname{discr} K|} / \log\log|\operatorname{discr} K| \le h_K$. -/
theorem imaginary_quadratic_classNumber_lower_bound_of_GRH
    (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type*) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → NumberField.IsTotallyComplex K →
          c * Real.sqrt |(NumberField.discr K : ℝ)| /
            Real.log (Real.log |(NumberField.discr K : ℝ)|) ≤
            (NumberField.classNumber K : ℝ) := by
  sorry

end GRHDownstream
