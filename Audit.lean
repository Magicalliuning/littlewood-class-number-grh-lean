import GRHDownstream.C06_LittlewoodClassNumber

/-!
# Statement & Axiom Audit for Littlewood's L(1, χ) Bounds and Effective Imaginary Quadratic Class Number Lower Bound (C06)

Verifies both main theorems under the verbatim GRH hypothesis
`DirichletLNonvanishingRightOfHalf` (matching `lsernau/grh-lean`,
`grh-compact/src/Statements.lean`) and guards `#print axioms` strictly to
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Audit

/-- **Littlewood's theorem (1928) under GRH**: there exist positive absolute constants `c₁, c₂`
such that for every modulus `q ≥ 3` and every non-principal Dirichlet character `χ` mod `q`,
`c₁ / log (log q) ≤ ‖L(1, χ)‖ ≤ c₂ * log (log q)`. -/
theorem littlewood_LFunction_one_bounds
    (hGRH : GRHDownstream.DirichletLNonvanishingRightOfHalf) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        c₁ / Real.log (Real.log (q : ℝ)) ≤ ‖χ.LFunction 1‖ ∧
        ‖χ.LFunction 1‖ ≤ c₂ * Real.log (Real.log (q : ℝ)) :=
  GRHDownstream.littlewood_LFunction_one_bounds_of_GRH hGRH

/-- **Effective Littlewood lower bound for imaginary quadratic class numbers under GRH**:
there exists an absolute constant `c > 0` such that every imaginary quadratic field `K` satisfies
`c * √|discr K| / log (log |discr K|) ≤ classNumber K`. -/
theorem imaginary_quadratic_classNumber_lower_bound
    (hGRH : GRHDownstream.DirichletLNonvanishingRightOfHalf) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type*) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → NumberField.IsTotallyComplex K →
          c * Real.sqrt |(NumberField.discr K : ℝ)| /
            Real.log (Real.log |(NumberField.discr K : ℝ)|) ≤
            (NumberField.classNumber K : ℝ) :=
  GRHDownstream.imaginary_quadratic_classNumber_lower_bound_of_GRH hGRH

/-- info: 'Audit.littlewood_LFunction_one_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms littlewood_LFunction_one_bounds

/--
info: 'Audit.imaginary_quadratic_classNumber_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms imaginary_quadratic_classNumber_lower_bound

end Audit
