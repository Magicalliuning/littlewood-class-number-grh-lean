module

public import GRHDownstream.DirichletLBounds
public import GRHDownstream.QuadraticDedekind

/-!
# Target C06: Littlewood (1928) GRH sharp bounds on `L(1, χ)` and effective imaginary quadratic
class number lower bound

1. `littlewood_LFunction_one_bounds_of_GRH`:
   Under GRH, there exist explicit constants `0 < c₁, c₂` such that for all `q ≥ 3` and all
   non-principal `χ : DirichletCharacter ℂ q`,
   `c₁ / log (log q) ≤ ‖χ.LFunction 1‖ ≤ c₂ * log (log q)`.
2. `imaginary_quadratic_classNumber_lower_bound_of_GRH`:
   Combining Littlewood's lower bound on `‖χ.LFunction 1‖` with Dirichlet's class number formula
   (`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`) and our quadratic Dedekind zeta
   factorization (`exists_dedekindZeta_eq_riemannZeta_mul_LFunction`), there exists an explicit
   constant `c > 0` such that for EVERY imaginary quadratic number field `K`
   (`Module.finrank ℚ K = 2`, `NumberField.IsTotallyComplex K`),
   `c * √|discr K| / log (log |discr K|) ≤ classNumber K`.
-/

@[expose] public section


open NumberField Filter Topology Complex Real
open scoped Real

namespace GRHDownstream

/-- **Littlewood (1928) two-sided sharp bounds on `L(1, χ)` under GRH**:
there exist constants `0 < c₁, c₂` such that for every modulus `q ≥ 3` and every non-principal
Dirichlet character `χ : DirichletCharacter ℂ q`,
`c₁ / log (log q) ≤ ‖χ.LFunction 1‖ ≤ c₂ * log (log q)`. -/
theorem littlewood_LFunction_one_bounds_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        c₁ / Real.log (Real.log (q : ℝ)) ≤ ‖χ.LFunction 1‖ ∧
        ‖χ.LFunction 1‖ ≤ c₂ * Real.log (Real.log (q : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hLitt⟩ := littlewood_LFunction_bounds_of_GRH hGRH
  refine ⟨c₁, c₂, hc₁, hc₂, fun q _ hq χ hχ ↦ ?_⟩
  have hllq : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_three_le hq
  have h1le : (1 : ℝ) ≤ min 2 (1 + 1 / Real.log (Real.log (q : ℝ))) :=
    le_min (by norm_num) (by linarith [div_pos one_pos hllq])
  simpa using hLitt q hq χ hχ 1 le_rfl h1le

/-- For every imaginary quadratic field `K`, `nrRealPlaces K = 0`, `nrComplexPlaces K = 1`,
and `regulator K = 1`. -/
lemma imaginary_quadratic_invariants (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    InfinitePlace.nrRealPlaces K = 0 ∧
    InfinitePlace.nrComplexPlaces K = 1 ∧
    Units.regulator K = 1 ∧
    2 ≤ Units.torsionOrder K := by
  have hr : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hc : InfinitePlace.nrComplexPlaces K = 1 := by
    have hsum := InfinitePlace.card_add_two_mul_card_eq_rank K
    change InfinitePlace.nrRealPlaces K + 2 * InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K at hsum
    omega
  have hcard1 : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]
  have hreg1 : Units.regulator K = 1 := by
    classical
    rw [Units.regulator_eq_det']
    have : IsEmpty {w : InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀} :=
      ⟨fun ⟨w, hw⟩ ↦ hw (Fintype.card_le_one_iff.mp hcard1.le w _)⟩
    rw [Matrix.det_isEmpty, abs_one]
  have htors2 : 2 ≤ Units.torsionOrder K := by
    have hev : Even (Units.torsionOrder K) := Units.even_torsionOrder K
    have hpos : 0 < Units.torsionOrder K := Units.torsionOrder_pos K
    obtain ⟨m, hm⟩ := hev
    omega
  exact ⟨hr, hc, hreg1, htors2⟩

/-- **Effective imaginary quadratic field class number lower bound under GRH**:
there exists an explicit constant `c > 0` such that for EVERY imaginary quadratic number field `K`
(`Module.finrank ℚ K = 2`, `NumberField.IsTotallyComplex K`),
`c * √|discr K| / log (log |discr K|) ≤ classNumber K`. -/
theorem imaginary_quadratic_classNumber_lower_bound_of_GRH
    (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type*) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → NumberField.IsTotallyComplex K →
          c * Real.sqrt |(NumberField.discr K : ℝ)| /
            Real.log (Real.log |(NumberField.discr K : ℝ)|) ≤
            (NumberField.classNumber K : ℝ) := by
  obtain ⟨c₁, _, hc₁, _, hLitt⟩ := littlewood_LFunction_one_bounds_of_GRH hGRH
  refine ⟨c₁ / Real.pi, by positivity, ?_⟩
  intro K _ _ hdeg htc
  have : IsTotallyComplex K := htc
  have hgt2 : 2 < |NumberField.discr K| := NumberField.abs_discr_gt_two (by omega)
  let D : ℕ := (NumberField.discr K).natAbs
  have hD3 : 3 ≤ D := by
    have : (2 : ℤ) < (D : ℤ) := by dsimp only [D]; rwa [← Int.abs_eq_natAbs]
    omega
  have : NeZero D := ⟨by omega⟩
  have hD_real : (D : ℝ) = |(NumberField.discr K : ℝ)| := by
    dsimp only [D]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  obtain ⟨χ, hχ_ne1, hzeta_fac⟩ := exists_dedekindZeta_eq_riemannZeta_mul_LFunction K hdeg
  -- Compute `(dedekindZeta_residue K : ℂ) = χ.LFunction 1` via limit as `s → 1⁺`
  have hres_eq : (NumberField.dedekindZeta_residue K : ℂ) = χ.LFunction 1 := by
    have ht1 : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * NumberField.dedekindZeta K (s : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) :=
      NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    have ht_zeta : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun z : ℂ ↦ (z - 1) * riemannZeta z) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
        riemannZeta_residue_one
      have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact Complex.ofReal_ne_one.mpr (ne_of_gt hs)
      exact h1.comp hmap
    have ht_L : Tendsto (fun s : ℝ ↦ χ.LFunction (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := by
      have hcont : Continuous (fun s : ℝ ↦ χ.LFunction (s : ℂ)) :=
        (DirichletCharacter.differentiable_LFunction hχ_ne1).continuous.comp Complex.continuous_ofReal
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * NumberField.dedekindZeta K (s : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 * χ.LFunction 1)) := by
      refine (ht_zeta.mul ht_L).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hzeta_fac s hs, mul_assoc]
    rw [one_mul] at ht2
    exact tendsto_nhds_unique ht1 ht2
  -- Extract lower bound on `dedekindZeta_residue K` from Littlewood's lower bound on `‖χ.LFunction 1‖`
  have hL_lower : c₁ / Real.log (Real.log (D : ℝ)) ≤ NumberField.dedekindZeta_residue K := by
    have h1 := (hLitt D hD3 χ hχ_ne1).1
    rw [← hres_eq, Complex.norm_real, Real.norm_of_nonneg (NumberField.dedekindZeta_residue_pos K).le] at h1
    exact h1
  -- Substitute `nrRealPlaces = 0`, `nrComplexPlaces = 1`, `regulator = 1`, `torsionOrder ≥ 2`
  obtain ⟨hr, hc, hreg, htors2⟩ := imaginary_quadratic_invariants K hdeg
  have hres_formula : NumberField.dedekindZeta_residue K =
      (2 * Real.pi * (NumberField.classNumber K : ℝ)) /
        ((Units.torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) := by
    rw [NumberField.dedekindZeta_residue_def, hr, hc, hreg]
    simp
  have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| :=
    Real.sqrt_pos.mpr (by rw [← hD_real]; positivity)
  have htors_pos : (0 : ℝ) < Units.torsionOrder K := by exact_mod_cast (by omega : 0 < Units.torsionOrder K)
  have htors_ge2 : (2 : ℝ) ≤ Units.torsionOrder K := by exact_mod_cast htors2
  have hllD_pos : 0 < Real.log (Real.log (D : ℝ)) := log_log_pos_of_three_le hD3
  rw [hres_formula, le_div_iff₀ (mul_pos htors_pos hsqrt_pos)] at hL_lower
  rw [← hD_real]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstep1 : c₁ * (2 * Real.sqrt (D : ℝ)) / Real.log (Real.log (D : ℝ)) ≤
      2 * Real.pi * (NumberField.classNumber K : ℝ) := by
    calc c₁ * (2 * Real.sqrt (D : ℝ)) / Real.log (Real.log (D : ℝ))
        = (c₁ / Real.log (Real.log (D : ℝ))) * (2 * Real.sqrt (D : ℝ)) := by ring
      _ ≤ (c₁ / Real.log (Real.log (D : ℝ))) * ((Units.torsionOrder K : ℝ) * Real.sqrt (D : ℝ)) := by
          gcongr
      _ = (c₁ / Real.log (Real.log (D : ℝ))) * ((Units.torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) := by
          rw [hD_real]
      _ ≤ 2 * Real.pi * (NumberField.classNumber K : ℝ) := hL_lower
  have hdiv : c₁ / Real.pi * Real.sqrt (D : ℝ) / Real.log (Real.log (D : ℝ)) =
      (c₁ * (2 * Real.sqrt (D : ℝ)) / Real.log (Real.log (D : ℝ))) / (2 * Real.pi) := by
    field_simp [hpi.ne', hllD_pos.ne']
  rw [hdiv, div_le_iff₀ (by positivity)]
  linarith

end GRHDownstream
