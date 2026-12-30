module

public import GRHDownstream.ComplexBounds
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Littlewood (1928) GRH bounds on `L(σ, χ)` and `(L'/L)(σ, χ)`

Assuming GRH in the exact form of `lsernau/grh-lean`'s `DirichletLNonvanishingRightOfHalf`,
we prove:
1. Elementary partial-sum bound `‖∑_{k=1}^n χ(k)‖ ≤ q` for non-principal `χ mod q`.
2. Discrete Abel summation giving `‖χ.LFunction z‖ ≤ 12 * q` on `ball 2 (23 / 16)`.
3. Holomorphic logarithm `F` of `χ.LFunction` on `ball 2 (3 / 2)` via `DifferentiableOn.isExactOn_ball`.
4. Borel–Carathéodory + Cauchy derivative bound `‖(L'/L)(z, χ)‖ ≤ 3400 * log q` on `closedBall 2 (5 / 4)`.
5. Hadamard three-circles interpolation yielding `‖(L'/L)(σ, χ)‖ ≤ C * log (log q)` on `[1, 2]`.
6. Integration from `σ` to `σ₁ = min 2 (1 + 1 / log (log q))` yielding Littlewood's two-sided bounds
   `c₁ / log (log q) ≤ ‖χ.LFunction σ‖ ≤ c₂ * log (log q)` for all `q ≥ 3`, `χ ≠ 1`, and
   `σ ∈ [1, min 2 (1 + 1 / log (log q))]`.
-/

@[expose] public section


open Complex Metric Set Filter Finset ArithmeticFunction
open scoped BigOperators Topology

namespace GRHDownstream

/-- Exact statement of GRH (nonvanishing on `Re(s) > 1/2`), identical to `grh-compact/src/Statements.lean`. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-! ### 1. Elementary p-series inequalities via Lagrange MVT (no integrals) -/

/-- For `α > 1` and `x > 0`,
`(x + 1) ^ (-α) ≤ (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1) ≤ x ^ (-α)`. -/
lemma rpow_mvt_step {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    (x + 1) ^ (-α) ≤ (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1) ∧
    (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1) ≤ x ^ (-α) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlt : x < x + 1 := lt_add_one x
  let f : ℝ → ℝ := fun t ↦ -(t ^ (1 - α)) / (α - 1)
  have hf_deriv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt f (t ^ (-α)) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx ht.1
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (1 - α)) ((1 - α) * t ^ ((1 - α) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt f (-((1 - α) * t ^ ((1 - α) - 1)) / (α - 1)) t :=
      (h1.neg).div_const (α - 1)
    have hval : -((1 - α) * t ^ ((1 - α) - 1)) / (α - 1) = t ^ (-α) := by
      have hsub : (1 - α) - 1 = -α := by ring
      rw [hsub]
      field_simp [hα1.ne']
      ring
    rwa [hval] at h2
  have hf_cont : ContinuousOn f (Set.Icc x (x + 1)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact (((Real.continuousAt_rpow_const t (1 - α) (Or.inl ht0.ne')).neg).div_const
      (α - 1)).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t ^ (-α)) hlt hf_cont hf_deriv
  have hdiff : f (x + 1) - f x = (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1) := by
    dsimp only [f]; ring
  rw [add_sub_cancel_left, div_one, hdiff] at hslope
  rw [← hslope]
  have hc0 : 0 < c := lt_trans hx hc.1
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)

/-- Upper bound for the tail of a p-series: for `α > 1` and `M ≥ 1`,
`∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α) ≤ (M : ℝ) ^ (-α) + (M : ℝ) ^ (1 - α) / (α - 1)`. -/
lemma tsum_rpow_tail_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦ ((M + k : ℕ) : ℝ) ^ (-α)) ∧
    (∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α)) ≤ (M : ℝ) ^ (-α) + (M : ℝ) ^ (1 - α) / (α - 1) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hsum_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hα)
  have hsum : Summable (fun k : ℕ ↦ ((M + k : ℕ) : ℝ) ^ (-α)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff M).mpr hsum_base
  refine ⟨hsum, ?_⟩
  have hbound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((M + k : ℕ) : ℝ) ^ (-α) ≤
        (M : ℝ) ^ (-α) + (M : ℝ) ^ (1 - α) / (α - 1) := by
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ N =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have htel : ∀ k : ℕ, ((M + (k + 1) : ℕ) : ℝ) ^ (-α) ≤
          (((M + k : ℕ) : ℝ) ^ (1 - α) - ((M + k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
        intro k
        have hpos : (0 : ℝ) < (M + k : ℕ) := by exact_mod_cast (by omega : 0 < M + k)
        have hstep := (rpow_mvt_step hα hpos).1
        convert hstep using 2 <;> (push_cast; ring)
      have hsum_tel : ∑ k ∈ Finset.range N, ((M + (k + 1) : ℕ) : ℝ) ^ (-α) ≤
          (((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by
        calc ∑ k ∈ Finset.range N, ((M + (k + 1) : ℕ) : ℝ) ^ (-α)
            ≤ ∑ k ∈ Finset.range N,
                (((M + k : ℕ) : ℝ) ^ (1 - α) - ((M + (k + 1) : ℕ) : ℝ) ^ (1 - α)) / (α - 1) :=
              Finset.sum_le_sum fun k _ ↦ by simpa [Nat.add_assoc] using htel k
          _ = (∑ k ∈ Finset.range N,
                (((M + k : ℕ) : ℝ) ^ (1 - α) - ((M + (k + 1) : ℕ) : ℝ) ^ (1 - α))) / (α - 1) := by
              rw [Finset.sum_div]
          _ = ((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
              have hsub : ∑ k ∈ Finset.range N,
                  (((M + k : ℕ) : ℝ) ^ (1 - α) - ((M + (k + 1) : ℕ) : ℝ) ^ (1 - α)) =
                  ((M + 0 : ℕ) : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α) :=
                Finset.sum_range_sub' (fun k ↦ ((M + k : ℕ) : ℝ) ^ (1 - α)) N
              rw [hsub, Nat.add_zero]
      have hnonneg : 0 ≤ ((M + N : ℕ) : ℝ) ^ (1 - α) / (α - 1) := by positivity
      linarith [show (((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) =
        (M : ℝ) ^ (1 - α) / (α - 1) - ((M + N : ℕ) : ℝ) ^ (1 - α) / (α - 1) by ring]
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat) (Eventually.of_forall hbound)

/-- Lower bound for the full p-series: for `α > 1`,
`1 / (α - 1) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-α)`. -/
lemma one_div_le_tsum_rpow {α : ℝ} (hα : 1 < α) :
    1 / (α - 1) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-α) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-α)) := by
    simpa [Nat.add_comm] using (tsum_rpow_tail_le hα (M := 1) le_rfl).1
  have hlower : ∀ N : ℕ,
      (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-α) := by
    intro N
    have hfin : (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-α) := by
      have htel : ∀ k : ℕ,
          (((k + 1 : ℕ) : ℝ) ^ (1 - α) - ((k + 2 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-α) := by
        intro k
        have hpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hstep := (rpow_mvt_step hα hpos).2
        convert hstep using 2; push_cast; ring
      calc (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)
          = (((0 + 1 : ℕ) : ℝ) ^ (1 - α) - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
            simp
        _ = (∑ k ∈ Finset.range N,
              (((k + 1 : ℕ) : ℝ) ^ (1 - α) - ((k + 2 : ℕ) : ℝ) ^ (1 - α))) / (α - 1) := by
            rw [Finset.sum_range_sub' (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (1 - α)) N]
        _ = ∑ k ∈ Finset.range N,
              (((k + 1 : ℕ) : ℝ) ^ (1 - α) - ((k + 2 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
            rw [Finset.sum_div]
        _ ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-α) :=
            Finset.sum_le_sum fun k _ ↦ htel k
    exact hfin.trans (hsum.sum_le_tsum (Finset.range N) (fun k _ ↦ by positivity))
  have htend : Tendsto (fun N : ℕ ↦ (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1))
      atTop (nhds ((1 - 0) / (α - 1))) := by
    have hrpow : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (1 - α)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-(α - 1))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hα1).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [show -(α - 1) = 1 - α by ring] using h1
    exact (tendsto_const_nhds.sub hrpow).div_const (α - 1)
  simpa using le_of_tendsto htend (Eventually.of_forall hlower)

/-- Upper bound for `(riemannZeta (σ : ℂ)).re` for real `σ > 1`:
`0 < (riemannZeta (σ : ℂ)).re ≤ 1 + 1 / (σ - 1)`. -/
lemma riemannZeta_ofReal_re_bounds {σ : ℝ} (hσ : 1 < σ) :
    0 < (riemannZeta (σ : ℂ)).re ∧ (riemannZeta (σ : ℂ)).re ≤ 1 + 1 / (σ - 1) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hL : riemannZeta (σ : ℂ) = LSeries (1 : ℕ → ℂ) (σ : ℂ) :=
    (LSeries_one_eq_riemannZeta hσC).symm
  have hsumC : LSeriesSummable (1 : ℕ → ℂ) (σ : ℂ) := LSeriesSummable_one_iff.mpr hσC
  have hre_eq : (riemannZeta (σ : ℂ)).re = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [hL, LSeries, Complex.re_tsum hsumC]
    have hre_sum : Summable (fun n ↦ (LSeries.term (1 : ℕ → ℂ) (σ : ℂ) n).re) :=
      Complex.reCLM.summable hsumC
    rw [← hre_sum.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, LSeries.term_zero, zero_re, zero_add]
    congr 1 with k
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
    simp only [Pi.one_apply, one_div]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity),
      ← Complex.ofReal_inv, Complex.ofReal_re, Real.rpow_neg (by positivity)]
  rw [hre_eq]
  have htail := tsum_rpow_tail_le hσ (M := 1) le_rfl
  constructor
  · have hpos : (0 : ℝ) < 1 / (σ - 1) := by positivity
    exact lt_of_lt_of_le hpos (one_div_le_tsum_rpow hσ)
  · simpa [Nat.add_comm] using htail.2

/-- For real `σ > 1`, the Euler-product logarithm series of any Dirichlet character satisfies
`‖LSeries (fun n ↦ χ n * Λ n / Real.log n) σ‖ ≤ Real.log (riemannZeta σ).re`. -/
lemma norm_LSeries_log_le {q : ℕ} (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    ‖LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) (σ : ℂ)‖ ≤
      Real.log (riemannZeta (σ : ℂ)).re := by
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
  have hsum_real : Summable (fun n : ℕ ↦ Λ n / ((n : ℝ) ^ σ * Real.log n)) := by
    refine hsum_rpow.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
        have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        positivity
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [Real.rpow_nonneg le_rfl]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp
        · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
          have hle1 : Λ n / Real.log n ≤ 1 := (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
          rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
          calc Λ n / ((n : ℝ) ^ σ * Real.log n)
              = (Λ n / Real.log n) / (n : ℝ) ^ σ := by ring
            _ ≤ 1 / (n : ℝ) ^ σ := by gcongr
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun m : ℕ ↦ χ m * (Λ m : ℂ) / Real.log m) (σ : ℂ) n‖ ≤
        Λ n / ((n : ℝ) ^ σ * Real.log n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
        rw [LSeries.term_of_ne_zero hn0, norm_div, norm_div, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg hlog_pos.le,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        calc ‖χ n‖ * Λ n / Real.log n / (n : ℝ) ^ σ
            ≤ 1 * Λ n / Real.log n / (n : ℝ) ^ σ := by gcongr; exact χ.norm_le_one _
          _ = Λ n / ((n : ℝ) ^ σ * Real.log n) := by ring
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun m : ℕ ↦ χ m * (Λ m : ℂ) / Real.log m) (σ : ℂ) n‖) :=
    hsum_real.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [log_riemannZeta_eq hσ, LSeries]
  calc ‖∑' n : ℕ, LSeries.term (fun m : ℕ ↦ χ m * (Λ m : ℂ) / Real.log m) (σ : ℂ) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦ χ m * (Λ m : ℂ) / Real.log m) (σ : ℂ) n‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, Λ n / ((n : ℝ) ^ σ * Real.log n) :=
        hsum_norm.tsum_le_tsum hterm_le hsum_real

/-! ### 2. Trivial character sum bound and discrete Abel summation -/

/-- Partial character sum `S(n) = ∑_{k=1}^n χ(k)`. -/
def charPartialSum {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, χ (k + 1 : ℕ)

lemma charPartialSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : charPartialSum χ 0 = 0 := by
  simp [charPartialSum]

lemma charPartialSum_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    charPartialSum χ (n + 1) = charPartialSum χ n + χ (n + 1 : ℕ) := by
  simp [charPartialSum, Finset.sum_range_succ]

/-- For a non-principal Dirichlet character `χ` mod `q ≥ 1`, every block of `q` consecutive
integers has sum `0`. -/
lemma sum_consecutive_char_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (a : ℕ) : ∑ j ∈ Finset.range q, χ (a + j : ℕ) = 0 := by
  have hzero : ∑ x : ZMod q, χ x = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hbij : ∑ j ∈ Finset.range q, χ (a + j : ℕ) = ∑ x : ZMod q, χ x := by
    refine Finset.sum_bij (fun j _ ↦ ((a + j : ℕ) : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ (fun _ _ ↦ rfl)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < q := Finset.mem_range.mp hj₁
      have h2 : j₂ < q := Finset.mem_range.mp hj₂
      have hsub : ((j₁ : ZMod q)) = (j₂ : ZMod q) := by
        push_cast at heq
        exact add_left_cancel heq
      have hval := congrArg ZMod.val hsub
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    · intro x _
      let j : ℕ := (x - (a : ZMod q)).val
      refine ⟨j, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      push_cast [j]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
  rw [hbij, hzero]

/-- Elementary character sum bound: `‖∑_{k=1}^n χ(k)‖ ≤ q` for non-principal `χ mod q`. -/
lemma norm_charPartialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (n : ℕ) : ‖charPartialSum χ n‖ ≤ q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hperiod : ∀ m : ℕ, charPartialSum χ (m + q) = charPartialSum χ m := by
    intro m
    dsimp only [charPartialSum]
    rw [Finset.sum_range_add]
    have hblock : ∑ j ∈ Finset.range q, χ (m + j + 1 : ℕ) = 0 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        sum_consecutive_char_eq_zero χ hχ (m + 1)
    rw [hblock, add_zero]
  have hmod : charPartialSum χ n = charPartialSum χ (n % q) := by
    have hdiv : n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
    conv_lhs => rw [hdiv]
    induction (n / q) with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hperiod, ih]
  rw [hmod]
  calc ‖charPartialSum χ (n % q)‖
      ≤ ∑ k ∈ Finset.range (n % q), ‖χ (k + 1 : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n % q), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ χ.norm_le_one _
    _ = (n % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le

/-- Discrete summation by parts identity. -/
lemma sum_by_parts_char {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, χ (k + 1 : ℕ) * a (k + 1) =
      charPartialSum χ N * a (N + 1) +
        ∑ k ∈ Finset.range N, charPartialSum χ (k + 1) * (a (k + 1) - a (k + 2)) := by
  induction N with
  | zero => simp [charPartialSum_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, charPartialSum_succ]
    ring

/-- Mean Value Theorem bound on `‖(n+1)^{-z} - (n+2)^{-z}‖` for `Re(z) > 0`. -/
lemma norm_nat_cpow_diff_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
      ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-z.re - 1) := by
  let a : ℝ := (n + 1 : ℕ)
  let b : ℝ := (n + 2 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-z)
  have hf_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt f (-z * (t : ℂ) ^ (-z - 1)) (Set.Icc a b) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht0)
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (-z)) (-z * (t : ℂ) ^ (-z - 1)) (t : ℂ) := by
      simpa [mul_one] using (hasDerivAt_id (t : ℂ)).cpow_const (c := -z) hslit
    have h2 : HasDerivAt f (-z * (t : ℂ) ^ (-z - 1)) t := by
      simpa [f] using h1.comp_ofReal
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a b, ‖-z * (t : ℂ) ^ (-z - 1)‖ ≤ ‖z‖ * a ^ (-z.re - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)) (norm_nonneg z)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf_deriv hbound b ⟨hab, le_rfl⟩
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  rw [hba, mul_one, norm_sub_rev] at hmvt
  simpa [f, a, b] using hmvt

/-- Analytic continuation bound via discrete Abel summation:
for `q ≥ 1`, non-principal `χ mod q`, and `z ∈ ball (2 : ℂ) (23 / 16)`,
`‖χ.LFunction z‖ ≤ 12 * q`. -/
theorem norm_LFunction_le_on_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∀ z ∈ ball (2 : ℂ) (23 / 16), ‖χ.LFunction z‖ ≤ 12 * q := by
  let U : Set ℂ := ball (2 : ℂ) (23 / 16)
  let F : ℕ → ℂ → ℂ := fun k z ↦
    charPartialSum χ (k + 1) * (((k + 1 : ℕ) : ℂ) ^ (-z) - ((k + 2 : ℕ) : ℂ) ^ (-z))
  let u : ℕ → ℝ := fun k ↦ 4 * (q : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ))
  have hre_ge : ∀ z ∈ U, (9 / 16 : ℝ) < z.re := by
    intro z hz
    have hdist : ‖z - 2‖ < 23 / 16 := by simpa [U, mem_ball, dist_eq_norm] using hz
    have hre : (2 - z).re ≤ ‖2 - z‖ := Complex.re_le_norm (2 - z)
    rw [norm_sub_rev] at hre
    simp only [sub_re, re_ofNat] at hre
    linarith
  have hnorm_le : ∀ z ∈ U, ‖z‖ ≤ 4 := by
    intro z hz
    have hdist : ‖z - 2‖ < 23 / 16 := by simpa [U, mem_ball, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 23 / 16 + 2 := by rw [Complex.norm_ofNat]; linarith
      _ ≤ 4 := by norm_num
  have hu_sum : Summable u := by
    have h1 := (tsum_rpow_tail_le (α := 25 / 16) (by norm_num) (M := 1) le_rfl).1
    simpa [u, Nat.add_comm] using h1.mul_left (4 * (q : ℝ))
  have hF_le : ∀ k : ℕ, ∀ z ∈ U, ‖F k z‖ ≤ u k := by
    intro k z hz
    have hzre : (9 / 16 : ℝ) < z.re := hre_ge z hz
    have hzn : ‖z‖ ≤ 4 := hnorm_le z hz
    have hS : ‖charPartialSum χ (k + 1)‖ ≤ q := norm_charPartialSum_le χ hχ (k + 1)
    have hdiff := norm_nat_cpow_diff_le (by linarith) k
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)
    dsimp only [F, u]
    rw [norm_mul]
    calc ‖charPartialSum χ (k + 1)‖ * ‖((k + 1 : ℕ) : ℂ) ^ (-z) - ((k + 2 : ℕ) : ℂ) ^ (-z)‖
        ≤ (q : ℝ) * (‖z‖ * ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1)) :=
          mul_le_mul hS hdiff (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * (4 * ((k + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ))) := by gcongr
      _ = 4 * (q : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ)) := by ring
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) U := by
    intro k
    refine (differentiableOn_const _).mul ?_
    have h1 : Differentiable ℂ (fun z : ℂ ↦ ((k + 1 : ℕ) : ℂ) ^ (-z)) :=
      (differentiable_id.neg).const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero k))
    have h2 : Differentiable ℂ (fun z : ℂ ↦ ((k + 2 : ℕ) : ℂ) ^ (-z)) :=
      (differentiable_id.neg).const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero (k + 1)))
    exact (h1.sub h2).differentiableOn
  let g : ℂ → ℂ := fun z ↦ ∑' k : ℕ, F k z
  have hg_diff : DifferentiableOn ℂ g U :=
    differentiableOn_tsum_of_summable_norm hu_sum hF_diff isOpen_ball hF_le
  have heq_on_right : ∀ z ∈ ball (2 : ℂ) (1 / 2), χ.LFunction z = g z := by
    intro z hz
    have hzU : z ∈ U := ball_subset_ball (by norm_num) hz
    have hz1 : 1 < z.re := by
      have hdist : ‖z - 2‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hz
      have hre : (2 - z).re ≤ ‖2 - z‖ := Complex.re_le_norm (2 - z)
      rw [norm_sub_rev] at hre
      simp only [sub_re, re_ofNat] at hre
      linarith
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz1]
    have hLsum : LSeriesSummable (fun n ↦ χ n) z :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ χ.norm_le_one _) hz1
    have htend_L : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z))
        atTop (nhds (LSeries (fun n ↦ χ n) z)) := by
      have hshift := hLsum.LSeriesHasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine hshift.congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [Finset.sum_range_succ']
      simp only [LSeries.term_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), cpow_neg, div_eq_mul_inv]
    have hF_sum : Summable (fun k ↦ F k z) :=
      Summable.of_norm_bounded hu_sum (fun k ↦ hF_le k z hzU)
    have htend_rem : Tendsto (fun N : ℕ ↦ charPartialSum χ N * ((N + 1 : ℕ) : ℂ) ^ (-z))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun N : ℕ ↦ (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (nhds 0) := by
        have hr : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by linarith)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using hr.const_mul (q : ℝ)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N)]
      simp only [neg_re]
      exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le χ hχ N) (by positivity)
    have htend_rhs : Tendsto (fun N ↦
        charPartialSum χ N * ((N + 1 : ℕ) : ℂ) ^ (-z) + ∑ k ∈ Finset.range N, F k z)
        atTop (nhds (0 + g z)) :=
      htend_rem.add hF_sum.hasSum.tendsto_sum_nat
    have htend_eq : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z))
        atTop (nhds (g z)) := by
      simpa only [zero_add] using htend_rhs.congr (fun N ↦ (sum_by_parts_char χ (fun m ↦ (m : ℂ) ^ (-z)) N).symm)
    exact tendsto_nhds_unique htend_L htend_eq
  have hL_an : AnalyticOnNhd ℂ (χ.LFunction) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd isOpen_ball
  have heq_U : EqOn (χ.LFunction) g U := by
    refine hL_an.eqOn_of_preconnected_of_eventuallyEq hg_an
      (convex_ball (2 : ℂ) (23 / 16)).isPreconnected (mem_ball_self (by norm_num)) ?_
    filter_upwards [ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    exact heq_on_right z hz
  intro z hz
  rw [heq_U hz]
  have htsum_u : ∑' k : ℕ, u k ≤ 12 * q := by
    have htail := (tsum_rpow_tail_le (α := 25 / 16) (by norm_num) (M := 1) le_rfl).2
    have h1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ))) ≤ 1 + 1 / (25 / 16 - 1) := by
      simpa [Nat.add_comm] using htail
    have h2 : ∑' k : ℕ, u k = 4 * (q : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ)) := by
      dsimp only [u]; rw [tsum_mul_left]
    rw [h2]
    have h3 : (1 : ℝ) + 1 / (25 / 16 - 1) ≤ 3 := by norm_num
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hF_norm_sum : Summable (fun k ↦ ‖F k z‖) :=
    hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hF_le k z hz)
  calc ‖g z‖ ≤ ∑' k : ℕ, ‖F k z‖ := norm_tsum_le_tsum_norm hF_norm_sum
    _ ≤ ∑' k : ℕ, u k := hF_norm_sum.tsum_le_tsum (fun k ↦ hF_le k z hz) hu_sum
    _ ≤ 12 * q := htsum_u

/-! ### 3. Holomorphic logarithm `F = log L` on `ball 2 (3 / 2)` under GRH -/

/-- Under GRH, for any `q ≥ 1` and non-principal `χ mod q`, there exists a holomorphic logarithm `F`
of `χ.LFunction` on `ball (2 : ℂ) (3 / 2)` such that `exp (F z) = χ.LFunction z`,
`HasDerivAt F (deriv (χ.LFunction) z / χ.LFunction z) z`, and `‖F 2‖ ≤ 1`. -/
theorem exists_log_LFunction_on_ball (hGRH : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ,
      (∀ z ∈ ball (2 : ℂ) (3 / 2), HasDerivAt F (deriv (χ.LFunction) z / χ.LFunction z) z) ∧
      (∀ z ∈ ball (2 : ℂ) (3 / 2), Complex.exp (F z) = χ.LFunction z) ∧
      ‖F 2‖ ≤ 1 := by
  let U : Set ℂ := ball (2 : ℂ) (3 / 2)
  have hne : ∀ z ∈ U, χ.LFunction z ≠ 0 := by
    intro z hz
    have hdist : ‖z - 2‖ < 3 / 2 := by simpa [U, mem_ball, dist_eq_norm] using hz
    have hre : (2 - z).re ≤ ‖2 - z‖ := Complex.re_le_norm (2 - z)
    rw [norm_sub_rev] at hre
    simp only [sub_re, re_ofNat] at hre
    exact hGRH q χ z (by linarith) (Or.inl hχ)
  have hL_diff : Differentiable ℂ (χ.LFunction) := DirichletCharacter.differentiable_LFunction hχ
  have hlogd_diff : DifferentiableOn ℂ (fun z ↦ deriv (χ.LFunction) z / χ.LFunction z) U :=
    hL_diff.deriv.differentiableOn.div
      hL_diff.differentiableOn hne
  let c₀ : ℂ := LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) 2
  obtain ⟨F, hF2, hFderiv⟩ := (hlogd_diff.isExactOn_ball).with_val_at 2 c₀
  have hexp : ∀ z ∈ U, Complex.exp (F z) = χ.LFunction z := by
    let G : ℂ → ℂ := fun z ↦ χ.LFunction z * Complex.exp (-F z)
    have hG_deriv : ∀ z ∈ U, HasDerivAt G 0 z := by
      intro z hz
      have h1 : HasDerivAt (χ.LFunction) (deriv (χ.LFunction) z) z := (hL_diff z).hasDerivAt
      have h2 : HasDerivAt (fun w ↦ Complex.exp (-F w))
          (Complex.exp (-F z) * -(deriv (χ.LFunction) z / χ.LFunction z)) z :=
        ((hFderiv z hz).neg).cexp
      have h3 := h1.mul h2
      have hzero : deriv (χ.LFunction) z * Complex.exp (-F z) +
          χ.LFunction z * (Complex.exp (-F z) * -(deriv (χ.LFunction) z / χ.LFunction z)) = 0 := by
        have hnz := hne z hz
        field_simp [hnz]
        ring
      rwa [hzero] at h3
    have hG_const : ∀ z ∈ U, G z = G 2 := by
      intro z hz
      exact (convex_ball (2 : ℂ) (3 / 2)).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hG_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [fderivWithin_of_isOpen isOpen_ball hw, (hG_deriv w hw).hasFDerivAt.fderiv]
          ext; simp)
        hz (mem_ball_self (by norm_num))
    have hG2 : G 2 = 1 := by
      dsimp only [G]
      rw [hF2, DirichletCharacter.LFunction_eq_LSeries χ (by norm_num),
        ← DirichletCharacter.LSeries_eq_exp_LSeries χ (by norm_num : (1 : ℝ) < (2 : ℂ).re),
        Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    intro z hz
    have hGz : χ.LFunction z * Complex.exp (-F z) = 1 := by rw [← hG2]; exact hG_const z hz
    rw [Complex.exp_neg] at hGz
    calc Complex.exp (F z) = 1 * Complex.exp (F z) := (one_mul _).symm
      _ = (χ.LFunction z * (Complex.exp (F z))⁻¹) * Complex.exp (F z) := by rw [hGz]
      _ = χ.LFunction z := inv_mul_cancel_right₀ (Complex.exp_ne_zero _) _
  have hF2_norm : ‖F 2‖ ≤ 1 := by
    rw [hF2]
    have h1 : ‖LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) ((2 : ℝ) : ℂ)‖ ≤
        Real.log (riemannZeta ((2 : ℝ) : ℂ)).re := norm_LSeries_log_le χ (by norm_num)
    have hζ := riemannZeta_ofReal_re_bounds (σ := 2) (by norm_num)
    have hζ2 : (riemannZeta ((2 : ℝ) : ℂ)).re ≤ 2 := by linarith [hζ.2]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc ‖c₀‖ = ‖LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) ((2 : ℝ) : ℂ)‖ := by
          dsimp only [c₀]; norm_cast
      _ ≤ Real.log (riemannZeta ((2 : ℝ) : ℂ)).re := h1
      _ ≤ Real.log 2 := Real.log_le_log hζ.1 hζ2
      _ ≤ 1 := hlog2
  exact ⟨F, hFderiv, hexp, hF2_norm⟩

/-! ### 4. Borel–Carathéodory bound `‖(L'/L)(z, χ)‖ ≤ 3400 * log q` on `closedBall 2 (5 / 4)` -/

lemma one_lt_log_of_three_le {q : ℕ} (hq : 3 ≤ q) : 1 < Real.log (q : ℝ) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he hq3)

lemma log_log_pos_of_three_le {q : ℕ} (hq : 3 ≤ q) : 0 < Real.log (Real.log (q : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hq)

/-- Under GRH, for `q ≥ 3` and non-principal `χ mod q`,
`‖deriv (χ.LFunction) z / χ.LFunction z‖ ≤ 3400 * Real.log q` for all `z ∈ closedBall 2 (5 / 4)`. -/
theorem norm_logDeriv_LFunction_le_log_q (hGRH : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∀ z ∈ closedBall (2 : ℂ) (5 / 4),
      ‖deriv (χ.LFunction) z / χ.LFunction z‖ ≤ 3400 * Real.log (q : ℝ) := by
  obtain ⟨F, hFderiv, hFexp, hF2⟩ := exists_log_LFunction_on_ball hGRH χ hχ
  have hlogq : 1 < Real.log (q : ℝ) := one_lt_log_of_three_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  have hF_diff_23 : DifferentiableOn ℂ F (ball (2 : ℂ) (23 / 16)) := fun z hz ↦
    (hFderiv z (ball_subset_ball (by norm_num) hz)).differentiableAt.differentiableWithinAt
  have hF_re : ∀ z ∈ ball (2 : ℂ) (23 / 16), (F z - F 2).re ≤ 5 * Real.log (q : ℝ) := by
    intro z hz
    have hLle := norm_LFunction_le_on_ball χ hχ z hz
    have hexp_norm : Real.exp (F z).re = ‖χ.LFunction z‖ := by
      rw [← hFexp z (ball_subset_ball (by norm_num) hz), Complex.norm_exp]
    have hLpos : 0 < ‖χ.LFunction z‖ := by
      rw [← hexp_norm]; exact Real.exp_pos _
    have hFz_re : (F z).re ≤ Real.log (12 * (q : ℝ)) := by
      rw [← Real.exp_le_exp, hexp_norm, Real.exp_log (by positivity)]
      exact hLle
    have hlog12 : Real.log 12 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      nlinarith
    have hF2_re : -(F 2).re ≤ 1 := by
      have h1 := Complex.re_le_norm (-F 2)
      rw [neg_re, norm_neg] at h1
      linarith
    rw [Real.log_mul (by norm_num) hq_pos.ne'] at hFz_re
    rw [sub_re]
    linarith
  have hBC := borel_caratheodory_norm (r := 21 / 16) (R := 23 / 16) (M := 5 * Real.log (q : ℝ))
    (by norm_num) (by norm_num) (by linarith) hF_diff_23 hF_re
  have hF_bound : ∀ z ∈ ball (2 : ℂ) (21 / 16), ‖F z‖ ≤ 106 * Real.log (q : ℝ) := by
    intro z hz
    have h1 := hBC z (ball_subset_closedBall hz)
    have h2 : 2 * (21 / 16 : ℝ) * (5 * Real.log (q : ℝ)) / (23 / 16 - 21 / 16) =
        105 * Real.log (q : ℝ) := by ring
    linarith
  have hderiv_bound := norm_deriv_le_of_norm_le_ball (r₀ := 5 / 4) (r := 21 / 16)
    (B := 106 * Real.log (q : ℝ)) (by norm_num) (by linarith)
    (hF_diff_23.mono (ball_subset_ball (by norm_num))) hF_bound
  intro z hz
  have hderiv_eq : deriv F z = deriv (χ.LFunction) z / χ.LFunction z :=
    (hFderiv z (closedBall_subset_ball (by norm_num) hz)).deriv
  rw [← hderiv_eq]
  calc ‖deriv F z‖ ≤ 2 * (106 * Real.log (q : ℝ)) / (21 / 16 - 5 / 4) := hderiv_bound z hz
    _ = 3392 * Real.log (q : ℝ) := by ring
    _ ≤ 3400 * Real.log (q : ℝ) := by linarith

/-! ### 5. Bound on `-(ζ'/ζ)(1 + δ)` and Hadamard three-circles bound on `L'/L` -/

/-- There exists an absolute constant `C_ζ ≥ 1` such that for all `δ ∈ (0, 1]`,
`‖-deriv riemannZeta (1 + δ) / riemannZeta (1 + δ)‖ ≤ 1 / δ + C_ζ`. -/
lemma exists_zeta_logDeriv_bound :
    ∃ C_ζ : ℝ, 1 ≤ C_ζ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ‖-deriv riemannZeta ((1 + δ : ℝ) : ℂ) / riemannZeta ((1 + δ : ℝ) : ℂ)‖ ≤ 1 / δ + C_ζ := by
  let g : ℂ → ℂ := fun s ↦ -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s /
      DirichletCharacter.LFunctionTrivChar₁ 1 s
  have hcont : ContinuousOn g {s : ℂ | s = 1 ∨ DirichletCharacter.LFunctionTrivChar 1 s ≠ 0} :=
    DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ (n := 1)
  let K : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (1 : ℝ) 2
  have hK_compact : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ {s : ℂ | s = 1 ∨ DirichletCharacter.LFunctionTrivChar 1 s ≠ 0} := by
    rintro _ ⟨t, ht, rfl⟩
    right
    rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact riemannZeta_ne_zero_of_one_le_re (by simpa using ht.1)
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn (hcont.mono hK_sub)
  refine ⟨max B 1, le_max_right _ _, fun δ hδ0 hδ1 ↦ ?_⟩
  let s : ℂ := ((1 + δ : ℝ) : ℂ)
  have hs_ne : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
    linarith
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hζ_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs_ne
  have hev : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 s] fun w ↦ (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hs_ne] with w hw
    simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have hval : DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := hev.self_of_nhds
  have hderiv_prod : HasDerivAt (fun w : ℂ ↦ (w - 1) * riemannZeta w)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id s).sub_const 1).mul hζ_diff.hasDerivAt
  have hderiv_eq : deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s =
      riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq, hderiv_prod.deriv, one_mul]
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
  have hrel : -deriv riemannZeta s / riemannZeta s = 1 / (s - 1) + g s := by
    dsimp only [g]
    rw [hval, hderiv_eq]
    field_simp [hsub_ne, hζ_ne]
    ring
  have hs_sub : s - 1 = (δ : ℂ) := by
    dsimp only [s]; push_cast; ring
  have hnorm_inv : ‖(1 : ℂ) / (s - 1)‖ = 1 / δ := by
    rw [hs_sub, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have hsK : s ∈ K := ⟨1 + δ, ⟨by linarith, by linarith⟩, rfl⟩
  calc ‖-deriv riemannZeta s / riemannZeta s‖
      = ‖1 / (s - 1) + g s‖ := by rw [hrel]
    _ ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖g s‖ := norm_add_le _ _
    _ ≤ 1 / δ + B := by rw [hnorm_inv]; linarith [hB s hsK]
    _ ≤ 1 / δ + max B 1 := by linarith [le_max_left B 1]

open scoped LSeries.notation in
/-- For any `z` with `1 + d ≤ z.re` (`0 < d`),
`‖deriv (χ.LFunction) z / χ.LFunction z‖ ≤ ‖-deriv riemannZeta (1 + d) / riemannZeta (1 + d)‖`. -/
lemma norm_logDeriv_LFunction_le_zeta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} {d : ℝ}
    (hd : 0 < d) (hz : 1 + d ≤ z.re) :
    ‖deriv (χ.LFunction) z / χ.LFunction z‖ ≤
      ‖-deriv riemannZeta ((1 + d : ℝ) : ℂ) / riemannZeta ((1 + d : ℝ) : ℂ)‖ := by
  have hz1 : 1 < z.re := by linarith
  have h1d : 1 < ((1 + d : ℝ) : ℂ).re := by simp [hd]
  have hL : deriv (χ.LFunction) z / χ.LFunction z = -LSeries (↗χ * ↗Λ) z := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz1,
      DirichletCharacter.LFunction_eq_LSeries χ hz1,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz1, neg_div, neg_neg]
  have hζ : -deriv riemannZeta ((1 + d : ℝ) : ℂ) / riemannZeta ((1 + d : ℝ) : ℂ) =
      LSeries ↗Λ ((1 + d : ℝ) : ℂ) := (LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1d).symm
  rw [hL, norm_neg, hζ]
  have hsumΛ : LSeriesSummable ↗Λ ((1 + d : ℝ) : ℂ) := LSeriesSummable_vonMangoldt h1d
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗Λ) z n‖ ≤ (LSeries.term ↗Λ ((1 + d : ℝ) : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0]
      simp only [Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      have hre_term : ((Λ n : ℂ) / (n : ℂ) ^ ((1 + d : ℝ) : ℂ)).re = Λ n / (n : ℝ) ^ (1 + d) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hre_term]
      have hΛ_nn : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      have hpow : (n : ℝ) ^ (1 + d) ≤ (n : ℝ) ^ z.re :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) hz
      have hpow_pos : 0 < (n : ℝ) ^ (1 + d) := by positivity
      calc ‖χ n‖ * Λ n / (n : ℝ) ^ z.re
          ≤ 1 * Λ n / (n : ℝ) ^ z.re := by gcongr; exact χ.norm_le_one _
        _ = Λ n / (n : ℝ) ^ z.re := by ring
        _ ≤ Λ n / (n : ℝ) ^ (1 + d) := by gcongr
  have hsum_re : Summable (fun n : ℕ ↦ (LSeries.term ↗Λ ((1 + d : ℝ) : ℂ) n).re) :=
    Complex.reCLM.summable hsumΛ
  have hsum_norm : Summable (fun n : ℕ ↦ ‖LSeries.term (↗χ * ↗Λ) z n‖) :=
    hsum_re.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc ‖LSeries (↗χ * ↗Λ) z‖
      ≤ ∑' n : ℕ, ‖LSeries.term (↗χ * ↗Λ) z n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (LSeries.term ↗Λ ((1 + d : ℝ) : ℂ) n).re :=
        hsum_norm.tsum_le_tsum hterm_le hsum_re
    _ = (LSeries ↗Λ ((1 + d : ℝ) : ℂ)).re := (Complex.re_tsum hsumΛ).symm
    _ ≤ ‖LSeries ↗Λ ((1 + d : ℝ) : ℂ)‖ := Complex.re_le_norm _

/-- **Hadamard three-circles bound on `L'/L` under GRH**:
there exists an absolute constant `C₄ > 0` such that for all `q ≥ 3`, all non-principal
`χ : DirichletCharacter ℂ q`, and all real `σ ∈ [1, 2]`,
`‖deriv (χ.LFunction) σ / χ.LFunction σ‖ ≤ C₄ * Real.log (Real.log q)`. -/
theorem exists_norm_logDeriv_LFunction_le_loglog (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖deriv (χ.LFunction) (σ : ℂ) / χ.LFunction (σ : ℂ)‖ ≤ C₄ * Real.log (Real.log (q : ℝ)) := by
  obtain ⟨C_ζ, hCζ1, hCζ⟩ := exists_zeta_logDeriv_bound
  have hl3 : 1 < Real.log (3 : ℝ) := by simpa using one_lt_log_of_three_le (q := 3) le_rfl
  have hll3 : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hl3
  let C_small : ℝ := 27200 / Real.log (Real.log (3 : ℝ))
  let C_large : ℝ := (10 + C_ζ) * (3400 * Real.exp 1)
  refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro q _ hq χ hχ σ hσ1 hσ2
  have hlogq : 1 < Real.log (q : ℝ) := one_lt_log_of_three_le hq
  have hllq : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_three_le hq
  have hll_mono : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  have hσ_ball : ((σ : ℂ)) ∈ closedBall (2 : ℂ) (5 / 4) := by
    rw [mem_closedBall, dist_eq_norm, show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  by_cases hcase : Real.log (Real.log (q : ℝ)) < 2
  · -- Small `q`: `log q ≤ exp 2 < 8`
    have hlogq_lt : Real.log (q : ℝ) < 8 := by
      have h1 : Real.log (q : ℝ) < Real.exp 2 := (Real.log_lt_iff_lt_exp (by linarith)).mp hcase
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have he0 : 0 < Real.exp 1 := Real.exp_pos 1
      rw [h2] at h1
      nlinarith
    have hbd := norm_logDeriv_LFunction_le_log_q hGRH hq χ hχ (σ : ℂ) hσ_ball
    have hCsm : 27200 ≤ C_small * Real.log (Real.log (q : ℝ)) := by
      dsimp only [C_small]
      rw [div_mul_eq_mul_div, le_div_iff₀ hll3]
      nlinarith
    calc ‖deriv (χ.LFunction) (σ : ℂ) / χ.LFunction (σ : ℂ)‖
        ≤ 3400 * Real.log (q : ℝ) := hbd
      _ ≤ 27200 := by linarith
      _ ≤ C_small * Real.log (Real.log (q : ℝ)) := hCsm
      _ ≤ max C_small C_large * Real.log (Real.log (q : ℝ)) := by gcongr; exact le_max_left _ _
  · -- Large `q`: `2 ≤ log (log q)`, apply Hadamard three-circles with `δ = 1 / (10 * log (log q))`
    push Not at hcase
    let δ : ℝ := 1 / (10 * Real.log (Real.log (q : ℝ)))
    have hδ0 : 0 < δ := by dsimp only [δ]; positivity
    have hδ_le : δ ≤ 1 / 20 := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hδ1 : δ ≤ 1 := by linarith
    have hinv_δ : 1 / δ = 10 * Real.log (Real.log (q : ℝ)) := by
      dsimp only [δ]; field_simp [hllq.ne']
    by_cases hσ_right : 1 + δ ≤ σ
    · -- Already to the right of `1 + δ`: bound directly by `-(ζ'/ζ)(1 + δ)`
      have h1 := norm_logDeriv_LFunction_le_zeta χ (z := (σ : ℂ)) hδ0 (by simpa using hσ_right)
      have h2 := hCζ δ hδ0 hδ1
      have h3 : 1 / δ + C_ζ ≤ (10 + C_ζ) * Real.log (Real.log (q : ℝ)) := by
        rw [hinv_δ]; nlinarith
      have h4 : (10 + C_ζ) ≤ C_large := by
        dsimp only [C_large]
        have he : (1 : ℝ) ≤ 3400 * Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        nlinarith
      calc ‖deriv (χ.LFunction) (σ : ℂ) / χ.LFunction (σ : ℂ)‖
          ≤ 1 / δ + C_ζ := h1.trans h2
        _ ≤ (10 + C_ζ) * Real.log (Real.log (q : ℝ)) := h3
        _ ≤ C_large * Real.log (Real.log (q : ℝ)) := by gcongr
        _ ≤ max C_small C_large * Real.log (Real.log (q : ℝ)) := by gcongr; exact le_max_right _ _
    · -- `σ ∈ [1, 1 + δ)`: apply Hadamard three-circles centered at `2` with `r₁ = 1 - δ`, `r₃ = 5 / 4`
      push Not at hσ_right
      let h : ℂ → ℂ := fun z ↦ deriv (χ.LFunction) z / χ.LFunction z
      have hh_diff : DifferentiableOn ℂ h (ball (2 : ℂ) (3 / 2)) := by
        have hL_diff := DirichletCharacter.differentiable_LFunction hχ
        refine hL_diff.deriv.differentiableOn.div
          hL_diff.differentiableOn fun z hz ↦ ?_
        have hdist : ‖z - 2‖ < 3 / 2 := by simpa [mem_ball, dist_eq_norm] using hz
        have hre : (2 - z).re ≤ ‖2 - z‖ := Complex.re_le_norm (2 - z)
        rw [norm_sub_rev] at hre
        simp only [sub_re, re_ofNat] at hre
        exact hGRH q χ z (by linarith) (Or.inl hχ)
      let r₁ : ℝ := 1 - δ
      let r₃ : ℝ := 5 / 4
      let M₁ : ℝ := (10 + C_ζ) * Real.log (Real.log (q : ℝ))
      let M₃ : ℝ := 3400 * Real.log (q : ℝ)
      have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
      have hr₁₃ : r₁ < r₃ := by dsimp only [r₁, r₃]; linarith
      have hM₁_bound : ∀ z : ℂ, ‖z - 2‖ = r₁ → ‖h z‖ ≤ M₁ := by
        intro z hz
        have hzre : 1 + δ ≤ z.re := by
          have hre : (2 - z).re ≤ ‖2 - z‖ := Complex.re_le_norm (2 - z)
          rw [norm_sub_rev, hz] at hre
          simp only [sub_re, re_ofNat] at hre
          dsimp only [r₁] at hre
          linarith
        have h1 := norm_logDeriv_LFunction_le_zeta χ hδ0 hzre
        have h2 := hCζ δ hδ0 hδ1
        dsimp only [M₁]
        rw [hinv_δ] at h2
        nlinarith
      have hM₃_bound : ∀ z : ℂ, ‖z - 2‖ = r₃ → ‖h z‖ ≤ M₃ := by
        intro z hz
        have hz_mem : z ∈ closedBall (2 : ℂ) (5 / 4) := by
          rw [mem_closedBall, dist_eq_norm, hz]
        exact norm_logDeriv_LFunction_le_log_q hGRH hq χ hχ z hz_mem
      have hnorm_σ : ‖(σ : ℂ) - 2‖ = 2 - σ := by
        rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have hr₁_le : r₁ ≤ ‖(σ : ℂ) - 2‖ := by rw [hnorm_σ]; dsimp only [r₁]; linarith
      have hle_r₃ : ‖(σ : ℂ) - 2‖ ≤ r₃ := by rw [hnorm_σ]; dsimp only [r₃]; linarith
      have h3c := hadamard_three_circles (h := h) (c := 2) (r₁ := r₁) (r₃ := r₃) (R := 3 / 2)
        (M₁ := M₁) (M₃ := M₃) hr₁_pos hr₁₃ (by norm_num) hh_diff hM₁_bound hM₃_bound
        (σ : ℂ) hr₁_le hle_r₃
      let θ : ℝ := (Real.log ‖(σ : ℂ) - 2‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)
      have hθ_nn : 0 ≤ θ := by
        dsimp only [θ]
        exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hr₁_pos hr₁_le))
          (sub_nonneg.mpr (Real.log_le_log hr₁_pos hr₁₃.le))
      have hθ_le : θ ≤ 1 / Real.log (Real.log (q : ℝ)) := by
        have hnum_le : Real.log ‖(σ : ℂ) - 2‖ - Real.log r₁ ≤ 2 * δ := by
          have h1 : Real.log ‖(σ : ℂ) - 2‖ ≤ 0 := by
            rw [hnorm_σ]
            exact Real.log_nonpos (by linarith) (by linarith)
          have h2 : -Real.log r₁ ≤ 2 * δ := by
            rw [← Real.log_inv]
            have hinv_le : r₁⁻¹ - 1 ≤ 2 * δ := by
              dsimp only [r₁]
              rw [inv_eq_one_div, div_sub_one hr₁_pos.ne', div_le_iff₀ hr₁_pos]
              nlinarith
            exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hr₁_pos)).trans hinv_le
          linarith
        have hden_ge : (1 / 5 : ℝ) ≤ Real.log r₃ - Real.log r₁ := by
          have h1 : (1 / 5 : ℝ) ≤ Real.log r₃ := by
            have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < r₃ by dsimp only [r₃]; norm_num)
            dsimp only [r₃] at this ⊢
            linarith
          have h2 : Real.log r₁ ≤ 0 := Real.log_nonpos hr₁_pos.le (by dsimp only [r₁]; linarith)
          linarith
        have hnum_nn : 0 ≤ Real.log ‖(σ : ℂ) - 2‖ - Real.log r₁ :=
          sub_nonneg.mpr (Real.log_le_log hr₁_pos hr₁_le)
        calc θ = (Real.log ‖(σ : ℂ) - 2‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁) := rfl
          _ ≤ (2 * δ) / (1 / 5) := by
            exact div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ = 10 * δ := by ring
          _ = 1 / Real.log (Real.log (q : ℝ)) := by dsimp only [δ]; field_simp [hllq.ne']
      have hM₁_ge1 : 1 ≤ M₁ := by dsimp only [M₁]; nlinarith
      have hM₃_ge1 : 1 ≤ M₃ := by dsimp only [M₃]; linarith
      have hM₁_pow : M₁ ^ (1 - θ) ≤ M₁ := by
        calc M₁ ^ (1 - θ) ≤ M₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₁_ge1 (by linarith)
          _ = M₁ := Real.rpow_one M₁
      have hM₃_pow : M₃ ^ θ ≤ 3400 * Real.exp 1 := by
        have h1 : M₃ ^ θ ≤ M₃ ^ (1 / Real.log (Real.log (q : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hM₃_ge1 hθ_le
        have h2 : M₃ ^ (1 / Real.log (Real.log (q : ℝ))) =
            (3400 : ℝ) ^ (1 / Real.log (Real.log (q : ℝ))) *
              (Real.log (q : ℝ)) ^ (1 / Real.log (Real.log (q : ℝ))) := by
          dsimp only [M₃]
          exact Real.mul_rpow (by norm_num) (by linarith)
        have h3 : (3400 : ℝ) ^ (1 / Real.log (Real.log (q : ℝ))) ≤ 3400 := by
          have hexp_le : 1 / Real.log (Real.log (q : ℝ)) ≤ 1 := by
            rw [div_le_one hllq]; linarith
          calc (3400 : ℝ) ^ (1 / Real.log (Real.log (q : ℝ)))
              ≤ (3400 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            _ = 3400 := Real.rpow_one _
        have h4 : (Real.log (q : ℝ)) ^ (1 / Real.log (Real.log (q : ℝ))) = Real.exp 1 := by
          rw [Real.rpow_def_of_pos (by linarith), mul_one_div_cancel hllq.ne']
        calc M₃ ^ θ ≤ M₃ ^ (1 / Real.log (Real.log (q : ℝ))) := h1
          _ = (3400 : ℝ) ^ (1 / Real.log (Real.log (q : ℝ))) * Real.exp 1 := by rw [h2, h4]
          _ ≤ 3400 * Real.exp 1 := by gcongr
      calc ‖h (σ : ℂ)‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := h3c
        _ ≤ M₁ * (3400 * Real.exp 1) := by
          exact mul_le_mul hM₁_pow hM₃_pow (by positivity) (by linarith)
        _ = C_large * Real.log (Real.log (q : ℝ)) := by dsimp only [M₁, C_large]; ring
        _ ≤ max C_small C_large * Real.log (Real.log (q : ℝ)) := by gcongr; exact le_max_right _ _

/-! ### 6. Littlewood (1928) two-sided bounds on `‖χ.LFunction σ‖` -/

/-- **Littlewood's two-sided GRH bounds on `L(σ, χ)`** near `σ = 1`:
Assuming GRH (`DirichletLNonvanishingRightOfHalf`), there exist explicit constants `0 < c₁` and
`0 < c₂` such that for all `q ≥ 3`, all non-principal `χ : DirichletCharacter ℂ q`, and all real
`σ` with `1 ≤ σ ≤ min 2 (1 + 1 / Real.log (Real.log q))`,
`c₁ / Real.log (Real.log q) ≤ ‖χ.LFunction σ‖ ≤ c₂ * Real.log (Real.log q)`. -/
theorem littlewood_LFunction_bounds_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ σ : ℝ, 1 ≤ σ → σ ≤ min 2 (1 + 1 / Real.log (Real.log (q : ℝ))) →
          c₁ / Real.log (Real.log (q : ℝ)) ≤ ‖χ.LFunction (σ : ℂ)‖ ∧
          ‖χ.LFunction (σ : ℂ)‖ ≤ c₂ * Real.log (Real.log (q : ℝ)) := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_norm_logDeriv_LFunction_le_loglog hGRH
  have hl3 : 1 < Real.log (3 : ℝ) := by simpa using one_lt_log_of_three_le (q := 3) le_rfl
  have hll3 : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hl3
  let K : ℝ := max 2 (2 / Real.log (Real.log (3 : ℝ)))
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let c₁ : ℝ := Real.exp (-C₄) / K
  let c₂ : ℝ := K * Real.exp C₄
  refine ⟨c₁, c₂, by positivity, by positivity, ?_⟩
  intro q _ hq χ hχ σ hσ1 hσ_le
  have hllq : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_three_le hq
  have hll_mono : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  let σ₁ : ℝ := min 2 (1 + 1 / Real.log (Real.log (q : ℝ)))
  have hσ₁_gt1 : 1 < σ₁ := by
    dsimp only [σ₁]
    exact lt_min (by norm_num) (by linarith [div_pos one_pos hllq])
  have hσ₁_le2 : σ₁ ≤ 2 := min_le_left _ _
  have hσ_le_σ₁ : σ ≤ σ₁ := hσ_le
  obtain ⟨F, hFderiv, hFexp, _⟩ := exists_log_LFunction_on_ball hGRH χ hχ
  -- Mean Value Theorem for `t ↦ F (t : ℂ)` on `[σ, σ₁]`
  have hf_deriv : ∀ t ∈ Set.Icc σ σ₁,
      HasDerivWithinAt (fun u : ℝ ↦ F (u : ℂ)) (deriv (χ.LFunction) (t : ℂ) / χ.LFunction (t : ℂ))
        (Set.Icc σ σ₁) t := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
      rw [mem_ball, dist_eq_norm, show (t : ℂ) - 2 = ((t - 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact (hFderiv (t : ℂ) ht_ball).comp_ofReal.hasDerivWithinAt
  have hf_bound : ∀ t ∈ Set.Ico σ σ₁,
      ‖deriv (χ.LFunction) (t : ℂ) / χ.LFunction (t : ℂ)‖ ≤ C₄ * Real.log (Real.log (q : ℝ)) := by
    intro t ht
    exact hC₄ q hq χ hχ t (le_trans hσ1 ht.1) (le_trans ht.2.le hσ₁_le2)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf_deriv hf_bound σ₁ ⟨hσ_le_σ₁, le_rfl⟩
  have hdiff_le : ‖F (σ₁ : ℂ) - F (σ : ℂ)‖ ≤ C₄ := by
    have hgap : σ₁ - σ ≤ 1 / Real.log (Real.log (q : ℝ)) := by
      have h1 : σ₁ ≤ 1 + 1 / Real.log (Real.log (q : ℝ)) := min_le_right _ _
      linarith
    calc ‖F (σ₁ : ℂ) - F (σ : ℂ)‖
        ≤ C₄ * Real.log (Real.log (q : ℝ)) * (σ₁ - σ) := hmvt
      _ ≤ C₄ * Real.log (Real.log (q : ℝ)) * (1 / Real.log (Real.log (q : ℝ))) := by
        gcongr
      _ = C₄ := by field_simp [hllq.ne']
  have hre_diff : |(F (σ : ℂ)).re - (F (σ₁ : ℂ)).re| ≤ C₄ := by
    calc |(F (σ : ℂ)).re - (F (σ₁ : ℂ)).re|
        = |((F (σ₁ : ℂ) - F (σ : ℂ)).re)| := by rw [sub_re, abs_sub_comm]
      _ ≤ ‖F (σ₁ : ℂ) - F (σ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ C₄ := hdiff_le
  -- Bound `|(F σ₁).re|` using `DirichletCharacter.LSeries_eq_exp_LSeries` and `norm_LSeries_log_le`
  have hσ₁_ball : (σ₁ : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
    rw [mem_ball, dist_eq_norm, show (σ₁ : ℂ) - 2 = ((σ₁ - 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hFσ₁_re_eq : (F (σ₁ : ℂ)).re =
      (LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) (σ₁ : ℂ)).re := by
    have hexp_eq : Complex.exp (F (σ₁ : ℂ)) =
        Complex.exp (LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) (σ₁ : ℂ)) := by
      rw [hFexp (σ₁ : ℂ) hσ₁_ball, DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ₁_gt1),
        DirichletCharacter.LSeries_eq_exp_LSeries χ (by simpa using hσ₁_gt1)]
    have hnorm := congrArg norm hexp_eq
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm
    exact Real.exp_injective hnorm
  have hζσ₁ := riemannZeta_ofReal_re_bounds hσ₁_gt1
  have hζ_le : (riemannZeta (σ₁ : ℂ)).re ≤ K * Real.log (Real.log (q : ℝ)) := by
    have h1 : (riemannZeta (σ₁ : ℂ)).re ≤ 1 + 1 / (σ₁ - 1) := hζσ₁.2
    by_cases hll1 : 1 ≤ Real.log (Real.log (q : ℝ))
    · have hσ₁_eq : σ₁ = 1 + 1 / Real.log (Real.log (q : ℝ)) := by
        dsimp only [σ₁]
        exact min_eq_right (by have : 1 / Real.log (Real.log (q : ℝ)) ≤ 1 := by rw [div_le_one hllq]; linarith
                               linarith)
      have hinv : 1 / (σ₁ - 1) = Real.log (Real.log (q : ℝ)) := by
        rw [hσ₁_eq, add_sub_cancel_left, one_div_one_div]
      calc (riemannZeta (σ₁ : ℂ)).re ≤ 1 + Real.log (Real.log (q : ℝ)) := by linarith
        _ ≤ 2 * Real.log (Real.log (q : ℝ)) := by linarith
        _ ≤ K * Real.log (Real.log (q : ℝ)) := by gcongr; exact le_max_left _ _
    · push Not at hll1
      have hσ₁_eq : σ₁ = 2 := by
        dsimp only [σ₁]
        have : 1 < 1 / Real.log (Real.log (q : ℝ)) := (one_lt_div hllq).mpr hll1
        exact min_eq_left (by linarith)
      have h2le : 2 ≤ (2 / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (q : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hll3]
        nlinarith
      calc (riemannZeta (σ₁ : ℂ)).re ≤ 1 + 1 / (2 - 1) := by rw [← hσ₁_eq]; exact h1
        _ = 2 := by norm_num
        _ ≤ (2 / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (q : ℝ)) := h2le
        _ ≤ K * Real.log (Real.log (q : ℝ)) := by gcongr; exact le_max_right _ _
  have hFσ₁_abs : |(F (σ₁ : ℂ)).re| ≤ Real.log (K * Real.log (Real.log (q : ℝ))) := by
    rw [hFσ₁_re_eq]
    calc |(LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) (σ₁ : ℂ)).re|
        ≤ ‖LSeries (fun n : ℕ ↦ χ n * (Λ n : ℂ) / Real.log n) (σ₁ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ Real.log (riemannZeta (σ₁ : ℂ)).re := norm_LSeries_log_le χ hσ₁_gt1
      _ ≤ Real.log (K * Real.log (Real.log (q : ℝ))) := Real.log_le_log hζσ₁.1 hζ_le
  -- Exponentiate `(F σ).re` to get two-sided bounds on `‖χ.LFunction σ‖`
  have hσ_ball : (σ : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
    rw [mem_ball, dist_eq_norm, show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hσ₁_le2]
  have hnorm_eq : ‖χ.LFunction (σ : ℂ)‖ = Real.exp (F (σ : ℂ)).re := by
    rw [← hFexp (σ : ℂ) hσ_ball, Complex.norm_exp]
  rw [hnorm_eq]
  have hre_lower : -C₄ - Real.log (K * Real.log (Real.log (q : ℝ))) ≤ (F (σ : ℂ)).re := by
    have h1 := (abs_le.mp hre_diff).1
    have h2 := (abs_le.mp hFσ₁_abs).1
    linarith
  have hre_upper : (F (σ : ℂ)).re ≤ C₄ + Real.log (K * Real.log (Real.log (q : ℝ))) := by
    have h1 := (abs_le.mp hre_diff).2
    have h2 := (abs_le.mp hFσ₁_abs).2
    linarith
  constructor
  · calc c₁ / Real.log (Real.log (q : ℝ))
        = Real.exp (-C₄) / (K * Real.log (Real.log (q : ℝ))) := by dsimp only [c₁]; ring
      _ = Real.exp (-C₄) / Real.exp (Real.log (K * Real.log (Real.log (q : ℝ)))) := by
        rw [Real.exp_log (by positivity)]
      _ = Real.exp (-C₄ - Real.log (K * Real.log (Real.log (q : ℝ)))) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (F (σ : ℂ)).re := Real.exp_le_exp.mpr hre_lower
  · calc Real.exp (F (σ : ℂ)).re
        ≤ Real.exp (C₄ + Real.log (K * Real.log (Real.log (q : ℝ)))) := Real.exp_le_exp.mpr hre_upper
      _ = Real.exp C₄ * Real.exp (Real.log (K * Real.log (Real.log (q : ℝ)))) := Real.exp_add _ _
      _ = Real.exp C₄ * (K * Real.log (Real.log (q : ℝ))) := by rw [Real.exp_log (by positivity)]
      _ = c₂ * Real.log (Real.log (q : ℝ)) := by dsimp only [c₂]; ring

end GRHDownstream
