module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Complex analytic bounds: Borel–Carathéodory, Cauchy derivative, and Hadamard three-circles

These elementary complex-analytic inequalities are proved directly from Mathlib's
Schwarz lemma (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`,
`Complex.norm_deriv_le_div_of_mapsTo_ball`) and Hadamard three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`).
-/

@[expose] public section


open Complex Metric Set Filter

namespace GRHDownstream

/-- **Borel–Carathéodory theorem** on a disk:
if `f` is holomorphic on `ball c R` with `Re(f z - f c) ≤ M` (`M > 0`), then for every `r ∈ (0, R)`
and every `z ∈ closedBall c r`,
`‖f z - f c‖ ≤ 2 * r * M / (R - r)`. -/
theorem borel_caratheodory_sub {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hre : ∀ z ∈ ball c R, (f z - f c).re ≤ M) :
    ∀ z ∈ closedBall c r, ‖f z - f c‖ ≤ 2 * r * M / (R - r) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  let g : ℂ → ℂ := fun z ↦ f z - f c
  let φ : ℂ → ℂ := fun z ↦ g z / ((2 * M : ℂ) - g z)
  have hden_ne : ∀ z ∈ ball c R, (2 * M : ℂ) - g z ≠ 0 := by
    intro z hz h0
    have hre0 : ((2 * M : ℂ) - g z).re = 0 := by rw [h0, zero_re]
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero] at hre0
    have := hre z hz
    linarith
  have hφ_diff : DifferentiableOn ℂ φ (ball c R) := by
    have hg : DifferentiableOn ℂ g (ball c R) := hf.sub (differentiableOn_const _)
    exact hg.div ((differentiableOn_const _).sub hg) hden_ne
  have hφ_c : φ c = 0 := by
    simp [φ, g]
  have hφ_maps : MapsTo φ (ball c R) (closedBall (φ c) 1) := by
    intro z hz
    rw [mem_closedBall, hφ_c, dist_zero_right]
    simp only [φ, norm_div]
    have hden_pos : 0 < ‖(2 * M : ℂ) - g z‖ := norm_pos_iff.mpr (hden_ne z hz)
    rw [div_le_one hden_pos]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      mul_zero, sub_zero, zero_mul, add_zero, zero_sub]
    have hgz := hre z hz
    nlinarith
  intro z hz
  have hz_ball : z ∈ ball c R := closedBall_subset_ball hrR hz
  have hφ_le : ‖φ z‖ ≤ r / R := by
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hφ_maps hz_ball
    rw [hφ_c, dist_zero_right] at hsch
    have hdist : dist z c ≤ r := mem_closedBall.mp hz
    calc ‖φ z‖ ≤ 1 / R * dist z c := hsch
      _ ≤ 1 / R * r := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = r / R := by ring
  have h1_plus_φ : 1 - r / R ≤ ‖(1 : ℂ) + φ z‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖-φ z‖ ≤ ‖(1 : ℂ) - (-φ z)‖ := norm_sub_norm_le 1 (-φ z)
    rw [sub_neg_eq_add, norm_neg, norm_one] at htri
    linarith
  have h1_sub_pos : 0 < 1 - r / R := by
    rw [sub_pos, div_lt_one hR]
    exact hrR
  have h1_plus_ne : (1 : ℂ) + φ z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1_plus_φ
    linarith
  have hg_eq : g z = (2 * M : ℂ) * φ z / (1 + φ z) := by
    have hden := hden_ne z hz_ball
    dsimp only [φ]
    have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    field_simp [hden, h1_plus_ne, hM_ne]
    ring
  have hnorm_2M : ‖(2 * M : ℂ)‖ = 2 * M := by
    rw [show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  calc ‖f z - f c‖ = ‖g z‖ := rfl
    _ = ‖(2 * M : ℂ) * φ z / (1 + φ z)‖ := by rw [hg_eq]
    _ = 2 * M * ‖φ z‖ / ‖(1 : ℂ) + φ z‖ := by rw [norm_div, norm_mul, hnorm_2M]
    _ ≤ 2 * M * (r / R) / (1 - r / R) := by
      gcongr
    _ = 2 * r * M / (R - r) := by
      have hRr : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
      field_simp [hR.ne', hRr]

/-- Variant of Borel–Carathéodory bounding `‖f z‖` directly. -/
theorem borel_caratheodory_norm {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hre : ∀ z ∈ ball c R, (f z - f c).re ≤ M) :
    ∀ z ∈ closedBall c r, ‖f z‖ ≤ ‖f c‖ + 2 * r * M / (R - r) := by
  intro z hz
  calc ‖f z‖ = ‖(f z - f c) + f c‖ := by ring_nf
    _ ≤ ‖f z - f c‖ + ‖f c‖ := norm_add_le _ _
    _ ≤ 2 * r * M / (R - r) + ‖f c‖ := by
      linarith [borel_caratheodory_sub hr hrR hM hf hre z hz]
    _ = ‖f c‖ + 2 * r * M / (R - r) := by ring

/-- Cauchy derivative bound on a shrunken disk via Schwarz lemma (`norm_deriv_le_div_of_mapsTo_ball`):
if `f` is holomorphic on `ball c r` and `‖f z‖ ≤ B` on `ball c r`, then for every `r₀ < r` and
every `w ∈ closedBall c r₀`, `‖deriv f w‖ ≤ 2 * B / (r - r₀)`. -/
theorem norm_deriv_le_of_norm_le_ball {f : ℂ → ℂ} {c : ℂ} {r₀ r B : ℝ}
    (hr₀r : r₀ < r) (_hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hbound : ∀ z ∈ ball c r, ‖f z‖ ≤ B) :
    ∀ w ∈ closedBall c r₀, ‖deriv f w‖ ≤ 2 * B / (r - r₀) := by
  intro w hw
  have hsub : ball w (r - r₀) ⊆ ball c r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    calc dist z c ≤ dist z w + dist w c := dist_triangle z w c
      _ < (r - r₀) + r₀ := add_lt_add_of_lt_of_le hz hw
      _ = r := by ring
  have hw_ball : w ∈ ball c r := closedBall_subset_ball hr₀r hw
  have hmaps : MapsTo f (ball w (r - r₀)) (closedBall (f w) (2 * B)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖f z - f w‖ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hbound z (hsub hz)) (hbound w hw_ball)
      _ = 2 * B := by ring
  exact Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps (sub_pos.mpr hr₀r)

/-- **Hadamard three-circles theorem**:
if `h` is holomorphic on `ball c R` with `0 < r₁ < r₃ < R`, `‖h z‖ ≤ M₁` on the circle
`‖z - c‖ = r₁`, and `‖h z‖ ≤ M₃` on the circle `‖z - c‖ = r₃`, then for every `z` with
`r₁ ≤ ‖z - c‖ ≤ r₃`,
`‖h z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ` where `θ = (log ‖z - c‖ - log r₁) / (log r₃ - log r₁)`. -/
theorem hadamard_three_circles {h : ℂ → ℂ} {c : ℂ} {r₁ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R)
    (hh : DifferentiableOn ℂ h (ball c R))
    (hM₁ : ∀ z : ℂ, ‖z - c‖ = r₁ → ‖h z‖ ≤ M₁)
    (hM₃ : ∀ z : ℂ, ‖z - c‖ = r₃ → ‖h z‖ ≤ M₃) :
    ∀ z : ℂ, r₁ ≤ ‖z - c‖ → ‖z - c‖ ≤ r₃ →
      ‖h z‖ ≤ M₁ ^ (1 - (Real.log ‖z - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
              M₃ ^ ((Real.log ‖z - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  let l := Real.log r₁
  let u := Real.log r₃
  have hlu : l < u := Real.log_lt_log hr₁ hr₁₃
  let H : ℂ → ℂ := fun w ↦ h (c + Complex.exp w)
  have hmaps_strip : MapsTo (fun w : ℂ ↦ c + Complex.exp w)
      (HadamardThreeLines.verticalClosedStrip l u) (closedBall c r₃) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    have hwu : w.re ≤ u := hw.2
    calc Real.exp w.re ≤ Real.exp u := Real.exp_le_exp.mpr hwu
      _ = r₃ := Real.exp_log (lt_trans hr₁ hr₁₃)
  have hH_diff_closed : DifferentiableOn ℂ H (HadamardThreeLines.verticalClosedStrip l u) := by
    refine hh.comp ((differentiableOn_const c).add Complex.differentiable_exp.differentiableOn) ?_
    exact hmaps_strip.mono_right (closedBall_subset_ball hr₃R)
  have hH_dc : DiffContOnCl ℂ H (HadamardThreeLines.verticalStrip l u) := by
    have hcl : closure (HadamardThreeLines.verticalStrip l u) ⊆
        HadamardThreeLines.verticalClosedStrip l u := by
      rw [HadamardThreeLines.verticalStrip, HadamardThreeLines.verticalClosedStrip,
        closure_preimage_re, closure_Ioo hlu.ne]
    exact ⟨hH_diff_closed.mono (fun w hw ↦ ⟨le_of_lt hw.1, le_of_lt hw.2⟩),
      hH_diff_closed.continuousOn.mono hcl⟩
  have hH_bdd : BddAbove ((norm ∘ H) '' HadamardThreeLines.verticalClosedStrip l u) := by
    have hcont : ContinuousOn h (closedBall c r₃) :=
      (hh.mono (closedBall_subset_ball hr₃R)).continuousOn
    obtain ⟨B, hB⟩ := (isCompact_closedBall c r₃).exists_bound_of_continuousOn hcont
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hB (c + Complex.exp w) (hmaps_strip hw)
  have ha : ∀ w ∈ Complex.re ⁻¹' {l}, ‖H w‖ ≤ M₁ := by
    intro w hw
    apply hM₁
    rw [add_sub_cancel_left, Complex.norm_exp]
    have hw' : w.re = l := hw
    rw [hw', Real.exp_log hr₁]
  have hb : ∀ w ∈ Complex.re ⁻¹' {u}, ‖H w‖ ≤ M₃ := by
    intro w hw
    apply hM₃
    rw [add_sub_cancel_left, Complex.norm_exp]
    have hw' : w.re = u := hw
    rw [hw', Real.exp_log (lt_trans hr₁ hr₁₃)]
  intro z hz₁ hz₃
  have hzc_pos : 0 < ‖z - c‖ := lt_of_lt_of_le hr₁ hz₁
  have hzc_ne : z - c ≠ 0 := norm_pos_iff.mp hzc_pos
  let w : ℂ := Complex.log (z - c)
  have hw_re : w.re = Real.log ‖z - c‖ := Complex.log_re (z - c)
  have hw_mem : w ∈ HadamardThreeLines.verticalClosedStrip l u := by
    refine ⟨?_, ?_⟩
    · rw [hw_re]; exact Real.log_le_log hr₁ hz₁
    · rw [hw_re]; exact Real.log_le_log hzc_pos hz₃
  have hHw : H w = h z := by
    dsimp only [H, w]
    rw [Complex.exp_log hzc_ne, add_sub_cancel]
  rw [← hHw, ← hw_re]
  exact HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hlu hw_mem hH_dc hH_bdd ha hb

end GRHDownstream
