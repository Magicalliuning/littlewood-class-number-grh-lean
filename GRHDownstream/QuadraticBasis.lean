module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Integral basis, fundamental discriminant, and Kronecker character of imaginary quadratic fields

For every imaginary quadratic field `K` (`Module.finrank ℚ K = 2`, `IsTotallyComplex K`), we prove:
1. Existence of a `ℤ`-basis `![1, ω]` of `𝓞 K` with `ω^2 = t * ω - n` and
   `NumberField.discr K = t^2 - 4 * n`.
2. Fundamental discriminant properties of `d := NumberField.discr K`:
   `d < 0`, `3 ≤ d.natAbs`, no odd square divides `d`, and exact mod-4 structure.
3. Existence of the non-principal Kronecker character `χ : DirichletCharacter ℂ d.natAbs`
   matching `legendreSym p d` for all odd primes `p` and `0 / 1 / -1` at `p = 2`.
-/

@[expose] public section


open NumberField Complex Polynomial
open scoped BigOperators NumberTheorySymbols

namespace GRHDownstream

/-! ### Helper: coordinates in a `ℤ`-basis `![1, ω]` -/

lemma basis_repr_linear_comb {K : Type*} [Field K] [NumberField K]
    {ω : 𝓞 K} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (a c : ℤ) :
    b.repr ((a : 𝓞 K) + (c : 𝓞 K) * ω) 0 = a ∧
    b.repr ((a : 𝓞 K) + (c : 𝓞 K) * ω) 1 = c := by
  have hcomb : (a : 𝓞 K) + (c : 𝓞 K) * ω = a • b 0 + c • b 1 := by
    rw [hb0, hb1, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  rw [hcomb, map_add, map_zsmul, map_zsmul]
  simp [b.repr_self]

lemma basis_repr_zsmul_eq {K : Type*} [Field K] [NumberField K]
    (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (k : ℤ) (z : 𝓞 K) (i : Fin 2) :
    b.repr ((k : 𝓞 K) * z) i = k * b.repr z i := by
  rw [show (k : 𝓞 K) * z = k • z by rw [zsmul_eq_mul], map_zsmul, Finsupp.smul_apply, smul_eq_mul]

lemma basis_expand_two {K : Type*} [Field K] [NumberField K]
    {ω : 𝓞 K} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (x : 𝓞 K) :
    x = (b.repr x 0 : 𝓞 K) + (b.repr x 1 : 𝓞 K) * ω := by
  have h := (b.sum_repr x).symm
  rw [Fin.sum_univ_two, hb0, hb1] at h
  simpa [zsmul_eq_mul] using h

/-- Exact discriminant formula for a `ℤ`-basis `![1, ω]` with `ω^2 = t * ω - n`. -/
lemma discr_of_basis_one_omega (K : Type*) [Field K] [NumberField K]
    {ω : 𝓞 K} {t n : ℤ} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K)) :
    NumberField.discr K = t ^ 2 - 4 * n := by
  rw [← NumberField.discr_eq_discr K b, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1, mul_one, one_mul]
  have htr1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
    simp
  have htrω : Algebra.trace ℤ (𝓞 K) ω = t := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
    have h00 : Algebra.leftMulMatrix b ω 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1]; simp
    have h11 : Algebra.leftMulMatrix b ω 1 1 = t := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← sq, hωsq, sub_eq_add_neg, add_comm]
      have hcomb := (basis_repr_linear_comb b hb0 hb1 (-n) t).2
      simpa using hcomb
    rw [h00, h11, zero_add]
  have htrω2 : Algebra.trace ℤ (𝓞 K) (ω * ω) = t ^ 2 - 2 * n := by
    rw [← sq, hωsq, map_sub, show (t : 𝓞 K) * ω = t • ω by rw [zsmul_eq_mul], map_zsmul, htrω]
    have htrn : Algebra.trace ℤ (𝓞 K) (n : 𝓞 K) = 2 * n := by
      rw [show (n : 𝓞 K) = n • (1 : 𝓞 K) by simp, map_zsmul, htr1, smul_eq_mul]
      ring
    rw [htrn, smul_eq_mul]
    ring
  rw [htr1, htrω, htrω2]
  ring

/-! ### 1. Integral basis `{1, ω}` and exact discriminant formula -/

/-- `1 : 𝓞 K` is primitive: if `k • x = 1` in `𝓞 K`, then `IsUnit k`. -/
lemma isUnit_of_zsmul_eq_one {K : Type*} [Field K] [NumberField K] {k : ℤ} {x : 𝓞 K}
    (h : k • x = 1) : IsUnit k := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at h
  have hxK : (k : K) * (x : K) = 1 := by
    have := congrArg (algebraMap (𝓞 K) K) h
    simpa [zsmul_eq_mul] using this
  have hinv : (x : K) = algebraMap ℚ K ((k : ℚ)⁻¹) := by
    rw [map_inv₀, map_intCast]
    exact eq_inv_of_mul_eq_one_right hxK
  have hint_Q : IsIntegral ℤ ((k : ℚ)⁻¹) := by
    have hx_int : IsIntegral ℤ (x : K) := x.2
    rw [hinv] at hx_int
    exact isIntegral_algebraMap_iff.mp hx_int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  have hkm : k * m = 1 := by
    have h1 : ((k * m : ℤ) : ℚ) = 1 := by
      push_cast
      have hm' : (m : ℚ) = (k : ℚ)⁻¹ := hm
      rw [hm', mul_inv_cancel₀ (Int.cast_ne_zero.mpr hk0)]
    exact_mod_cast h1
  exact isUnit_iff_exists_inv.mpr ⟨m, hkm⟩

/-- Every quadratic number field `K` (`finrank ℚ K = 2`) admits a `ℤ`-basis `![1, ω]` of `𝓞 K`
with `ω^2 = t * ω - n` (`t, n : ℤ`) and `NumberField.discr K = t^2 - 4 * n`. -/
theorem exists_integral_basis_one_omega (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ (ω : 𝓞 K) (t n : ℤ) (b : Module.Basis (Fin 2) ℤ (𝓞 K)),
      b 0 = 1 ∧ b 1 = ω ∧ ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K) ∧
      NumberField.discr K = t ^ 2 - 4 * n := by
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by rw [RingOfIntegers.rank, hdeg]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K), hrank]
  let e : Module.Basis (Fin 2) ℤ (𝓞 K) :=
    (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)
  let a : ℤ := e.repr 1 0
  let c : ℤ := e.repr 1 1
  have h1_eq : (1 : 𝓞 K) = a • e 0 + c • e 1 := by
    have h := (e.sum_repr 1).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have hgcd : Int.gcd a c = 1 := by
    let g : ℤ := (Int.gcd a c : ℤ)
    obtain ⟨a', ha'⟩ : g ∣ a := Int.gcd_dvd_left a c
    obtain ⟨c', hc'⟩ : g ∣ c := Int.gcd_dvd_right a c
    have hmul : g • (a' • e 0 + c' • e 1) = 1 := by
      rw [smul_add, smul_smul, smul_smul, ← ha', ← hc', ← h1_eq]
    have hu : IsUnit g := isUnit_of_zsmul_eq_one hmul
    have := Int.isUnit_iff.mp hu
    omega
  let u : ℤ := Int.gcdA a c
  let v : ℤ := Int.gcdB a c
  have hbez : a * u + c * v = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    rw [hgcd] at h
    norm_cast at h
    linarith
  let f : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x ↦ ![a * x 0 - v * x 1, c * x 0 + u * x 1]
      invFun := fun y ↦ ![u * y 0 + v * y 1, -c * y 0 + a * y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp; linear_combination x 0 * hbez
        · simp; linear_combination x 1 * hbez
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp; linear_combination y 0 * hbez
        · simp; linear_combination y 1 * hbez }
  let e_fun : 𝓞 K ≃ₗ[ℤ] (Fin 2 → ℤ) := e.equivFun
  let b' : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.ofEquivFun (e_fun.trans f.symm)
  have hb'0 : b' 0 = 1 := by
    apply e_fun.injective
    have h1 : (e_fun.trans f.symm) (b' 0) = Pi.single 0 1 := by
      simp [b']
    have h2 : e_fun (b' 0) = f (Pi.single 0 1) := by
      have := congrArg f h1
      simpa [LinearEquiv.trans_apply] using this
    rw [h2]
    ext i
    fin_cases i
    · change a * (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1 0) -
        v * (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1 1) = e.repr 1 0
      simp [a]
    · change c * (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1 0) +
        u * (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1 1) = e.repr 1 1
      simp [c]
  let ω : 𝓞 K := b' 1
  let t : ℤ := b'.repr (ω ^ 2) 1
  let n : ℤ := -(b'.repr (ω ^ 2) 0)
  have hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K) := by
    have h := basis_expand_two b' hb'0 rfl (ω ^ 2)
    dsimp only [t, n]
    rw [Int.cast_neg, sub_neg_eq_add, add_comm]
    exact h
  have hdiscr : NumberField.discr K = t ^ 2 - 4 * n :=
    discr_of_basis_one_omega K b' hb'0 rfl hωsq
  exact ⟨ω, t, n, b', hb'0, rfl, hωsq, hdiscr⟩

/-! ### 2. Fundamental discriminant properties for imaginary quadratic fields -/

/-- A root of a monic quadratic over `ℤ` is integral over `ℤ`. -/
lemma isIntegral_of_sq_add_mul_add {K : Type*} [Field K] {x : K} {a b : ℤ}
    (h : x ^ 2 + (a : K) * x + (b : K) = 0) : IsIntegral ℤ x := by
  refine ⟨X ^ 2 + (C a * X + C b), ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ?_
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simpa [add_assoc] using h

/-- Fundamental discriminant structure for every imaginary quadratic field `K`. -/
theorem imaginary_quadratic_discr_props (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) [IsTotallyComplex K]
    {ω : 𝓞 K} {t n : ℤ} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K))
    (hdiscr : NumberField.discr K = t ^ 2 - 4 * n) :
    let d := NumberField.discr K
    d < 0 ∧ 3 ≤ d.natAbs ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ((p : ℤ) ^ 2 ∣ d)) ∧
    (t % 2 = 0 → ∃ m : ℤ, d = 4 * m ∧ m < 0 ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m.natAbs) ∧
    (t % 2 ≠ 0 → d % 4 = 1 ∧ Odd d.natAbs ∧ Squarefree d.natAbs) := by
  dsimp only
  set d := NumberField.discr K with hd_def
  have hgt2 : 2 < |d| := NumberField.abs_discr_gt_two (by omega : 1 < Module.finrank ℚ K)
  have hnat3 : 3 ≤ d.natAbs := by
    have : (2 : ℤ) < (d.natAbs : ℤ) := by rwa [← Int.abs_eq_natAbs]
    omega
  have hsq_d : (2 * ω - (t : 𝓞 K)) ^ 2 = (d : 𝓞 K) := by
    have : (2 * ω - (t : 𝓞 K)) ^ 2 = 4 * ω ^ 2 - 4 * (t : 𝓞 K) * ω + (t : 𝓞 K) ^ 2 := by ring
    rw [this, hωsq, hdiscr]
    push_cast
    ring
  have hd_neg : d < 0 := by
    by_contra hge
    push Not at hge
    have hne_inf : Nonempty (InfinitePlace K) := inferInstance
    obtain ⟨w⟩ := hne_inf
    have hnotreal : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)
    let φ : K →+* ℂ := w.embedding
    have hφsq : (φ (2 * (ω : K) - (t : K))) ^ 2 = ((d : ℝ) : ℂ) := by
      have h1 := congrArg (fun x : 𝓞 K ↦ φ (algebraMap (𝓞 K) K x)) hsq_d
      simpa [map_pow, map_sub, map_mul, map_ofNat, map_intCast] using h1
    have hφ_im : (φ (2 * (ω : K) - (t : K))).im = 0 := by
      have him := congrArg Complex.im hφsq
      have hre := congrArg Complex.re hφsq
      simp only [sq, mul_im, mul_re, Complex.ofReal_im, Complex.ofReal_re] at him hre
      have hprod : (φ (2 * (ω : K) - (t : K))).re * (φ (2 * (ω : K) - (t : K))).im = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hre0 | him0
      · rw [hre0] at hre
        have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast hge
        nlinarith
      · exact him0
    have hφω_im : (φ (ω : K)).im = 0 := by
      have h1 : φ (2 * (ω : K) - (t : K)) = 2 * φ (ω : K) - (t : ℂ) := by
        simp [map_sub, map_mul, map_ofNat, map_intCast]
      rw [h1] at hφ_im
      have h2 : (2 * φ (ω : K) - (t : ℂ)).im = 2 * (φ (ω : K)).im := by
        simp [Complex.sub_im, Complex.mul_im]
      linarith
    -- Every `x : K` is a `ℚ`-linear combination of `1` and `ω`, so `φ x ∈ ℝ`
    let bQ : Module.Basis (Fin 2) ℚ K := b.localizationLocalization ℚ (nonZeroDivisors ℤ) K
    have hbQ0 : bQ 0 = 1 := by
      rw [Module.Basis.localizationLocalization_apply, hb0, map_one]
    have hbQ1 : bQ 1 = (ω : K) := by
      rw [Module.Basis.localizationLocalization_apply, hb1]
    have hreal : NumberField.ComplexEmbedding.IsReal φ := by
      rw [NumberField.ComplexEmbedding.isReal_iff]
      ext x
      have hx := (bQ.sum_repr x).symm
      rw [Fin.sum_univ_two, hbQ0, hbQ1, Algebra.smul_def, Algebra.smul_def, mul_one] at hx
      have hφq : ∀ r : ℚ, φ (algebraMap ℚ K r) = (r : ℂ) := fun r ↦ by
        have hcomp : φ.comp (algebraMap ℚ K) = Rat.castHom ℂ := Subsingleton.elim _ _
        exact RingHom.congr_fun hcomp r
      have hφx_im : (φ x).im = 0 := by
        rw [hx, map_add, map_mul, hφq, hφq]
        simp [Complex.add_im, Complex.mul_im, hφω_im]
      exact Complex.conj_eq_iff_im.mpr hφx_im
    exact hnotreal (by rwa [InfinitePlace.isReal_iff])
  have hdvd_coeff1 : ∀ (a c k : ℤ) (z : 𝓞 K), (a : 𝓞 K) + (c : 𝓞 K) * ω = (k : 𝓞 K) * z → k ∣ c := by
    intro a c k z h
    have hr := congrArg (fun u : 𝓞 K ↦ b.repr u 1) h
    rw [(basis_repr_linear_comb b hb0 hb1 a c).2, basis_repr_zsmul_eq] at hr
    exact ⟨b.repr z 1, hr⟩
  have hno_odd_sq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ((p : ℤ) ^ 2 ∣ d) := by
    intro p hp hp2 ⟨k, hk⟩
    let x : K := (2 * (ω : K) - (t : K)) / (p : K)
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hxsq : x ^ 2 + ((0 : ℤ) : K) * x + ((-k : ℤ) : K) = 0 := by
      have hsqK : (2 * (ω : K) - (t : K)) ^ 2 = (d : K) := by
        have := congrArg (algebraMap (𝓞 K) K) hsq_d
        simpa [map_pow, map_sub, map_mul, map_ofNat, map_intCast] using this
      dsimp only [x]
      rw [div_pow, hsqK, hk]
      push_cast
      field_simp [hpK]
      ring
    let z : 𝓞 K := ⟨x, isIntegral_of_sq_add_mul_add hxsq⟩
    have hz : ((-t : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * ω = ((p : ℤ) : 𝓞 K) * z := by
      apply Subtype.ext
      change ((-t : ℤ) : K) + ((2 : ℤ) : K) * (ω : K) = ((p : ℤ) : K) * x
      dsimp only [x]
      push_cast
      field_simp [hpK]
      ring
    have hp_dvd_2 : (p : ℤ) ∣ 2 := hdvd_coeff1 (-t) 2 (p : ℤ) z hz
    have hp_dvd_2' : p ∣ 2 := Int.ofNat_dvd.mp hp_dvd_2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2')
  have heven : t % 2 = 0 → ∃ m : ℤ, d = 4 * m ∧ m < 0 ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m.natAbs := by
    intro ht
    obtain ⟨k, hk⟩ : 2 ∣ t := Int.dvd_of_emod_eq_zero ht
    let m : ℤ := k ^ 2 - n
    have hdm : d = 4 * m := by rw [hdiscr, hk]; dsimp only [m]; ring
    have hm_neg : m < 0 := by omega
    have hωk_sq : ((ω : K) - (k : K)) ^ 2 = (m : K) := by
      have h1 : (ω - (k : 𝓞 K)) ^ 2 = (m : 𝓞 K) := by
        have : (ω - (k : 𝓞 K)) ^ 2 = ω ^ 2 - 2 * (k : 𝓞 K) * ω + (k : 𝓞 K) ^ 2 := by ring
        rw [this, hωsq, hk]
        dsimp only [m]
        push_cast
        ring
      have := congrArg (algebraMap (𝓞 K) K) h1
      simpa [map_pow, map_sub, map_intCast] using this
    have h4_ndvd : ¬ (4 ∣ m) := by
      rintro ⟨r, hr⟩
      let x : K := ((ω : K) - (k : K)) / 2
      have hxsq : x ^ 2 + ((0 : ℤ) : K) * x + ((-r : ℤ) : K) = 0 := by
        dsimp only [x]
        rw [div_pow, hωk_sq, hr]
        push_cast
        ring
      let z : 𝓞 K := ⟨x, isIntegral_of_sq_add_mul_add hxsq⟩
      have hz : ((-k : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * ω = ((2 : ℤ) : 𝓞 K) * z := by
        apply Subtype.ext
        change ((-k : ℤ) : K) + ((1 : ℤ) : K) * (ω : K) = ((2 : ℤ) : K) * x
        dsimp only [x]
        push_cast
        ring
      have h21 : (2 : ℤ) ∣ 1 := hdvd_coeff1 (-k) 1 2 z hz
      omega
    have hm_ne1 : m % 4 ≠ 1 := by
      intro hm1
      obtain ⟨r, hr⟩ : 4 ∣ (1 - m) := by omega
      let x : K := ((ω : K) - (k : K) + 1) / 2
      have hxsq : x ^ 2 + ((-1 : ℤ) : K) * x + ((r : ℤ) : K) = 0 := by
        have h1m : (m : K) = 1 - 4 * (r : K) := by
          have : m = 1 - 4 * r := by linarith
          exact_mod_cast this
        dsimp only [x]
        have : (((ω : K) - (k : K) + 1) / 2) ^ 2 + ((-1 : ℤ) : K) * (((ω : K) - (k : K) + 1) / 2) + ((r : ℤ) : K) =
            (((ω : K) - (k : K)) ^ 2 - (1 - 4 * (r : K))) / 4 := by
          push_cast; ring
        rw [this, hωk_sq, h1m, sub_self, zero_div]
      let z : 𝓞 K := ⟨x, isIntegral_of_sq_add_mul_add hxsq⟩
      have hz : ((1 - k : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * ω = ((2 : ℤ) : 𝓞 K) * z := by
        apply Subtype.ext
        change ((1 - k : ℤ) : K) + ((1 : ℤ) : K) * (ω : K) = ((2 : ℤ) : K) * x
        dsimp only [x]
        push_cast
        ring
      have h21 : (2 : ℤ) ∣ 1 := hdvd_coeff1 (1 - k) 1 2 z hz
      omega
    have hm_mod : m % 4 = 2 ∨ m % 4 = 3 := by omega
    have hm_sqf : Squarefree m.natAbs := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hp_dvd_m : (p : ℤ) ^ 2 ∣ m := by
        have h1 : p ^ 2 ∣ m.natAbs := by simpa [sq] using hp2
        exact Int.ofNat_dvd_left.mpr h1
      by_cases h2 : p = 2
      · subst h2; exact h4_ndvd (by simpa using hp_dvd_m)
      · exact hno_odd_sq p hp h2 (dvd_trans hp_dvd_m ⟨4, by linarith⟩)
    exact ⟨m, hdm, hm_neg, hm_mod, hm_sqf⟩
  have hodd : t % 2 ≠ 0 → d % 4 = 1 ∧ Odd d.natAbs ∧ Squarefree d.natAbs := by
    intro ht
    have hd1 : d % 4 = 1 := by
      have : t % 2 = 1 := by omega
      have : (t * t) % 4 = 1 := by
        have ht' : t = 2 * (t / 2) + 1 := by omega
        have : t * t = 4 * ((t / 2) * (t / 2) + t / 2) + 1 := by nlinarith
        omega
      rw [hdiscr, sq]
      omega
    have hd_odd : Odd d.natAbs := by
      have : d.natAbs % 2 = 1 := by omega
      exact Nat.odd_iff.mpr this
    have hd_sqf : Squarefree d.natAbs := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hp_dvd : (p : ℤ) ^ 2 ∣ d := by
        have h1 : p ^ 2 ∣ d.natAbs := by simpa [sq] using hp2
        exact Int.ofNat_dvd_left.mpr h1
      by_cases h2 : p = 2
      · subst h2; omega
      · exact hno_odd_sq p hp h2 hp_dvd
    exact ⟨hd1, hd_odd, hd_sqf⟩
  exact ⟨hd_neg, hnat3, hno_odd_sq, heven, hodd⟩

/-! ### 3. Kronecker quadratic Dirichlet character `χ_K : DirichletCharacter ℂ |d|` -/

/-- Transport a Dirichlet character along an equality of moduli. -/
def castDirichletChar {m n : ℕ} (h : m = n) (χ : DirichletCharacter ℂ m) :
    DirichletCharacter ℂ n := h ▸ χ

@[simp] lemma castDirichletChar_natCast {m n : ℕ} (h : m = n) (χ : DirichletCharacter ℂ m) (k : ℕ) :
    castDirichletChar h χ (k : ZMod n) = χ (k : ZMod m) := by
  subst h; rfl

lemma castDirichletChar_ne_one {m n : ℕ} (h : m = n) {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    castDirichletChar h χ ≠ 1 := by
  subst h; exact hχ

/-- Jacobi symbol as a complex Dirichlet character modulo any nonzero `q`. -/
noncomputable def jacobiDirichletChar (q : ℕ) [NeZero q] : DirichletCharacter ℂ q where
  toFun a := (jacobiSym (a.val : ℤ) q : ℂ)
  map_one' := by
    rcases eq_or_ne q 1 with rfl | hq1
    · simp
    · have h1 : (1 : ZMod q).val = 1 := ZMod.val_one'' hq1
      rw [h1]; simp
  map_mul' a b := by
    have hmod : (((a * b).val : ℤ) % (q : ℤ)) = (((a.val : ℤ) * (b.val : ℤ)) % (q : ℤ)) := by
      have h1 : (a * b).val = (a.val * b.val) % q := ZMod.val_mul a b
      have h2 : (a * b).val < q := ZMod.val_lt (a * b)
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h2), h1, Int.natCast_emod,
        Nat.cast_mul]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' a ha := by
    have hnc : ¬ Nat.Coprime a.val q := by
      intro hc
      exact ha ((ZMod.isUnit_iff_coprime a.val q).mpr hc |> fun h ↦ by rwa [ZMod.natCast_zmod_val] at h)
    have h0 : jacobiSym (a.val : ℤ) q = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      rw [Int.gcd_natCast_natCast]
      rwa [Nat.coprime_iff_gcd_eq_one] at hnc
    change ((jacobiSym (a.val : ℤ) q : ℤ) : ℂ) = 0
    rw [h0, Int.cast_zero]

@[simp] lemma jacobiDirichletChar_natCast (q n : ℕ) [NeZero q] :
    jacobiDirichletChar q (n : ZMod q) = (jacobiSym (n : ℤ) q : ℂ) := by
  dsimp [jacobiDirichletChar]
  rw [ZMod.val_natCast, Int.natCast_emod, ← jacobiSym.mod_left]

/-- Product of Dirichlet characters of coprime moduli `a, b` via `ZMod.chineseRemainder`. -/
noncomputable def prodDirichletChar {a b : ℕ} (h : a.Coprime b)
    (ψ₁ : DirichletCharacter ℂ a) (ψ₂ : DirichletCharacter ℂ b) :
    DirichletCharacter ℂ (a * b) where
  toFun x := ψ₁ (ZMod.chineseRemainder h x).1 * ψ₂ (ZMod.chineseRemainder h x).2
  map_one' := by simp
  map_mul' x y := by simp [map_mul]; ring
  map_nonunit' x hx := by
    have hcr : ¬ IsUnit (ZMod.chineseRemainder h x) := fun hu ↦ by
      have h1 := hu.map (ZMod.chineseRemainder h).symm.toRingHom
      simp at h1
      exact hx h1
    rw [Prod.isUnit_iff] at hcr
    push Not at hcr
    by_cases h1 : IsUnit (ZMod.chineseRemainder h x).1
    · rw [ψ₂.map_nonunit (hcr h1), mul_zero]
    · rw [ψ₁.map_nonunit h1, zero_mul]

@[simp] lemma prodDirichletChar_natCast {a b : ℕ} (h : a.Coprime b)
    (ψ₁ : DirichletCharacter ℂ a) (ψ₂ : DirichletCharacter ℂ b) (n : ℕ) :
    prodDirichletChar h ψ₁ ψ₂ (n : ZMod (a * b)) = ψ₁ n * ψ₂ n := by
  simp [prodDirichletChar]

/-- Helper: if `ψ₁ u₁ = -1` for a unit `u₁ : (ZMod a)ˣ`, then `prodDirichletChar h ψ₁ ψ₂ ≠ 1`. -/
lemma prodDirichletChar_ne_one_of_neg_one {a b : ℕ} (h : a.Coprime b)
    (ψ₁ : DirichletCharacter ℂ a) (ψ₂ : DirichletCharacter ℂ b)
    {u₁ : (ZMod a)ˣ} (hu₁ : ψ₁ u₁ = -1) :
    prodDirichletChar h ψ₁ ψ₂ ≠ 1 := by
  let x : ZMod (a * b) := (ZMod.chineseRemainder h).symm ((u₁ : ZMod a), 1)
  have hx_cr : ZMod.chineseRemainder h x = ((u₁ : ZMod a), 1) :=
    (ZMod.chineseRemainder h).apply_symm_apply ((u₁ : ZMod a), 1)
  have hux : IsUnit x := by
    have hu : IsUnit ((u₁ : ZMod a), (1 : ZMod b)) := Prod.isUnit_iff.mpr ⟨u₁.isUnit, isUnit_one⟩
    simpa [x] using hu.map (ZMod.chineseRemainder h).symm.toRingHom
  intro h1
  have hv := congrArg (fun (f : DirichletCharacter ℂ (a * b)) ↦ f x) h1
  change ψ₁ (ZMod.chineseRemainder h x).1 * ψ₂ (ZMod.chineseRemainder h x).2 =
    (1 : DirichletCharacter ℂ (a * b)) x at hv
  rw [hx_cr, hu₁, map_one, mul_one, MulChar.one_apply hux] at hv
  norm_num at hv

/-- Helper: if `q` is odd squarefree with `1 < q`, then `jacobiDirichletChar q ≠ 1`. -/
lemma jacobiDirichletChar_ne_one_of_squarefree {q : ℕ} [NeZero q] (hq1 : 1 < q) (hodd : Odd q)
    (hsqf : Squarefree q) : jacobiDirichletChar q ≠ 1 := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hpdvd
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; omega
  have : NeZero r := ⟨hr0⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr ⟨r, hr⟩)
  have hcop : p.Coprime r := by
    by_contra hnc
    have hpr : p ∣ r := hp.dvd_iff_not_coprime.mpr hnc
    exact hp.not_isUnit (hsqf p (by rw [hr]; exact mul_dvd_mul_left p hpr))
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
  let a : ZMod (p * r) := (ZMod.chineseRemainder hcop).symm ((u : ZMod p), 1)
  have ha_cr : ZMod.chineseRemainder hcop a = ((u : ZMod p), 1) :=
    (ZMod.chineseRemainder hcop).apply_symm_apply ((u : ZMod p), 1)
  have ha_p : (a.val : ZMod p) = (u : ZMod p) := by
    have h1 := congrArg Prod.fst ha_cr
    rw [← ZMod.natCast_zmod_val a, map_natCast] at h1
    exact h1
  have ha_r : (a.val : ZMod r) = 1 := by
    have h1 := congrArg Prod.snd ha_cr
    rw [← ZMod.natCast_zmod_val a, map_natCast] at h1
    exact h1
  have hJp : jacobiSym (a.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    have : ((a.val : ℤ) : ZMod p) = (u : ZMod p) := by simpa using ha_p
    rw [this, hu]
  have hJr : jacobiSym (a.val : ℤ) r = 1 := by
    have hmod : (a.val : ℤ) % (r : ℤ) = (1 : ℤ) % (r : ℤ) := by
      have h1 : ((a.val : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa using ha_r
      have h2 := (ZMod.natCast_eq_natCast_iff' a.val 1 r).mp h1
      exact_mod_cast h2
    calc jacobiSym (a.val : ℤ) r = jacobiSym ((a.val : ℤ) % (r : ℤ)) r := jacobiSym.mod_left _ _
      _ = jacobiSym ((1 : ℤ) % (r : ℤ)) r := by rw [hmod]
      _ = jacobiSym 1 r := (jacobiSym.mod_left 1 r).symm
      _ = 1 := jacobiSym.one_left r
  have hJq : jacobiSym (a.val : ℤ) q = -1 := by
    rw [hr, jacobiSym.mul_right, hJp, hJr, mul_one]
  have hu_a : IsUnit a := by
    have hu1 : IsUnit ((u : ZMod p), (1 : ZMod r)) := Prod.isUnit_iff.mpr ⟨u.isUnit, isUnit_one⟩
    simpa [a] using hu1.map (ZMod.chineseRemainder hcop).symm.toRingHom
  have : NeZero (p * r) := ⟨by rw [← hr]; omega⟩
  have hcop_a : Nat.Coprime a.val q := by
    rw [hr]
    exact (ZMod.isUnit_iff_coprime a.val (p * r)).mp (by simpa [ZMod.natCast_zmod_val] using hu_a)
  have hunit_q : IsUnit (a.val : ZMod q) := (ZMod.isUnit_iff_coprime a.val q).mpr hcop_a
  intro h1
  have hval := congrArg (fun (χ : DirichletCharacter ℂ q) ↦ χ (a.val : ZMod q)) h1
  rw [jacobiDirichletChar_natCast, hJq, MulChar.one_apply hunit_q] at hval
  norm_num at hval

/-- Existence of the non-principal Kronecker character `χ : DirichletCharacter ℂ |d|` matching
quadratic splitting for every prime `p` (both odd primes and `p = 2`). -/
theorem exists_kroneckerChar (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    let d := NumberField.discr K
    ∃ (χ : DirichletCharacter ℂ d.natAbs), χ ≠ 1 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → χ p = (legendreSym p d : ℂ)) ∧
      (χ (2 : ℕ) = if 2 ∣ d then 0 else if d % 8 = 1 then 1 else -1) := by
  dsimp only
  set d := NumberField.discr K with hd_def
  obtain ⟨ω, t, n, b, hb0, hb1, hωsq, hdiscr⟩ := exists_integral_basis_one_omega K hdeg
  obtain ⟨hd_neg, hd3, hno_odd_sq, heven, hodd⟩ :=
    imaginary_quadratic_discr_props K hdeg b hb0 hb1 hωsq hdiscr
  have : NeZero d.natAbs := ⟨by omega⟩
  have h2sq_jac : ∀ p : ℕ, Odd p → jacobiSym ((2 : ℤ) ^ 2) p = 1 := by
    intro p hp_odd
    rw [sq, jacobiSym.mul_left, jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    split_ifs <;> omega
  by_cases ht : t % 2 = 0
  · obtain ⟨m, hdm, hm_neg, hm_mod, hm_sqf⟩ := heven ht
    rcases hm_mod with hm2 | hm3
    · -- `m % 4 = 2`: `m = -2 * q`, `q` odd, `d.natAbs = 8 * q`
      let q : ℕ := m.natAbs / 2
      have hm_eq : m = -2 * (q : ℤ) := by omega
      have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
      have hd_nat : 8 * q = d.natAbs := by omega
      have hcop : Nat.Coprime 8 q := by
        have h2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h ↦ Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr h))
        simpa using h2q.pow_left 3
      have : NeZero q := ⟨by omega⟩
      by_cases hq1 : q % 4 = 1
      · let ψ₈ : DirichletCharacter ℂ 8 := ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)
        let χ₀ : DirichletCharacter ℂ (8 * q) := prodDirichletChar hcop ψ₈ (jacobiDirichletChar q)
        let χ : DirichletCharacter ℂ d.natAbs := castDirichletChar hd_nat χ₀
        have hχ_nat : ∀ k : ℕ, χ (k : ZMod d.natAbs) = (ZMod.χ₈' k : ℂ) * (jacobiSym (k : ℤ) q : ℂ) := by
          intro k
          rw [castDirichletChar_natCast, prodDirichletChar_natCast, jacobiDirichletChar_natCast]
          simp [ψ₈]
        have hχ_ne1 : χ ≠ 1 := by
          refine castDirichletChar_ne_one hd_nat
            (prodDirichletChar_ne_one_of_neg_one hcop ψ₈ (jacobiDirichletChar q)
              (u₁ := (ZMod.unitOfCoprime 5 (by decide))) ?_)
          change ((ZMod.χ₈' (5 : ZMod 8) : ℤ) : ℂ) = -1
          norm_num [show ZMod.χ₈' (5 : ZMod 8) = -1 by decide]
        refine ⟨χ, hχ_ne1, ?_, ?_⟩
        · intro p hp hp2
          have hp_odd : Odd p := hp.1.odd_of_ne_two hp2
          rw [hχ_nat p]
          have hd_eq : d = (-1 : ℤ) * (2 : ℤ) * (q : ℤ) * (2 : ℤ) ^ 2 := by linarith
          have hleg : (legendreSym p d : ℤ) = ZMod.χ₈' p * jacobiSym (p : ℤ) q := by
            rw [jacobiSym.legendreSym.to_jacobiSym, hd_eq, jacobiSym.mul_left, jacobiSym.mul_left,
              jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd, jacobiSym.at_two hp_odd,
              h2sq_jac p hp_odd, mul_one,
              jacobiSym.quadratic_reciprocity_one_mod_four hq1 hp_odd]
            have hχ8' : (ZMod.χ₄ p : ℤ) * (ZMod.χ₈ p : ℤ) = ZMod.χ₈' p := by
              rw [ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈'_nat_eq_if_mod_eight]
              have : p % 2 = 1 := Nat.odd_iff.mp hp_odd
              have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
              rcases hmod with h | h | h | h <;> simp [h, show p % 4 = (p % 8) % 4 by omega, show p % 2 = (p % 8) % 2 by omega]
            rw [hχ8']
          exact_mod_cast hleg.symm
        · have h2d : 2 ∣ d := by omega
          simp only [h2d, ↓reduceIte]
          rw [hχ_nat 2]
          simp
      · have hq3 : q % 4 = 3 := by have := Nat.odd_iff.mp hq_odd; omega
        let ψ₈ : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
        let χ₀ : DirichletCharacter ℂ (8 * q) := prodDirichletChar hcop ψ₈ (jacobiDirichletChar q)
        let χ : DirichletCharacter ℂ d.natAbs := castDirichletChar hd_nat χ₀
        have hχ_nat : ∀ k : ℕ, χ (k : ZMod d.natAbs) = (ZMod.χ₈ k : ℂ) * (jacobiSym (k : ℤ) q : ℂ) := by
          intro k
          rw [castDirichletChar_natCast, prodDirichletChar_natCast, jacobiDirichletChar_natCast]
          simp [ψ₈]
        have hχ_ne1 : χ ≠ 1 := by
          refine castDirichletChar_ne_one hd_nat
            (prodDirichletChar_ne_one_of_neg_one hcop ψ₈ (jacobiDirichletChar q)
              (u₁ := (ZMod.unitOfCoprime 3 (by decide))) ?_)
          change ((ZMod.χ₈ (3 : ZMod 8) : ℤ) : ℂ) = -1
          norm_num [show ZMod.χ₈ (3 : ZMod 8) = -1 by decide]
        refine ⟨χ, hχ_ne1, ?_, ?_⟩
        · intro p hp hp2
          have hp_odd : Odd p := hp.1.odd_of_ne_two hp2
          rw [hχ_nat p]
          have hd_eq : d = (-1 : ℤ) * (2 : ℤ) * (q : ℤ) * (2 : ℤ) ^ 2 := by linarith
          have hleg : (legendreSym p d : ℤ) = ZMod.χ₈ p * jacobiSym (p : ℤ) q := by
            rw [jacobiSym.legendreSym.to_jacobiSym, hd_eq, jacobiSym.mul_left, jacobiSym.mul_left,
              jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd, jacobiSym.at_two hp_odd,
              h2sq_jac p hp_odd, mul_one]
            have hqr : jacobiSym (q : ℤ) p = ZMod.χ₄ p * jacobiSym (p : ℤ) q := by
              by_cases hp1 : p % 4 = 1
              · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hp1,
                  ZMod.χ₄_nat_one_mod_four hp1, one_mul]
              · have hp3 : p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
                rw [jacobiSym.quadratic_reciprocity_three_mod_four hq3 hp3]
                have hχ4p : ZMod.χ₄ p = -1 := by rw [ZMod.χ₄_nat_eq_if_mod_four]; omega
                rw [hχ4p]; ring
            have hχ4sq : (ZMod.χ₄ p : ℤ) * (ZMod.χ₄ p : ℤ) = 1 := by
              have : p % 2 = 1 := Nat.odd_iff.mp hp_odd
              rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> omega
            rw [hqr]
            linear_combination jacobiSym (p : ℤ) q * ZMod.χ₈ p * hχ4sq
          exact_mod_cast hleg.symm
        · have h2d : 2 ∣ d := by omega
          simp only [h2d, ↓reduceIte]
          rw [hχ_nat 2]
          simp
    · -- `m % 4 = 3`: `m = -q`, `q ≡ 1 (mod 4)`, `d.natAbs = 4 * q`
      let q : ℕ := m.natAbs
      have hm_eq : m = -(q : ℤ) := by omega
      have hq1 : q % 4 = 1 := by omega
      have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
      have hd_nat : 4 * q = d.natAbs := by omega
      have hcop : Nat.Coprime 4 q := by
        have h2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h ↦ Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr h))
        simpa using h2q.pow_left 2
      have : NeZero q := ⟨by omega⟩
      let ψ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
      let χ₀ : DirichletCharacter ℂ (4 * q) := prodDirichletChar hcop ψ₄ (jacobiDirichletChar q)
      let χ : DirichletCharacter ℂ d.natAbs := castDirichletChar hd_nat χ₀
      have hχ_nat : ∀ k : ℕ, χ (k : ZMod d.natAbs) = (ZMod.χ₄ k : ℂ) * (jacobiSym (k : ℤ) q : ℂ) := by
        intro k
        rw [castDirichletChar_natCast, prodDirichletChar_natCast, jacobiDirichletChar_natCast]
        simp [ψ₄]
      have hχ_ne1 : χ ≠ 1 := by
        refine castDirichletChar_ne_one hd_nat
          (prodDirichletChar_ne_one_of_neg_one hcop ψ₄ (jacobiDirichletChar q)
            (u₁ := (ZMod.unitOfCoprime 3 (by decide))) ?_)
        change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1
        norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
      refine ⟨χ, hχ_ne1, ?_, ?_⟩
      · intro p hp hp2
        have hp_odd : Odd p := hp.1.odd_of_ne_two hp2
        rw [hχ_nat p]
        have hd_eq : d = (-1 : ℤ) * (q : ℤ) * (2 : ℤ) ^ 2 := by linarith
        have hleg : (legendreSym p d : ℤ) = ZMod.χ₄ p * jacobiSym (p : ℤ) q := by
          rw [jacobiSym.legendreSym.to_jacobiSym, hd_eq, jacobiSym.mul_left, jacobiSym.mul_left,
            jacobiSym.at_neg_one hp_odd, h2sq_jac p hp_odd, mul_one,
            jacobiSym.quadratic_reciprocity_one_mod_four hq1 hp_odd]
        exact_mod_cast hleg.symm
      · have h2d : 2 ∣ d := by omega
        simp only [h2d, ↓reduceIte]
        rw [hχ_nat 2]
        simp
  · -- `t % 2 ≠ 0`: `d % 4 = 1`, `D = d.natAbs ≡ 3 (mod 4)` odd squarefree
    obtain ⟨hd1, hd_odd, hd_sqf⟩ := hodd ht
    set D : ℕ := d.natAbs with hD_def
    have hD_odd : Odd D := by simpa [hD_def, hd_def] using hd_odd
    have hD_sqf : Squarefree D := by simpa [hD_def, hd_def] using hd_sqf
    have hD3 : D % 4 = 3 := by omega
    let χ : DirichletCharacter ℂ D := jacobiDirichletChar D
    have hχ_ne1 : χ ≠ 1 := jacobiDirichletChar_ne_one_of_squarefree (by omega) hD_odd hD_sqf
    refine ⟨χ, hχ_ne1, ?_, ?_⟩
    · intro p hp hp2
      have hp_odd : Odd p := hp.1.odd_of_ne_two hp2
      rw [show χ p = (jacobiSym (p : ℤ) D : ℂ) from jacobiDirichletChar_natCast D p]
      have hd_eq : d = (-1 : ℤ) * (D : ℤ) := by omega
      have hleg : (legendreSym p d : ℤ) = jacobiSym (p : ℤ) D := by
        rw [jacobiSym.legendreSym.to_jacobiSym, hd_eq, jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd]
        by_cases hp1 : p % 4 = 1
        · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hD_odd hp1,
            ZMod.χ₄_nat_one_mod_four hp1, one_mul]
        · have hp3 : p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
          rw [jacobiSym.quadratic_reciprocity_three_mod_four hD3 hp3]
          have hχ4p : ZMod.χ₄ p = -1 := by rw [ZMod.χ₄_nat_eq_if_mod_four]; omega
          rw [hχ4p]; ring
      exact_mod_cast hleg.symm
    · have h2nd : ¬ (2 ∣ d) := by omega
      simp only [h2nd, ↓reduceIte]
      rw [show χ (2 : ℕ) = (jacobiSym 2 D : ℂ) from jacobiDirichletChar_natCast D 2,
        jacobiSym.at_two hD_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hDodd : D % 2 = 1 := Nat.odd_iff.mp hD_odd
      have hcases : (d % 8 = 1 ∧ D % 8 = 7) ∨ (d % 8 = 5 ∧ D % 8 = 3) := by omega
      rcases hcases with ⟨h1, h7⟩ | ⟨h5, h3⟩
      · simp [h1, h7, hDodd]
      · simp [h5, h3, hDodd]

end GRHDownstream
