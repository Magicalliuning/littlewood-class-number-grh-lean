module

public import GRHDownstream.QuadraticBasis
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Quadratic Dedekind zeta factorization for all imaginary quadratic fields

Using the integral basis `{1, ω}` and Kronecker character `χ` from `QuadraticBasis.lean`, we prove:
1. Multiplicativity of `idealNormCount K` on coprime integers via `L ↦ (L ⊔ (m), L ⊔ (n))`.
2. Prime-power ideal counting `idealNormCount K (p^k) = ∑_{j=0}^k χ(p)^j` in all three splitting
   cases (inert, ramified, split), including `p = 2`.
3. Dedekind zeta factorization `NumberField.dedekindZeta K s = riemannZeta s * χ.LFunction s` for
   all real `s > 1` via `LSeries_convolution'`.
-/

@[expose] public section


open NumberField Ideal Complex
open scoped BigOperators

namespace GRHDownstream

private lemma zmod2_ramified (z : ZMod 2) : z ^ 2 - 0 * z + z = 0 := by fin_cases z <;> decide
private lemma zmod2_inert (z : ZMod 2) : z ^ 2 - 1 * z + 1 ≠ 0 := by fin_cases z <;> decide

instance instNeZeroNatAbsDiscr (K : Type*) [Field K] [NumberField K] :
    NeZero (NumberField.discr K).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩

/-- Number of integral ideals of `𝓞 K` with absolute norm `m`. -/
noncomputable def idealNormCount (K : Type*) [Field K] [NumberField K] (m : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m}

/-- Equality of nonzero ideals from inclusion and equal `absNorm`. -/
lemma eq_of_le_of_absNorm_eq {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (hle : I ≤ J) (hnorm : Ideal.absNorm I = Ideal.absNorm J) (h0 : Ideal.absNorm J ≠ 0) :
    I = J := by
  obtain ⟨H, hH⟩ := Ideal.dvd_iff_le.mpr hle
  have hmul : Ideal.absNorm I = Ideal.absNorm J * Ideal.absNorm H := by rw [hH, map_mul]
  have hH1 : Ideal.absNorm H = 1 := by
    have : Ideal.absNorm J * 1 = Ideal.absNorm J * Ideal.absNorm H := by rw [mul_one, ← hmul, hnorm]
    exact (Nat.mul_left_cancel (Nat.pos_of_ne_zero h0) this).symm
  rw [hH, Ideal.absNorm_eq_one_iff.mp hH1, Ideal.mul_top]

/-- `idealNormCount K 1 = 1`. -/
lemma idealNormCount_one (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 1 = 1 := by
  dsimp only [idealNormCount]
  have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
    { default := ⟨⊤, Ideal.absNorm_top⟩
      uniq := fun ⟨I, hI⟩ ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
  exact Nat.card_unique

/-- Multiplicativity of `idealNormCount K` on coprime integers `m, n` via `L ↦ (L ⊔ (m), L ⊔ (n))`. -/
lemma idealNormCount_mul_of_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hcop : m.Coprime n) :
    idealNormCount K (m * n) = idealNormCount K m * idealNormCount K n := by
  dsimp only [idealNormCount]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.coprime_zero_left] at hcop
    subst hcop
    have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
      { default := ⟨⊤, Ideal.absNorm_top⟩
        uniq := fun ⟨I, hI⟩ ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
    simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.coprime_zero_right] at hcop
    subst hcop
    have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
      { default := ⟨⊤, Ideal.absNorm_top⟩
        uniq := fun ⟨I, hI⟩ ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
    simp
  have hsup_mn : Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hbez : (Int.gcd m n : ℤ) = (m : ℤ) * Int.gcdA m n + (n : ℤ) * Int.gcdB m n :=
      Int.gcd_eq_gcd_ab m n
    have hg1 : Int.gcd m n = 1 := by simpa using hcop
    rw [hg1] at hbez
    have h1 : (1 : 𝓞 K) = (Int.gcdA m n : 𝓞 K) * (m : 𝓞 K) + (Int.gcdB m n : 𝓞 K) * (n : 𝓞 K) := by
      have := congrArg (Int.cast : ℤ → 𝓞 K) hbez
      push_cast at this
      linear_combination this
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
  let toFun : {I : Ideal (𝓞 K) // Ideal.absNorm I = m} × {J : Ideal (𝓞 K) // Ideal.absNorm J = n} →
      {L : Ideal (𝓞 K) // Ideal.absNorm L = m * n} :=
    fun ⟨I, J⟩ ↦ ⟨I.1 * J.1, by rw [map_mul, I.2, J.2]⟩
  have hinv_props : ∀ L : {L : Ideal (𝓞 K) // Ideal.absNorm L = m * n},
      Ideal.absNorm (L.1 ⊔ Ideal.span {(m : 𝓞 K)}) = m ∧
      Ideal.absNorm (L.1 ⊔ Ideal.span {(n : 𝓞 K)}) = n ∧
      (L.1 ⊔ Ideal.span {(m : 𝓞 K)}) * (L.1 ⊔ Ideal.span {(n : 𝓞 K)}) = L.1 := by
    intro ⟨L, hL⟩
    let I := L ⊔ Ideal.span {(m : 𝓞 K)}
    let J := L ⊔ Ideal.span {(n : 𝓞 K)}
    have hmn_le : Ideal.span {((m * n : ℕ) : 𝓞 K)} ≤ L := by
      rw [← hL]; exact Ideal.span_singleton_absNorm_le L
    have hIJ_le : I * J ≤ L := by
      dsimp only [I, J]
      rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
        (sup_le Ideal.mul_le_left ?_)
      rw [Ideal.span_singleton_mul_span_singleton]
      simpa [Nat.cast_mul] using hmn_le
    have hL_le : L ≤ I * J := by
      have h1 : L * Ideal.span {(m : 𝓞 K)} ≤ I * J := by
        calc L * Ideal.span {(m : 𝓞 K)}
            ≤ J * I := Ideal.mul_mono le_sup_left le_sup_right
          _ = I * J := mul_comm _ _
      have h2 : L * Ideal.span {(n : 𝓞 K)} ≤ I * J :=
        Ideal.mul_mono le_sup_left le_sup_right
      calc L = L * ⊤ := (Ideal.mul_top L).symm
        _ = L * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := by rw [hsup_mn]
        _ = L * Ideal.span {(m : 𝓞 K)} ⊔ L * Ideal.span {(n : 𝓞 K)} := Ideal.mul_sup _ _ _
        _ ≤ I * J := sup_le h1 h2
    have hIJ : I * J = L := le_antisymm hIJ_le hL_le
    have hIdvd1 : Ideal.absNorm I ∣ m * n := hL ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_left
    have hIdvd2 : Ideal.absNorm I ∣ m ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast m]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hIdvd : Ideal.absNorm I ∣ m := by
      have hg : Nat.gcd (m * n) (m ^ Module.finrank ℤ (𝓞 K)) ∣ m := by
        have hpos : 0 < Module.finrank ℤ (𝓞 K) := by
          rw [RingOfIntegers.rank]; exact Module.finrank_pos
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hr, pow_succ', Nat.gcd_mul_left]
        have hcop' : n.Coprime (m ^ r) := hcop.symm.pow_right r
        rw [hcop'.gcd_eq_one, mul_one]
      exact dvd_trans (Nat.dvd_gcd hIdvd1 hIdvd2) hg
    have hJdvd1 : Ideal.absNorm J ∣ m * n := hL ▸ Ideal.absNorm_dvd_absNorm_of_le le_sup_left
    have hJdvd2 : Ideal.absNorm J ∣ n ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast n]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hJdvd : Ideal.absNorm J ∣ n := by
      have hg : Nat.gcd (m * n) (n ^ Module.finrank ℤ (𝓞 K)) ∣ n := by
        have hpos : 0 < Module.finrank ℤ (𝓞 K) := by
          rw [RingOfIntegers.rank]; exact Module.finrank_pos
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hr, pow_succ', mul_comm m n, Nat.gcd_mul_left]
        have hcop' : m.Coprime (n ^ r) := hcop.pow_right r
        rw [hcop'.gcd_eq_one, mul_one]
      exact dvd_trans (Nat.dvd_gcd hJdvd1 hJdvd2) hg
    have hprod : Ideal.absNorm I * Ideal.absNorm J = m * n := by rw [← map_mul, hIJ, hL]
    have hIpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (fun h ↦ by simp [h, hm0, hn0] at hprod)
    have hJpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (fun h ↦ by simp [h, hm0, hn0] at hprod)
    have hIle : Ideal.absNorm I ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hIdvd
    have hJle : Ideal.absNorm J ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hJdvd
    exact ⟨by nlinarith, by nlinarith, hIJ⟩
  let invFun : {L : Ideal (𝓞 K) // Ideal.absNorm L = m * n} →
      {I : Ideal (𝓞 K) // Ideal.absNorm I = m} × {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
    fun L ↦ (⟨L.1 ⊔ Ideal.span {(m : 𝓞 K)}, (hinv_props L).1⟩,
             ⟨L.1 ⊔ Ideal.span {(n : 𝓞 K)}, (hinv_props L).2.1⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
    apply Prod.ext <;> apply Subtype.ext
    · have hmI : Ideal.span {(m : 𝓞 K)} ≤ I := hI ▸ Ideal.span_singleton_absNorm_le I
      have hnJ : Ideal.span {(n : 𝓞 K)} ≤ J := hJ ▸ Ideal.span_singleton_absNorm_le J
      have hJm : J ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ :=
        top_unique (hsup_mn ▸ sup_le le_sup_right (hnJ.trans le_sup_left))
      have hle : (I * J) ⊔ Ideal.span {(m : 𝓞 K)} ≤ I := sup_le Ideal.mul_le_left hmI
      have hge : I ≤ (I * J) ⊔ Ideal.span {(m : 𝓞 K)} := by
        calc I = I * ⊤ := (Ideal.mul_top I).symm
          _ = I * (J ⊔ Ideal.span {(m : 𝓞 K)}) := by rw [hJm]
          _ = I * J ⊔ I * Ideal.span {(m : 𝓞 K)} := Ideal.mul_sup _ _ _
          _ ≤ I * J ⊔ Ideal.span {(m : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_right _
      exact le_antisymm hle hge
    · have hmI : Ideal.span {(m : 𝓞 K)} ≤ I := hI ▸ Ideal.span_singleton_absNorm_le I
      have hnJ : Ideal.span {(n : 𝓞 K)} ≤ J := hJ ▸ Ideal.span_singleton_absNorm_le J
      have hIn : I ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ :=
        top_unique (hsup_mn ▸ sup_le (hmI.trans le_sup_left) le_sup_right)
      have hle : (I * J) ⊔ Ideal.span {(n : 𝓞 K)} ≤ J := sup_le Ideal.mul_le_right hnJ
      have hge : J ≤ (I * J) ⊔ Ideal.span {(n : 𝓞 K)} := by
        calc J = ⊤ * J := (Ideal.top_mul J).symm
          _ = (I ⊔ Ideal.span {(n : 𝓞 K)}) * J := by rw [hIn]
          _ = I * J ⊔ Ideal.span {(n : 𝓞 K)} * J := Ideal.sup_mul _ _ _
          _ ≤ I * J ⊔ Ideal.span {(n : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_left _
      exact le_antisymm hle hge
  have hright : Function.RightInverse invFun toFun := fun L ↦ Subtype.ext (hinv_props L).2.2
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨invFun, toFun, hright, hleft⟩

/-- Multiplication coordinates in a `ℤ`-basis `![1, ω]` with `ω^2 = t * ω - n`. -/
lemma basis_repr_mul_two {K : Type*} [Field K] [NumberField K]
    {ω : 𝓞 K} {t n : ℤ} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K))
    (x y : 𝓞 K) :
    b.repr (x * y) 0 = b.repr x 0 * b.repr y 0 - b.repr x 1 * b.repr y 1 * n ∧
    b.repr (x * y) 1 = b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0 + b.repr x 1 * b.repr y 1 * t := by
  have hx := basis_expand_two b hb0 hb1 x
  have hy := basis_expand_two b hb0 hb1 y
  have hxy : x * y = ((b.repr x 0 * b.repr y 0 - b.repr x 1 * b.repr y 1 * n : ℤ) : 𝓞 K) +
      ((b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0 + b.repr x 1 * b.repr y 1 * t : ℤ) : 𝓞 K) * ω := by
    conv_lhs => rw [hx, hy]
    have hsq : ω * ω = (t : 𝓞 K) * ω - (n : 𝓞 K) := by rw [← sq, hωsq]
    push_cast
    linear_combination (b.repr x 1 : 𝓞 K) * (b.repr y 1 : 𝓞 K) * hsq
  rw [hxy]
  exact basis_repr_linear_comb b hb0 hb1 _ _

/-- Quotient of `𝓞 K` by `span {(p), ω - r}` has cardinality `p` whenever `r^2 - t r + n ≡ 0 (mod p)`. -/
lemma absNorm_prime_ideal_of_root {K : Type*} [Field K] [NumberField K]
    {ω : 𝓞 K} {t n : ℤ} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K))
    {p : ℕ} [hp : Fact p.Prime] {r : ℤ}
    (hroot : ((r ^ 2 - t * r + n : ℤ) : ZMod p) = 0) :
    let P := Ideal.span {(p : 𝓞 K), ω - (r : 𝓞 K)}
    Ideal.absNorm P = p ∧ P.IsPrime := by
  intro P
  let φ : 𝓞 K →+* ZMod p :=
    { toFun := fun x ↦ ((b.repr x 0 + b.repr x 1 * r : ℤ) : ZMod p)
      map_one' := by
        have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * ω := by simp
        rw [h1, (basis_repr_linear_comb b hb0 hb1 1 0).1, (basis_repr_linear_comb b hb0 hb1 1 0).2]
        simp
      map_mul' := fun x y ↦ by
        obtain ⟨hr0, hr1⟩ := basis_repr_mul_two b hb0 hb1 hωsq x y
        rw [hr0, hr1]
        have hroot' : (r : ZMod p) ^ 2 = (t : ZMod p) * (r : ZMod p) - (n : ZMod p) := by
          push_cast at hroot
          linear_combination hroot
        push_cast
        linear_combination -((b.repr x 1 : ZMod p) * (b.repr y 1 : ZMod p)) * hroot'
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [map_add, Finsupp.add_apply]; push_cast; ring }
  have hφ_surj : Function.Surjective φ := by
    intro z
    refine ⟨((z.val : ℤ) : 𝓞 K), ?_⟩
    have hz : ((z.val : ℤ) : 𝓞 K) = ((z.val : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * ω := by simp
    change ((b.repr ((z.val : ℤ) : 𝓞 K) 0 + b.repr ((z.val : ℤ) : 𝓞 K) 1 * r : ℤ) : ZMod p) = z
    rw [hz, (basis_repr_linear_comb b hb0 hb1 (z.val : ℤ) 0).1,
        (basis_repr_linear_comb b hb0 hb1 (z.val : ℤ) 0).2]
    simp
  have hker : RingHom.ker φ = P := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx
      have hx_eq : x = (q : 𝓞 K) * (p : 𝓞 K) + (b.repr x 1 : 𝓞 K) * (ω - (r : 𝓞 K)) := by
        conv_lhs => rw [basis_expand_two b hb0 hb1 x]
        have hq' : (b.repr x 0 : 𝓞 K) = (q : 𝓞 K) * (p : 𝓞 K) - (b.repr x 1 : 𝓞 K) * (r : 𝓞 K) := by
          have : b.repr x 0 = q * p - b.repr x 1 * r := by linarith
          exact_mod_cast this
        rw [hq']; ring
      rw [hx_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        change ((b.repr (p : 𝓞 K) 0 + b.repr (p : 𝓞 K) 1 * r : ℤ) : ZMod p) = 0
        have hp_eq : (p : 𝓞 K) = ((p : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * ω := by simp
        rw [hp_eq, (basis_repr_linear_comb b hb0 hb1 (p : ℤ) 0).1,
            (basis_repr_linear_comb b hb0 hb1 (p : ℤ) 0).2]
        simp
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        change ((b.repr (ω - (r : 𝓞 K)) 0 + b.repr (ω - (r : 𝓞 K)) 1 * r : ℤ) : ZMod p) = 0
        have hωr : ω - (r : 𝓞 K) = ((-r : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * ω := by push_cast; ring
        rw [hωr, (basis_repr_linear_comb b hb0 hb1 (-r) 1).1,
            (basis_repr_linear_comb b hb0 hb1 (-r) 1).2]
        simp
  have hequiv : (𝓞 K ⧸ P) ≃+* ZMod p :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have hnorm : Ideal.absNorm P = p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hequiv.toEquiv, Nat.card_zmod]
  have hprime : P.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ (Nat.prime_iff.mp hp.1).irreducible)
  exact ⟨hnorm, hprime⟩

/-- If `X^2 - t X + n` has NO root in `ZMod p`, then `span {(p : 𝓞 K)}` is prime. -/
lemma span_prime_of_no_root {K : Type*} [Field K] [NumberField K]
    {ω : 𝓞 K} {t n : ℤ} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K))
    {p : ℕ} [hp : Fact p.Prime]
    (hno : ∀ r : ZMod p, r ^ 2 - (t : ZMod p) * r + (n : ZMod p) ≠ 0) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime := by
  have hne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro htop
    have h1 := Ideal.absNorm_span_natCast (S := 𝓞 K) p
    rw [htop, Ideal.absNorm_top] at h1
    have hpos : 0 < Module.finrank ℤ (𝓞 K) := by
      rw [RingOfIntegers.rank]; exact Module.finrank_pos
    have hgt : 1 < p ^ Module.finrank ℤ (𝓞 K) := one_lt_pow₀ hp.1.one_lt hpos.ne'
    omega
  rw [Ideal.isPrime_iff]
  refine ⟨hne_top, ?_⟩
  intro x y hxy
  have hmem_iff : ∀ u : 𝓞 K, u ∈ Ideal.span {(p : 𝓞 K)} ↔
      ((b.repr u 0 : ZMod p) = 0 ∧ (b.repr u 1 : ZMod p) = 0) := by
    intro u
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      rw [show (p : 𝓞 K) * q = ((p : ℤ) : 𝓞 K) * q by simp, basis_repr_zsmul_eq, basis_repr_zsmul_eq]
      simp
    · rintro ⟨h0, h1⟩
      obtain ⟨q₀, hq₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      obtain ⟨q₁, hq₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
      refine ⟨(q₀ : 𝓞 K) + (q₁ : 𝓞 K) * ω, ?_⟩
      conv_lhs => rw [basis_expand_two b hb0 hb1 u]
      rw [hq₀, hq₁]
      push_cast; ring
  have hprod := (hmem_iff (x * y)).mp hxy
  obtain ⟨hr0, hr1⟩ := basis_repr_mul_two b hb0 hb1 hωsq x y
  let a₁ : ZMod p := b.repr x 0
  let c₁ : ZMod p := b.repr x 1
  let a₂ : ZMod p := b.repr y 0
  let c₂ : ZMod p := b.repr y 1
  have heq0 : a₁ * a₂ - c₁ * c₂ * (n : ZMod p) = 0 := by
    simpa [a₁, c₁, a₂, c₂, hr0] using hprod.1
  have heq1 : a₁ * c₂ + c₁ * a₂ + c₁ * c₂ * (t : ZMod p) = 0 := by
    simpa [a₁, c₁, a₂, c₂, hr1] using hprod.2
  have hnorm_zero : ∀ a c : ZMod p, a ^ 2 + (t : ZMod p) * a * c + (n : ZMod p) * c ^ 2 = 0 →
      a = 0 ∧ c = 0 := by
    intro a c hN
    by_cases hc : c = 0
    · subst hc; simp at hN; exact ⟨hN, rfl⟩
    · exfalso
      let r : ZMod p := -(a * c⁻¹)
      have hr : r ^ 2 - (t : ZMod p) * r + (n : ZMod p) = 0 := by
        dsimp only [r]
        have hmul : (-(a * c⁻¹)) ^ 2 - (t : ZMod p) * -(a * c⁻¹) + (n : ZMod p) =
            (a ^ 2 + (t : ZMod p) * a * c + (n : ZMod p) * c ^ 2) * (c⁻¹) ^ 2 := by
          field_simp [hc]; ring
        rw [hmul, hN, zero_mul]
      exact hno r hr
  have hN_mul : (a₁ ^ 2 + (t : ZMod p) * a₁ * c₁ + (n : ZMod p) * c₁ ^ 2) *
      (a₂ ^ 2 + (t : ZMod p) * a₂ * c₂ + (n : ZMod p) * c₂ ^ 2) = 0 := by
    have hident : (a₁ ^ 2 + (t : ZMod p) * a₁ * c₁ + (n : ZMod p) * c₁ ^ 2) *
        (a₂ ^ 2 + (t : ZMod p) * a₂ * c₂ + (n : ZMod p) * c₂ ^ 2) =
        (a₁ * a₂ - c₁ * c₂ * (n : ZMod p)) ^ 2 +
        (t : ZMod p) * (a₁ * a₂ - c₁ * c₂ * (n : ZMod p)) * (a₁ * c₂ + c₁ * a₂ + c₁ * c₂ * (t : ZMod p)) +
        (n : ZMod p) * (a₁ * c₂ + c₁ * a₂ + c₁ * c₂ * (t : ZMod p)) ^ 2 := by ring
    rw [hident, heq0, heq1]; ring
  rcases mul_eq_zero.mp hN_mul with hN1 | hN2
  · left; exact (hmem_iff x).mpr (hnorm_zero a₁ c₁ hN1)
  · right; exact (hmem_iff y).mpr (hnorm_zero a₂ c₂ hN2)

/-- Divisors of a prime ideal power `P^m` in a Dedekind domain are `P^j` for `j ≤ m`. -/
lemma ideal_eq_pow_of_dvd_prime_pow {K : Type*} [Field K] [NumberField K]
    {P I : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {m : ℕ} (hdvd : I ∣ P ^ m) :
    ∃ j ≤ m, I = P ^ j := by
  have hPp : Prime P := (Ideal.prime_iff_isPrime hP0).mpr hP
  obtain ⟨j, hj, u, hu⟩ := (dvd_prime_pow hPp m).mp hdvd
  have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
  refine ⟨j, hj, ?_⟩
  rw [← hu, hu1, Ideal.mul_top]

/-- Standalone counting lemma for a split prime `(p) = P₁ * P₂` (opaque `P₁, P₂` avoids `whnf` blowup). -/
lemma idealNormCount_split_prime_pow {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {P₁ P₂ : Ideal (𝓞 K)}
    (hP₁norm : Ideal.absNorm P₁ = p) (hP₂norm : Ideal.absNorm P₂ = p)
    (hP₁prime : P₁.IsPrime) (hP₂prime : P₂.IsPrime)
    (hcop_P : IsCoprime P₁ P₂) (hP₁P₂_eq : P₁ * P₂ = Ideal.span {(p : 𝓞 K)}) (k : ℕ) :
    idealNormCount K (p ^ k) = k + 1 := by
  have hP₁0 : P₁ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hP₁norm; exact hp.ne_zero hP₁norm.symm
  have hP₂0 : P₂ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hP₂norm; exact hp.ne_zero hP₂norm.symm
  have hsup_P : P₁ ⊔ P₂ = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop_P
  have hsup_pow : ∀ {A B : Ideal (𝓞 K)}, A ⊔ B = ⊤ → ∀ m : ℕ, A ^ m ⊔ B = ⊤ := by
    intro A B hAB m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      apply top_unique
      calc (⊤ : Ideal (𝓞 K)) = (A ^ m ⊔ B) * (A ⊔ B) := by rw [ih, hAB, Ideal.mul_top]
        _ = A ^ m * A ⊔ B * A ⊔ (A ^ m * B ⊔ B * B) := by rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
        _ ≤ A ^ m * A ⊔ B := sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right))
            (sup_le (Ideal.mul_le_right.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  have hsup_pow_pow : ∀ a c : ℕ, P₁ ^ a ⊔ P₂ ^ c = ⊤ := fun a c ↦ by
    have h1 : P₁ ^ a ⊔ P₂ = ⊤ := hsup_pow hsup_P a
    rw [sup_comm] at h1 ⊢
    exact hsup_pow h1 c
  have hcop_pow : (P₁ ^ k) ⊔ (P₂ ^ k) = ⊤ := hsup_pow_pow k k
  let toI : Fin (k + 1) → {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} := fun j ↦
    ⟨P₁ ^ (j : ℕ) * P₂ ^ (k - (j : ℕ)), by
      rw [map_mul, map_pow, map_pow, hP₁norm, hP₂norm, ← pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ j.2)]⟩
  have htoI_bij : Function.Bijective toI := by
    constructor
    · intro j₁ j₂ heq
      have hI : P₁ ^ (j₁ : ℕ) * P₂ ^ (k - (j₁ : ℕ)) = P₁ ^ (j₂ : ℕ) * P₂ ^ (k - (j₂ : ℕ)) :=
        congrArg Subtype.val heq
      have hsup_eq : ∀ a ≤ k, (P₁ ^ a * P₂ ^ (k - a)) ⊔ P₁ ^ k = P₁ ^ a := by
        intro a ha
        have hP₁le : P₁ ^ k ≤ P₁ ^ a := Ideal.pow_le_pow_right ha
        have hcop2 : P₂ ^ (k - a) ⊔ P₁ ^ k = ⊤ := by rw [sup_comm]; exact hsup_pow_pow k (k - a)
        apply le_antisymm (sup_le Ideal.mul_le_left hP₁le)
        calc P₁ ^ a = P₁ ^ a * ⊤ := (Ideal.mul_top _).symm
          _ = P₁ ^ a * (P₂ ^ (k - a) ⊔ P₁ ^ k) := by rw [hcop2]
          _ = P₁ ^ a * P₂ ^ (k - a) ⊔ P₁ ^ a * P₁ ^ k := Ideal.mul_sup _ _ _
          _ ≤ P₁ ^ a * P₂ ^ (k - a) ⊔ P₁ ^ k := sup_le_sup_left Ideal.mul_le_right _
      have h1 : P₁ ^ (j₁ : ℕ) = P₁ ^ (j₂ : ℕ) := by
        rw [← hsup_eq j₁ (Nat.le_of_lt_succ j₁.2), hI, hsup_eq j₂ (Nat.le_of_lt_succ j₂.2)]
      have hnorm_eq : p ^ (j₁ : ℕ) = p ^ (j₂ : ℕ) := by
        have := congrArg Ideal.absNorm h1
        simpa [map_pow, hP₁norm] using this
      exact Fin.ext (Nat.pow_right_injective hp.two_le hnorm_eq)
    · rintro ⟨I, hI⟩
      have hle_pk : P₁ ^ k * P₂ ^ k ≤ I := by
        rw [← mul_pow, hP₁P₂_eq, Ideal.span_singleton_pow, ← Nat.cast_pow, ← hI]
        exact Ideal.span_singleton_absNorm_le I
      have hI_split : (I ⊔ P₁ ^ k) * (I ⊔ P₂ ^ k) = I := by
        have h1 : I * P₁ ^ k ≤ (I ⊔ P₁ ^ k) * (I ⊔ P₂ ^ k) := by
          calc I * P₁ ^ k ≤ (I ⊔ P₂ ^ k) * (I ⊔ P₁ ^ k) := Ideal.mul_mono le_sup_left le_sup_right
            _ = (I ⊔ P₁ ^ k) * (I ⊔ P₂ ^ k) := mul_comm _ _
        have h2 : I * P₂ ^ k ≤ (I ⊔ P₁ ^ k) * (I ⊔ P₂ ^ k) :=
          Ideal.mul_mono le_sup_left le_sup_right
        apply le_antisymm
        · rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
          exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) (sup_le Ideal.mul_le_left hle_pk)
        · calc I = I * ⊤ := (Ideal.mul_top I).symm
            _ = I * (P₁ ^ k ⊔ P₂ ^ k) := by rw [hcop_pow]
            _ = I * P₁ ^ k ⊔ I * P₂ ^ k := Ideal.mul_sup _ _ _
            _ ≤ (I ⊔ P₁ ^ k) * (I ⊔ P₂ ^ k) := sup_le h1 h2
      obtain ⟨a, ha, hIa⟩ := ideal_eq_pow_of_dvd_prime_pow hP₁prime hP₁0 (Ideal.dvd_iff_le.mpr le_sup_right)
      obtain ⟨c, hc, hIc⟩ := ideal_eq_pow_of_dvd_prime_pow hP₂prime hP₂0 (Ideal.dvd_iff_le.mpr le_sup_right)
      have hI_eq : I = P₁ ^ a * P₂ ^ c := by rw [← hI_split, hIa, hIc]
      have hab : a + c = k := by
        have := congrArg Ideal.absNorm hI_eq
        rw [hI, map_mul, map_pow, map_pow, hP₁norm, hP₂norm, ← pow_add] at this
        exact (Nat.pow_right_injective hp.two_le this).symm
      refine ⟨⟨a, Nat.lt_succ_of_le ha⟩, Subtype.ext ?_⟩
      dsimp only [toI]
      rw [hI_eq, show k - a = c by omega]
  dsimp only [idealNormCount]
  rw [← Nat.card_congr (Equiv.ofBijective toI htoI_bij), Nat.card_fin]

/-- Prime-power counting of integral ideals for all three splitting cases (`inert`, `ramified`, `split`). -/
theorem idealNormCount_prime_pow (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2)
    {ω : 𝓞 K} {t n : ℤ} (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = ω) (hωsq : ω ^ 2 = (t : 𝓞 K) * ω - (n : 𝓞 K))
    (hdiscr : NumberField.discr K = t ^ 2 - 4 * n)
    {χ : DirichletCharacter ℂ (NumberField.discr K).natAbs}
    (hχ_odd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → χ p = (legendreSym p (NumberField.discr K) : ℂ))
    (hχ_two : χ (2 : ℕ) = if 2 ∣ NumberField.discr K then 0 else if NumberField.discr K % 8 = 1 then 1 else -1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (idealNormCount K (p ^ k) : ℂ) = ∑ j ∈ Finset.range (k + 1), (χ p) ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by rw [RingOfIntegers.rank, hdeg]
  have hp_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_natCast, hrank]
  have hp_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hp_norm; exact (pow_ne_zero 2 hp.ne_zero) hp_norm.symm
  have hsplit_cases :
      (χ p = -1 ∧ ∀ r : ZMod p, r ^ 2 - (t : ZMod p) * r + (n : ZMod p) ≠ 0) ∨
      (χ p = 0 ∧ ∃ r : ℤ, ((r ^ 2 - t * r + n : ℤ) : ZMod p) = 0 ∧
        ((2 * r - t : ℤ) : ZMod p) = 0) ∨
      (χ p = 1 ∧ ∃ r₁ r₂ : ℤ, ((r₁ ^ 2 - t * r₁ + n : ℤ) : ZMod p) = 0 ∧
        ((r₂ ^ 2 - t * r₂ + n : ℤ) : ZMod p) = 0 ∧
        ((r₁ + r₂ - t : ℤ) : ZMod p) = 0 ∧ ((r₁ * r₂ - n : ℤ) : ZMod p) = 0 ∧
        ((r₁ - r₂ : ℤ) : ZMod p) ≠ 0) := by
    by_cases hp2 : p = 2
    · subst hp2
      by_cases h2d : 2 ∣ NumberField.discr K
      · right; left
        have hval : χ (2 : ℕ) = 0 := by rw [hχ_two]; simp [h2d]
        have h2t : 2 ∣ t := by
          obtain ⟨q, hq⟩ := h2d
          have h2tsq : 2 ∣ t ^ 2 := ⟨q + 2 * n, by linarith⟩
          exact Int.prime_two.dvd_of_dvd_pow h2tsq
        have ht2 : (t : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).mpr h2t
        refine ⟨hval, n, ?_, ?_⟩
        · push_cast; rw [ht2]
          exact zmod2_ramified (n : ZMod 2)
        · push_cast; rw [ht2]
          have h2z : (2 : ZMod 2) = 0 := rfl
          rw [h2z, zero_mul, sub_zero]
      · have ht_odd : t % 2 = 1 := by
          by_contra hne
          have h2t : 2 ∣ t := Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨q, rfl⟩ := h2t
          exact h2d ⟨2 * q ^ 2 - 2 * n, by rw [hdiscr]; ring⟩
        have htZ : (t : ZMod 2) = 1 := by
          have : (t - 1) % 2 = 0 := by omega
          have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (t - 1) 2).mpr (Int.dvd_of_emod_eq_zero this)
          push_cast at h1; exact sub_eq_zero.mp h1
        have ht_sq : t ^ 2 % 8 = 1 := by
          have hmod8 : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
          rcases hmod8 with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> decide
        by_cases hd8 : NumberField.discr K % 8 = 1
        · right; right
          have hval : χ (2 : ℕ) = 1 := by rw [hχ_two]; simp [h2d, hd8]
          have hn_even : (n : ZMod 2) = 0 := by
            have h2n : 2 ∣ n := by
              have : (t ^ 2 - 4 * n) % 8 = 1 := by rwa [← hdiscr]
              have : (4 * n) % 8 = 0 := by omega
              omega
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr h2n
          refine ⟨hval, 0, 1, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [htZ, hn_even]
        · left
          have hval : χ (2 : ℕ) = -1 := by rw [hχ_two]; simp [h2d, hd8]
          have hn_odd : (n : ZMod 2) = 1 := by
            have hnd : ¬ (2 ∣ n) := by
              rintro ⟨q, rfl⟩
              apply hd8
              rw [hdiscr]
              omega
            have : (n - 1) % 2 = 0 := by omega
            have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 1) 2).mpr (Int.dvd_of_emod_eq_zero this)
            push_cast at h1; exact sub_eq_zero.mp h1
          refine ⟨hval, fun r ↦ ?_⟩
          rw [htZ, hn_odd]
          exact zmod2_inert r
    · rw [hχ_odd p hp2]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have hd_Z : ((NumberField.discr K : ℤ) : ZMod p) = (t : ZMod p) ^ 2 - 4 * (n : ZMod p) := by
        rw [hdiscr]; push_cast; ring
      by_cases hd0 : ((NumberField.discr K : ℤ) : ZMod p) = 0
      · right; left
        have hleg0 : legendreSym p (NumberField.discr K) = 0 :=
          (legendreSym.eq_zero_iff p _).mpr hd0
        let z : ZMod p := (t : ZMod p) * (2 : ZMod p)⁻¹
        refine ⟨by simp [hleg0], (z.val : ℤ), ?_, ?_⟩
        · push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [z]
          field_simp [h2ne]
          linear_combination hd_Z - hd0
        · push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [z]
          field_simp [h2ne]; ring
      · rcases legendreSym.eq_one_or_neg_one p hd0 with h1 | hm1
        · right; right
          obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p hd0).mp h1
          have hs_sq : s ^ 2 = (t : ZMod p) ^ 2 - 4 * (n : ZMod p) := by
            rw [← hd_Z, sq]; exact hs.symm
          have hs_ne : s ≠ 0 := by
            rintro rfl; rw [zero_pow two_ne_zero] at hs_sq; exact hd0 (hd_Z.trans hs_sq.symm)
          let z₁ : ZMod p := ((t : ZMod p) + s) * (2 : ZMod p)⁻¹
          let z₂ : ZMod p := ((t : ZMod p) - s) * (2 : ZMod p)⁻¹
          refine ⟨by simp [h1], (z₁.val : ℤ), (z₂.val : ℤ), ?_, ?_, ?_, ?_, ?_⟩
          · push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [z₁]
            field_simp [h2ne]; linear_combination hs_sq
          · push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [z₂]
            field_simp [h2ne]; linear_combination hs_sq
          · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [z₁, z₂]
            field_simp [h2ne]; ring
          · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [z₁, z₂]
            field_simp [h2ne]; linear_combination -hs_sq
          · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [z₁, z₂]
            have : ((t : ZMod p) + s) * (2 : ZMod p)⁻¹ - ((t : ZMod p) - s) * (2 : ZMod p)⁻¹ = s := by
              field_simp [h2ne]; ring
            rw [this]; exact hs_ne
        · left
          have hnsq : ¬ IsSquare ((NumberField.discr K : ℤ) : ZMod p) :=
            (legendreSym.eq_neg_one_iff p).mp hm1
          refine ⟨by simp [hm1], fun r hr ↦ hnsq ⟨2 * r - (t : ZMod p), ?_⟩⟩
          rw [hd_Z]
          linear_combination -4 * hr
  rcases hsplit_cases with ⟨hχ_val, hno⟩ | ⟨hχ_val, r, hroot, h2r⟩ |
      ⟨hχ_val, r₁, r₂, hr₁, hr₂, hsum, hprod, hdiff⟩
  · -- Case 1: INERT
    rw [hχ_val]
    have hP_prime : (Ideal.span {(p : 𝓞 K)}).IsPrime := span_prime_of_no_root b hb0 hb1 hωsq hno
    have hcard : idealNormCount K (p ^ k) = if Even k then 1 else 0 := by
      dsimp only [idealNormCount]
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte]
        obtain ⟨m, rfl⟩ := hk
        have hPm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ^ m) = p ^ (m + m) := by
          rw [map_pow, hp_norm, ← pow_mul, two_mul]
        have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ (m + m)} :=
          { default := ⟨Ideal.span {(p : 𝓞 K)} ^ m, hPm⟩
            uniq := fun ⟨I, hI⟩ ↦ by
              apply Subtype.ext
              have hdvd : I ∣ Ideal.span {(p : 𝓞 K)} ^ (m + m) := by
                rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, ← Nat.cast_pow, ← hI]
                exact Ideal.span_singleton_absNorm_le I
              obtain ⟨j, _, rfl⟩ := ideal_eq_pow_of_dvd_prime_pow hP_prime hp_ne_bot hdvd
              rw [map_pow, hp_norm, ← pow_mul] at hI
              have hj : 2 * j = m + m := Nat.pow_right_injective hp.two_le hI
              have hjm : j = m := by omega
              dsimp only
              rw [hjm] }
        exact Nat.card_unique
      · simp only [hk, ↓reduceIte]
        have hemp : IsEmpty {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} := ⟨fun ⟨I, hI⟩ ↦ by
          have hdvd : I ∣ Ideal.span {(p : 𝓞 K)} ^ k := by
            rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, ← Nat.cast_pow, ← hI]
            exact Ideal.span_singleton_absNorm_le I
          obtain ⟨j, _, rfl⟩ := ideal_eq_pow_of_dvd_prime_pow hP_prime hp_ne_bot hdvd
          rw [map_pow, hp_norm, ← pow_mul] at hI
          have hj : 2 * j = k := Nat.pow_right_injective hp.two_le hI
          exact hk ⟨j, by omega⟩⟩
        exact Nat.card_eq_zero.mpr (Or.inl hemp)
    rw [hcard]
    have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ j)) = if Even m then 1 else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hm : Even m
        · have hodd : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
          simp only [hm, hodd, ↓reduceIte]
          rw [pow_succ, hm.neg_one_pow]; ring
        · have hev : Even (m + 1) := by rwa [Nat.even_add_one]
          have hodd : Odd m := Nat.not_even_iff_odd.mp hm
          simp only [hm, hev, ↓reduceIte]
          rw [pow_succ, hodd.neg_one_pow]; ring
    rw [hgeom k]
    split_ifs <;> simp
  · -- Case 2: RAMIFIED
    rw [hχ_val]
    set P : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), ω - (r : 𝓞 K)} with hP_def
    obtain ⟨hPnorm, hPprime⟩ := absNorm_prime_ideal_of_root b hb0 hb1 hωsq hroot
    rw [← hP_def] at hPnorm hPprime
    have hP0 : P ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hPnorm; exact hp.ne_zero hPnorm.symm
    have hP2_le : P ^ 2 ≤ Ideal.span {(p : 𝓞 K)} := by
      rw [sq, hP_def, Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, c, hc, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · obtain ⟨q₁, hq₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 - t * r + n) p).mp hroot
        obtain ⟨q₂, hq₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * r - t) p).mp h2r
        have heq : (ω - (r : 𝓞 K)) * (ω - (r : 𝓞 K)) =
            (p : 𝓞 K) * (-(q₂ : 𝓞 K) * (ω - (r : 𝓞 K)) - (q₁ : 𝓞 K)) := by
          have h1 : (r : 𝓞 K) ^ 2 - (t : 𝓞 K) * (r : 𝓞 K) + (n : 𝓞 K) = (p : 𝓞 K) * (q₁ : 𝓞 K) := by
            have := congrArg (Int.cast : ℤ → 𝓞 K) hq₁; push_cast at this; exact this
          have h2 : 2 * (r : 𝓞 K) - (t : 𝓞 K) = (p : 𝓞 K) * (q₂ : 𝓞 K) := by
            have := congrArg (Int.cast : ℤ → 𝓞 K) hq₂; push_cast at this; exact this
          have hsq : ω * ω = (t : 𝓞 K) * ω - (n : 𝓞 K) := by rw [← sq, hωsq]
          linear_combination hsq - h1 - (ω - (r : 𝓞 K)) * h2
        dsimp only
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hP2_eq : P ^ 2 = Ideal.span {(p : 𝓞 K)} :=
      eq_of_le_of_absNorm_eq hP2_le (by rw [map_pow, hPnorm, hp_norm])
        (by rw [hp_norm]; exact pow_ne_zero 2 hp.ne_zero)
    have hcard : idealNormCount K (p ^ k) = 1 := by
      dsimp only [idealNormCount]
      have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
        { default := ⟨P ^ k, by rw [map_pow, hPnorm]⟩
          uniq := fun ⟨I, hI⟩ ↦ by
            apply Subtype.ext
            have hdvd : I ∣ P ^ (2 * k) := by
              rw [pow_mul, hP2_eq, Ideal.dvd_iff_le, Ideal.span_singleton_pow, ← Nat.cast_pow, ← hI]
              exact Ideal.span_singleton_absNorm_le I
            obtain ⟨j, _, rfl⟩ := ideal_eq_pow_of_dvd_prime_pow hPprime hP0 hdvd
            rw [map_pow, hPnorm] at hI
            have hjk : j = k := Nat.pow_right_injective hp.two_le hI
            dsimp only
            rw [hjk] }
      exact Nat.card_unique
    rw [hcard, Finset.sum_range_succ']
    simp
  · -- Case 3: SPLIT
    rw [hχ_val]
    set P₁ : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), ω - (r₁ : 𝓞 K)} with hP₁_def
    set P₂ : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), ω - (r₂ : 𝓞 K)} with hP₂_def
    obtain ⟨hP₁norm, hP₁prime⟩ := absNorm_prime_ideal_of_root b hb0 hb1 hωsq hr₁
    obtain ⟨hP₂norm, hP₂prime⟩ := absNorm_prime_ideal_of_root b hb0 hb1 hωsq hr₂
    rw [← hP₁_def] at hP₁norm hP₁prime
    rw [← hP₂_def] at hP₂norm hP₂prime
    have hcop_P : IsCoprime P₁ P₂ := by
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
      have hdiff_mem : ((r₂ - r₁ : ℤ) : 𝓞 K) ∈ P₁ ⊔ P₂ := by
        have heq : ((r₂ - r₁ : ℤ) : 𝓞 K) = (ω - (r₁ : 𝓞 K)) - (ω - (r₂ : 𝓞 K)) := by push_cast; ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
          (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
      have hp_mem : (p : 𝓞 K) ∈ P₁ ⊔ P₂ :=
        Ideal.mem_sup_left (Ideal.subset_span (by simp))
      have hndvd : ¬ ((p : ℤ) ∣ (r₂ - r₁)) := by
        intro hdvd
        have h0 : ((r₂ - r₁ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
        have : ((r₁ - r₂ : ℤ) : ZMod p) = 0 := by push_cast at h0 ⊢; linear_combination -h0
        exact hdiff this
      have hgcd1 : Int.gcd (p : ℤ) (r₂ - r₁) = 1 :=
        hp.coprime_iff_not_dvd.mpr (fun hd ↦ hndvd (Int.ofNat_dvd_left.mpr hd))
      have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) (r₂ - r₁) +
          (r₂ - r₁) * Int.gcdB (p : ℤ) (r₂ - r₁) := by
        have := Int.gcd_eq_gcd_ab (p : ℤ) (r₂ - r₁)
        rw [hgcd1] at this; norm_cast at this
      have h1 : (1 : 𝓞 K) = (Int.gcdA (p : ℤ) (r₂ - r₁) : 𝓞 K) * (p : 𝓞 K) +
          (Int.gcdB (p : ℤ) (r₂ - r₁) : 𝓞 K) * ((r₂ - r₁ : ℤ) : 𝓞 K) := by
        have := congrArg (Int.cast : ℤ → 𝓞 K) hbez
        push_cast at this ⊢
        linear_combination this
      rw [h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp_mem) (Ideal.mul_mem_left _ _ hdiff_mem)
    have hP₁P₂_le : P₁ * P₂ ≤ Ideal.span {(p : 𝓞 K)} := by
      rw [hP₁_def, hP₂_def, Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, c, hc, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · obtain ⟨q₁, hq₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r₁ + r₂ - t) p).mp hsum
        obtain ⟨q₂, hq₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r₁ * r₂ - n) p).mp hprod
        have heq : (ω - (r₁ : 𝓞 K)) * (ω - (r₂ : 𝓞 K)) =
            (p : 𝓞 K) * ((q₂ : 𝓞 K) - (q₁ : 𝓞 K) * ω) := by
          have h1 : (r₁ : 𝓞 K) + (r₂ : 𝓞 K) - (t : 𝓞 K) = (p : 𝓞 K) * (q₁ : 𝓞 K) := by
            have := congrArg (Int.cast : ℤ → 𝓞 K) hq₁; push_cast at this; exact this
          have h2 : (r₁ : 𝓞 K) * (r₂ : 𝓞 K) - (n : 𝓞 K) = (p : 𝓞 K) * (q₂ : 𝓞 K) := by
            have := congrArg (Int.cast : ℤ → 𝓞 K) hq₂; push_cast at this; exact this
          have hsq : ω * ω = (t : 𝓞 K) * ω - (n : 𝓞 K) := by rw [← sq, hωsq]
          linear_combination hsq - ω * h1 + h2
        dsimp only
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hP₁P₂_eq : P₁ * P₂ = Ideal.span {(p : 𝓞 K)} :=
      eq_of_le_of_absNorm_eq hP₁P₂_le (by rw [map_mul, hP₁norm, hP₂norm, hp_norm, sq])
        (by rw [hp_norm]; exact pow_ne_zero 2 hp.ne_zero)
    rw [idealNormCount_split_prime_pow hp hP₁norm hP₂norm hP₁prime hP₂prime hcop_P hP₁P₂_eq k]
    simp

/-- Global coefficient identity: for EVERY imaginary quadratic field `K` and EVERY `m ≥ 1`,
`(idealNormCount K m : ℂ) = ∑ d ∈ m.divisors, χ d`. -/
theorem idealNormCount_eq_sum_divisors (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2)
    {χ : DirichletCharacter ℂ (NumberField.discr K).natAbs}
    (hχ_odd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → χ p = (legendreSym p (NumberField.discr K) : ℂ))
    (hχ_two : χ (2 : ℕ) = if 2 ∣ NumberField.discr K then 0 else if NumberField.discr K % 8 = 1 then 1 else -1)
    {m : ℕ} (hm : m ≠ 0) :
    (idealNormCount K m : ℂ) = ∑ d ∈ m.divisors, χ d := by
  obtain ⟨ω, t, n, b, hb0, hb1, hωsq, hdiscr⟩ := exists_integral_basis_one_omega K hdeg
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [idealNormCount_one]
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      let k := m.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hm hpdvd
      let r := m / p ^ k
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
      have hr0 : r ≠ 0 := fun h ↦ hm (by rw [hm_eq, h, mul_zero])
      have hcop : (p ^ k).Coprime r := by
        have hnp : ¬ p ∣ r := by
          intro hpr
          have h1 : p ^ (k + 1) ∣ m := by
            rw [hm_eq, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpr
          have h2 : k + 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnp).pow_left k
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hr_lt : r < m := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr0) hpk_gt1
      have hlhs : (idealNormCount K m : ℂ) = (idealNormCount K (p ^ k) : ℂ) * (idealNormCount K r : ℂ) := by
        rw [hm_eq, idealNormCount_mul_of_coprime K hcop, Nat.cast_mul]
      have hrhs : ∑ d ∈ m.divisors, χ d =
          (∑ a ∈ (p ^ k).divisors, χ a) * (∑ b ∈ r.divisors, χ b) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_nbij (fun x : ℕ × ℕ ↦ x.1 * x.2) ?_ ?_ ?_
          (fun x _ ↦ by rw [Nat.cast_mul, map_mul])
        · intro x hx
          rw [Nat.mem_divisors]
          refine ⟨hm_eq ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).2), hm⟩
        · intro x hx y hy hxy
          dsimp only at hxy
          have hx1 := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1
          have hx2 := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).2
          have hy1 := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hy).1
          have hy2 := Nat.dvd_of_mem_divisors (Finset.mem_product.mp hy).2
          have hc_x1_y2 : x.1.Coprime y.2 := (hcop.coprime_dvd_left hx1).coprime_dvd_right hy2
          have hc_y1_x2 : y.1.Coprime x.2 := (hcop.coprime_dvd_left hy1).coprime_dvd_right hx2
          have h1 : x.1 = y.1 := Nat.dvd_antisymm
            (hc_x1_y2.dvd_of_dvd_mul_right (hxy ▸ dvd_mul_right x.1 x.2))
            (hc_y1_x2.dvd_of_dvd_mul_right (hxy.symm ▸ dvd_mul_right y.1 y.2))
          have h2 : x.2 = y.2 := Nat.mul_left_cancel
            (Nat.pos_of_mem_divisors (Finset.mem_product.mp hx).1) (h1 ▸ hxy)
          exact Prod.ext h1 h2
        · intro z hz
          have hzm : z ∣ p ^ k * r := hm_eq ▸ Nat.dvd_of_mem_divisors hz
          refine ⟨(z.gcd (p ^ k), z.gcd r), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right z (p ^ k), pow_ne_zero k hp.ne_zero⟩
          · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right z r, hr0⟩
          · dsimp only; rw [← Nat.Coprime.gcd_mul _ hcop, Nat.gcd_eq_left hzm]
      have hpk_div : ∑ a ∈ (p ^ k).divisors, χ a = ∑ j ∈ Finset.range (k + 1), (χ p) ^ j := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Nat.cast_pow, map_pow]
      rw [hlhs, hrhs, hpk_div,
        idealNormCount_prime_pow K hdeg b hb0 hb1 hωsq hdiscr hχ_odd hχ_two hp k,
        ih r hr_lt hr0]

open scoped LSeries.notation in
/-- **Dedekind zeta factorization for all imaginary quadratic fields**:
for every imaginary quadratic field `K`, there exists a non-principal Dirichlet character
`χ : DirichletCharacter ℂ (NumberField.discr K).natAbs` such that for all real `s > 1`,
`NumberField.dedekindZeta K s = riemannZeta s * χ.LFunction s`. -/
theorem exists_dedekindZeta_eq_riemannZeta_mul_LFunction (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    ∃ (χ : DirichletCharacter ℂ (NumberField.discr K).natAbs), χ ≠ 1 ∧
      ∀ s : ℝ, 1 < s →
        NumberField.dedekindZeta K (s : ℂ) = riemannZeta (s : ℂ) * χ.LFunction (s : ℂ) := by
  obtain ⟨χ, hχ_ne1, hχ_odd, hχ_two⟩ := exists_kroneckerChar K hdeg
  refine ⟨χ, hχ_ne1, fun s hs ↦ ?_⟩
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [← LSeries_one_eq_riemannZeta hsC, DirichletCharacter.LFunction_eq_LSeries χ hsC]
  have hsum1 : LSeriesSummable (1 : ℕ → ℂ) (s : ℂ) := LSeriesSummable_one_iff.mpr hsC
  have hsumχ : LSeriesSummable (fun n ↦ χ n) (s : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ χ.norm_le_one _) hsC
  rw [← LSeries_convolution' hsum1 hsumχ]
  dsimp only [NumberField.dedekindZeta]
  refine LSeries_congr (fun {m} hm ↦ ?_) (s : ℂ)
  have hconv : ((1 : ℕ → ℂ) ⍟ (fun n ↦ χ n)) m = ∑ d ∈ m.divisors, χ d := by
    rw [LSeries.convolution_def]; dsimp only; rw [Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ (1 : ℕ → ℂ) a * χ b)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp
  change (idealNormCount K m : ℂ) = ((1 : ℕ → ℂ) ⍟ (fun n ↦ χ n)) m
  rw [hconv]
  exact idealNormCount_eq_sum_divisors K hdeg hχ_odd hχ_two hm

end GRHDownstream
