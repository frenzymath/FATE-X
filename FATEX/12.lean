import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Int.Cast.Field
import Mathlib.Algebra.CharP.Two

noncomputable section

open Polynomial IntermediateField NumberField InfinitePlace Ideal Nat Real Module
open scoped Real nonZeroDivisors IntermediateField

namespace Problem12

/-- The explicit generator `(1 + √19 i) / 2` inside `ℂ`. -/
def α : ℂ := (1 + (Real.sqrt 19) * Complex.I) / 2

lemma sqrt_I_sq : ((Real.sqrt 19 : ℂ) * Complex.I) ^ 2 = -19 := by
  rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_cast

lemma α_relation : α ^ 2 - α + 5 = 0 := by
  set s : ℂ := (Real.sqrt 19) * Complex.I
  have hs : s ^ 2 = -19 := by simpa [s] using sqrt_I_sq
  change ((1 + s) / 2) ^ 2 - (1 + s) / 2 + 5 = 0
  have h4 : (4 : ℂ) * (((1 + s) / 2) ^ 2 - (1 + s) / 2 + 5) =
      (1 + s) ^ 2 - 2 * (1 + s) + 20 := by
    field_simp
    ring
  have hnum : (1 + s) ^ 2 - 2 * (1 + s) + 20 = 0 := by
    rw [show (1 + s) ^ 2 - 2 * (1 + s) + 20 = s ^ 2 + 19 by ring, hs]
    ring
  rw [← h4] at hnum
  exact (mul_eq_zero.mp hnum).resolve_left (by norm_num)

lemma degree_rat_tail : degree (C (5 : ℚ) - X) < degree (X ^ 2 : ℚ[X]) := by
  rw [degree_X_pow, ← degree_neg, neg_sub, degree_X_sub_C]
  exact WithBot.coe_lt_coe.mpr (by decide)

lemma monic_int_poly : (X ^ 2 - X + C (5 : ℤ)).Monic := by
  have hdeg : degree (C (5 : ℤ) - X) < (2 : ℕ) := by
    rw [← degree_neg, neg_sub, degree_X_sub_C]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have heq : X ^ 2 + (C (5 : ℤ) - X) = X ^ 2 - X + C 5 := by ring
  rw [← heq]
  exact monic_X_pow_add hdeg

lemma monic_rat_poly : (X ^ 2 - X + C (5 : ℚ)).Monic := by
  have heq : (X ^ 2 - X + C (5 : ℤ)).map (algebraMap ℤ ℚ) = X ^ 2 - X + C (5 : ℚ) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [eq_intCast (algebraMap ℤ ℚ)]
    norm_cast
  rw [← heq]
  exact monic_int_poly.map _

lemma natDegree_rat_poly : (X ^ 2 - X + C (5 : ℚ)).natDegree = 2 := by
  have heq : X ^ 2 + (C (5 : ℚ) - X) = X ^ 2 - X + C 5 := by ring
  rw [← heq]
  apply natDegree_eq_of_degree_eq_some
  rw [degree_add_eq_left_of_degree_lt degree_rat_tail, degree_X_pow]

lemma irreducible_rat_poly : Irreducible (X ^ 2 - X + C (5 : ℚ)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_rat_poly]; decide
  · intro r hr
    have hr' : r ^ 2 - r + 5 = 0 := by
      simpa [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C] using hr
    have hrR : (r : ℝ) ^ 2 - r + 5 = 0 := by exact_mod_cast hr'
    have : (2 * (r : ℝ) - 1) ^ 2 = -19 := by linear_combination 4 * hrR
    nlinarith [sq_nonneg (2 * (r : ℝ) - 1)]

lemma minpoly_α : minpoly ℚ α = X ^ 2 - X + C 5 :=
  (minpoly.eq_of_irreducible_of_monic irreducible_rat_poly
    (by simpa [aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C] using α_relation)
    monic_rat_poly).symm

lemma isIntegral_ℚ_α : IsIntegral ℚ α :=
  ⟨X ^ 2 - X + C 5, monic_rat_poly,
    by simpa [aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C] using α_relation⟩

abbrev K : Type := ℚ⟮α⟯

abbrev gen : K := AdjoinSimple.gen ℚ α

lemma minpoly_gen : minpoly ℚ gen = X ^ 2 - X + C 5 := by
  rw [show gen = AdjoinSimple.gen ℚ α from rfl, IntermediateField.minpoly_gen, minpoly_α]

lemma isIntegral_ℤ_gen : IsIntegral ℤ gen := by
  refine ⟨X ^ 2 - X + C 5, monic_int_poly, ?_⟩
  have h : aeval gen (X ^ 2 - X + C (5 : ℚ)) = 0 := by
    simpa [minpoly_gen] using minpoly.aeval ℚ gen
  have heq : (X ^ 2 - X + C (5 : ℤ)).map (algebraMap ℤ ℚ) = X ^ 2 - X + C (5 : ℚ) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [eq_intCast (algebraMap ℤ ℚ)]
    norm_cast
  rw [← heq, aeval_map_algebraMap] at h
  exact h

lemma gen_sq : gen ^ 2 - gen + 5 = 0 := by
  simpa [minpoly_gen, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C] using minpoly.aeval ℚ gen

lemma w_sq (w : K) (hw : w = 2 * gen - 1) : w ^ 2 = -19 := by
  have h0 := gen_sq
  rw [hw]
  linear_combination 4 * h0

def pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis isIntegral_ℚ_α

lemma pb_gen : pb.gen = gen := by
  simp [pb, IntermediateField.adjoin.powerBasis_gen]

lemma finrank_K : finrank ℚ K = 2 := by
  rw [IntermediateField.adjoin.finrank isIntegral_ℚ_α, minpoly_α, natDegree_rat_poly]

instance : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional isIntegral_ℚ_α

instance : Module.Free ℚ K := Module.Free.of_basis pb.basis

instance : CharZero K :=
  charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ K)

instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

instance : Algebra.IsQuadraticExtension ℚ K where
  finrank_eq_two' := finrank_K

lemma sq_mod_four_even {n : ℤ} (h : Even n) : n ^ 2 % 4 = 0 := by
  rcases h with ⟨n, rfl⟩
  rw [show (n + n : ℤ) ^ 2 = 4 * n ^ 2 by ring]
  exact (Int.dvd_iff_emod_eq_zero).mp (dvd_mul_right 4 (n ^ 2))

lemma sq_mod_four_odd {n : ℤ} (h : Odd n) : n ^ 2 % 4 = 1 := by
  rcases h with ⟨n, rfl⟩
  rw [show (2 * n + 1 : ℤ) ^ 2 = 4 * (n * (n + 1)) + 1 by ring, Int.add_emod,
    (Int.dvd_iff_emod_eq_zero).mp (dvd_mul_right 4 (n * (n + 1)))]
  norm_num

lemma even_add_of_disc_mod (m k : ℤ) (hdiv : 4 ∣ m ^ 2 + 19 * k ^ 2) : Even (m + k) := by
  have hmod : (m ^ 2 + 19 * k ^ 2) % 4 = 0 := (Int.dvd_iff_emod_eq_zero).mp hdiv
  rcases m.even_or_odd with hm | hm <;> rcases k.even_or_odd with hk | hk
  · rcases hm with ⟨m, rfl⟩
    rcases hk with ⟨k, rfl⟩
    exact ⟨m + k, by ring⟩
  · exfalso
    have h3 : (m ^ 2 + 19 * k ^ 2) % 4 = 3 := by
      rw [Int.add_emod, Int.mul_emod, sq_mod_four_even hm, sq_mod_four_odd hk]
      norm_num
    exact absurd (h3.symm.trans hmod) (by decide)
  · exfalso
    have h1 : (m ^ 2 + 19 * k ^ 2) % 4 = 1 := by
      rw [Int.add_emod, Int.mul_emod, sq_mod_four_odd hm, sq_mod_four_even hk]
      norm_num
    exact absurd (h1.symm.trans hmod) (by decide)
  · exact Odd.add_odd hm hk

/-- Every algebraic integer of `ℚ((1+√-19)/2)` is an integer linear combination of `1` and the
generator. This is the equality of the order `ℤ[(1+√-19)/2]` with the full ring of integers. -/
lemma exists_int_coords (z : K) (hz : IsIntegral ℤ z) :
    ∃ s t : ℤ, z = (s : K) + (t : K) * gen := by
  obtain ⟨f, hfdeg, rfl⟩ := pb.exists_eq_aeval z
  have hdim : pb.dim = 2 := by
    unfold pb
    rw [IntermediateField.adjoin.powerBasis_dim, minpoly_α, natDegree_rat_poly]
  have hle : f.natDegree ≤ 1 := by omega
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hle
  have hzab : aeval pb.gen (C a * X + C b) = (a : K) * gen + (b : K) := by
    simp [pb_gen, aeval_add, aeval_mul, aeval_C, aeval_X]
  let w : K := 2 * gen - 1
  have hw : w ^ 2 = -19 := w_sq w rfl
  let x : ℚ := b + a / 2
  let y : ℚ := a / 2
  have hxy : aeval pb.gen (C a * X + C b) = (x : K) + (y : K) * w := by
    rw [hzab]
    have hgen : gen = (w + 1) / 2 := by
      simp [w]
    rw [hgen]
    simp only [x, y]
    push_cast
    field_simp
    ring_nf
  by_cases hy : y = 0
  · have hzrat : aeval pb.gen (C a * X + C b) = (x : K) := by simp [hxy, hy]
    have hintx : IsIntegral ℤ x := by
      rw [← isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ K)]
      simpa [hzrat] using hz
    obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hintx
    refine ⟨s, 0, ?_⟩
    have hcoe : ((algebraMap ℤ ℚ) s : K) = (s : K) :=
      (IsScalarTower.algebraMap_apply ℤ ℚ K s).symm
    rw [hzrat, ← hs, hcoe]
    simp
  · let P : ℚ[X] := X ^ 2 - C (2 * x) * X + C (x ^ 2 + 19 * y ^ 2)
    have hPdeg : P.natDegree = 2 := by
      have htail : degree (C (x ^ 2 + 19 * y ^ 2) - C (2 * x) * X) < (2 : ℕ) := by
        rw [← degree_neg, neg_sub]
        have : degree (C (2 * x) * X - C (x ^ 2 + 19 * y ^ 2)) ≤ 1 := by
          refine (degree_sub_le _ _).trans ?_
          exact max_le (degree_C_mul_X_le _)
            ((degree_C_le).trans (WithBot.coe_le_coe.mpr (by decide : (0 : ℕ) ≤ 1)))
        exact this.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
      have heq : X ^ 2 + (C (x ^ 2 + 19 * y ^ 2) - C (2 * x) * X) = P := by
        simp [P]
        ring
      have htail' : degree (C (x ^ 2 + 19 * y ^ 2) - C (2 * x) * X) <
          degree (X ^ 2 : ℚ[X]) := by
        rw [degree_X_pow]; exact htail
      rw [← heq]
      apply natDegree_eq_of_degree_eq_some
      rw [degree_add_eq_left_of_degree_lt htail', degree_X_pow]
    have hPmonic : P.Monic := by
      have htail : degree (C (x ^ 2 + 19 * y ^ 2) - C (2 * x) * X) < (2 : ℕ) := by
        rw [← degree_neg, neg_sub]
        have : degree (C (2 * x) * X - C (x ^ 2 + 19 * y ^ 2)) ≤ 1 := by
          refine (degree_sub_le _ _).trans ?_
          exact max_le (degree_C_mul_X_le _)
            ((degree_C_le).trans (WithBot.coe_le_coe.mpr (by decide : (0 : ℕ) ≤ 1)))
        exact this.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
      have heq : X ^ 2 + (C (x ^ 2 + 19 * y ^ 2) - C (2 * x) * X) = P := by
        simp [P]; ring
      rw [← heq]
      exact monic_X_pow_add htail
    have hPeval : aeval (aeval pb.gen (C a * X + C b)) P = 0 := by
      rw [hxy]
      set z : K := (x : K) + (y : K) * w
      have hz2 : z ^ 2 - (2 * (x : K)) * z + ((x : K) ^ 2 + (19 : K) * (y : K) ^ 2) = 0 := by
        simp only [z]
        ring_nf
        rw [hw]
        ring
      have hPalg : aeval z P =
          z ^ 2 - algebraMap ℚ K (2 * x) * z + algebraMap ℚ K (x ^ 2 + 19 * y ^ 2) := by
        simp only [P, aeval_add, aeval_sub, aeval_mul, aeval_X_pow, aeval_X, aeval_C]
      rw [hPalg]
      have hlin1 : algebraMap ℚ K (2 * x) = 2 * (x : K) := by
        rw [map_mul, map_ofNat]
        rfl
      have hlin0 : algebraMap ℚ K (x ^ 2 + 19 * y ^ 2) =
          (x : K) ^ 2 + (19 : K) * (y : K) ^ 2 := by
        push_cast
        norm_cast
      rw [hlin1, hlin0]
      exact hz2
    have hPirr : Irreducible P := by
      refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
      · simp [hPdeg, Finset.mem_Icc]
      · intro r hr
        have hr' : r ^ 2 - (2 * x) * r + (x ^ 2 + 19 * y ^ 2) = 0 := by
          simpa [P, IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] using hr
        have hsq : (r - x) ^ 2 + 19 * y ^ 2 = 0 := by
          linear_combination hr'
        have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        have hpos : 0 < 19 * y ^ 2 := by positivity
        nlinarith [sq_nonneg (r - x)]
    have hmin : minpoly ℚ (aeval pb.gen (C a * X + C b)) = P :=
      (minpoly.eq_of_irreducible_of_monic hPirr hPeval hPmonic).symm
    have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
    have hPshape : P = (X ^ 2 - C (2 * x) * X) + C (x ^ 2 + 19 * y ^ 2) := rfl
    have hcoeff1 : ((minpoly ℤ (aeval pb.gen (C a * X + C b))).coeff 1 : ℚ) = -(2 * x) := by
      have hPc : P.coeff 1 = -(2 * x) := by
        rw [hPshape, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
        simp only [if_neg (by decide : (1 : ℕ) ≠ 2), if_neg (by decide : (1 : ℕ) ≠ 0), if_true]
        ring
      have hfun := congrArg (fun q : ℚ[X] => q.coeff 1) hfrac
      rw [hmin] at hfun
      have h : P.coeff 1 =
          ((minpoly ℤ (aeval pb.gen (C a * X + C b))).map (algebraMap ℤ ℚ)).coeff 1 := hfun
      rw [coeff_map, hPc] at h
      exact h.symm
    have hcoeff0 : ((minpoly ℤ (aeval pb.gen (C a * X + C b))).coeff 0 : ℚ) =
        x ^ 2 + 19 * y ^ 2 := by
      have hPc : P.coeff 0 = x ^ 2 + 19 * y ^ 2 := by
        rw [hPshape, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
        simp only [if_neg (by decide : (0 : ℕ) ≠ 2), if_neg (by decide : (0 : ℕ) ≠ 1), if_true]
        ring
      have hfun := congrArg (fun q : ℚ[X] => q.coeff 0) hfrac
      rw [hmin] at hfun
      have h : P.coeff 0 =
          ((minpoly ℤ (aeval pb.gen (C a * X + C b))).map (algebraMap ℤ ℚ)).coeff 0 := hfun
      rw [coeff_map, hPc] at h
      exact h.symm
    let m : ℤ := (minpoly ℤ (aeval pb.gen (C a * X + C b))).coeff 1
    let n0 : ℤ := (minpoly ℤ (aeval pb.gen (C a * X + C b))).coeff 0
    have hm : (m : ℚ) = -(2 * x) := hcoeff1
    have hn : (n0 : ℚ) = x ^ 2 + 19 * y ^ 2 := hcoeff0
    have hqint : ∃ k : ℤ, (k : ℚ) = 2 * y := by
      let q : ℚ := 2 * y
      have hN : ∃ N : ℤ, (N : ℚ) = 19 * q ^ 2 := by
        refine ⟨4 * n0 - m ^ 2, ?_⟩
        push_cast
        rw [hn, hm]
        ring
      obtain ⟨N, hN⟩ := hN
      have hmul : (19 : ℤ) * q.num ^ 2 = N * (q.den : ℤ) ^ 2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hN, show (q.num : ℚ) = q * q.den from (Rat.mul_den_eq_num q).symm]
        ring
      have hdivZ : (q.den : ℤ) ^ 2 ∣ 19 * q.num ^ 2 := ⟨N, by rw [hmul]; ring⟩
      have hdivN : q.den ^ 2 ∣ 19 * q.num.natAbs ^ 2 := by
        have hnat := Int.natAbs_dvd_natAbs.mpr hdivZ
        simpa [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_ofNat', Int.ofNat_eq_natCast,
          Int.natAbs_natCast] using hnat
      have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := by
        rw [Nat.coprime_pow_left_iff (by decide), Nat.coprime_pow_right_iff (by decide)]
        exact q.reduced.symm
      have hden19 : q.den ^ 2 ∣ 19 := (hcop.dvd_mul_right).1 hdivN
      have hprime : Nat.Prime 19 := by decide
      rcases (Nat.dvd_prime hprime).mp hden19 with h1 | h19
      · have hden : q.den = 1 := by
          have : q.den * q.den = 1 := by simpa [pow_two] using h1
          exact Nat.eq_one_of_mul_eq_one_right this
        refine ⟨q.num, ?_⟩
        rw [← Rat.mul_den_eq_num q, hden, Nat.cast_one, mul_one]
      · exfalso
        have hle : q.den ≤ 4 := by
          by_contra hgt
          have h5 : 5 ≤ q.den := by omega
          have h25 : 25 ≤ q.den ^ 2 := by
            have := Nat.mul_le_mul h5 h5
            simpa [pow_two] using this
          have : q.den ^ 2 = 19 := h19
          omega
        interval_cases q.den <;> omega
    obtain ⟨k, hk⟩ := hqint
    have hfour : (4 * n0 : ℤ) = m ^ 2 + 19 * k ^ 2 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hn, hm, hk]
      ring
    have hEven : Even (m + k) := even_add_of_disc_mod m k ⟨n0, hfour.symm⟩
    refine ⟨-((m + k) / 2), k, ?_⟩
    rw [hxy]
    have hdiv2 : (2 : ℤ) * ((m + k) / 2) = m + k := Int.two_mul_ediv_two_of_even hEven
    have h2x : (2 : ℚ) * x = -(m : ℚ) := by
      rw [hm, neg_neg]
    have hxm : x = -(m : ℚ) / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm, h2x]
    have hyk : y = (k : ℚ) / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm, hk]
    have hcast : (((m + k) / 2 : ℤ) : ℚ) = (m + k : ℚ) / 2 := by
      rw [Int.cast_div (m := m + k) (n := 2) ⟨(m + k) / 2, hdiv2.symm⟩
        (by decide : ((2 : ℤ) : ℚ) ≠ 0)]
      push_cast
      rfl
    have hs : ((-((m + k) / 2) : ℤ) : ℚ) = x - y := by
      rw [hxm, hyk, Int.cast_neg, hcast]
      field_simp
      ring
    have hwexp : (x : K) + (y : K) * w =
        ((x - y : ℚ) : K) + ((2 * y : ℚ) : K) * gen := by
      simp only [w]
      push_cast
      ring_nf
    rw [hwexp, hs.symm, hk.symm]
    push_cast
    ring_nf

lemma mem_adjoin_int (z : K) (hz : IsIntegral ℤ z) : z ∈ Algebra.adjoin ℤ {gen} := by
  obtain ⟨s, t, hst⟩ := exists_int_coords z hz
  rw [hst]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ s)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) (Algebra.subset_adjoin rfl))

lemma isIntegralClosure_adjoin : IsIntegralClosure (Algebra.adjoin ℤ {gen}) ℤ K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {z} := by
    constructor
    · intro hz
      exact ⟨⟨z, mem_adjoin_int z hz⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact IsIntegral.algebraMap
        ((le_integralClosure_iff_isIntegral.1 (adjoin_le_integralClosure isIntegral_ℤ_gen)).isIntegral _)

lemma pb_dim : pb.dim = 2 := by
  unfold pb
  rw [IntermediateField.adjoin.powerBasis_dim, minpoly_α, natDegree_rat_poly]

lemma basis_zero (e : Fin pb.dim ≃ Fin 2) (he : e = finCongr pb_dim) :
    (pb.basis.reindex e) 0 = 1 := by
  simp only [Basis.reindex_apply, PowerBasis.basis_eq_pow, he]
  have h0 : (finCongr pb_dim).symm 0 = ⟨0, by simp [pb_dim]⟩ := by
    apply Fin.ext
    simp [finCongr_symm]
  rw [h0, pow_zero]

lemma basis_one (e : Fin pb.dim ≃ Fin 2) (he : e = finCongr pb_dim) :
    (pb.basis.reindex e) 1 = gen := by
  simp only [Basis.reindex_apply, PowerBasis.basis_eq_pow, he, pb_gen]
  have h1 : (finCongr pb_dim).symm 1 = ⟨1, by simp [pb_dim]⟩ := by
    apply Fin.ext
    simp [finCongr_symm]
  rw [h1, pow_one]

lemma norm_w : Algebra.norm ℚ (2 * gen - 1) = 19 := by
  classical
  let e : Fin pb.dim ≃ Fin 2 := finCongr pb_dim
  let b : Basis (Fin 2) ℚ K := pb.basis.reindex e
  have hb0 : b 0 = 1 := basis_zero e rfl
  have hb1 : b 1 = gen := basis_one e rfl
  rw [show 2 * gen - 1 = 2 * b 1 - b 0 by simp [hb0, hb1],
    Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  set w : K := 2 * b 1 - b 0
  have hsq : b 1 ^ 2 = b 1 - 5 := by
    rw [hb1]
    linear_combination gen_sq
  have hmul0 : w * b 0 = (-1 : ℚ) • b 0 + (2 : ℚ) • b 1 := by
    simp only [w, hb0, Algebra.smul_def, map_neg, map_one, map_ofNat]
    ring
  have hmul1 : w * b 1 = (-10 : ℚ) • b 0 + (1 : ℚ) • b 1 := by
    simp only [w, hb0, Algebra.smul_def, map_neg, map_one, map_ofNat]
    ring_nf
    rw [hsq]
    ring
  have hrepr (c0 c1 : ℚ) :
      b.repr (c0 • b 0 + c1 • b 1) = Finsupp.single 0 c0 + Finsupp.single 1 c1 := by
    rw [map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self]
    simp [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h00 : Algebra.leftMulMatrix b w 0 0 = -1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmul0, hrepr]
    simp [Finsupp.add_apply, Finsupp.single_apply]
  have h01 : Algebra.leftMulMatrix b w 0 1 = -10 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmul1, hrepr]
    simp [Finsupp.add_apply, Finsupp.single_apply]
  have h10 : Algebra.leftMulMatrix b w 1 0 = 2 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmul0, hrepr]
    simp [Finsupp.add_apply, Finsupp.single_apply]
  have h11 : Algebra.leftMulMatrix b w 1 1 = 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmul1, hrepr]
    simp [Finsupp.add_apply, Finsupp.single_apply]
  simp only [h00, h01, h10, h11]
  norm_num

lemma discr_power : Algebra.discr ℚ pb.basis = -19 := by
  rw [Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := K) (pb := pb)]
  have hexp : finrank ℚ K * (finrank ℚ K - 1) / 2 = 1 := by
    rw [finrank_K]
  rw [hexp, pow_one, pb_gen, minpoly_gen]
  have hder : derivative (X ^ 2 - X + C (5 : ℚ)) = C (2 : ℚ) * X - 1 := by
    have hX2 : derivative (X ^ 2 : ℚ[X]) = C 2 * X := by
      simpa [pow_one] using (derivative_X_pow (R := ℚ) 2)
    rw [derivative_add, derivative_sub, hX2, derivative_X, derivative_C]
    ring
  rw [hder]
  have ha : aeval gen (C (2 : ℚ) * X - 1 : ℚ[X]) = 2 * gen - 1 := by
    simp only [aeval_sub, aeval_mul, aeval_X, aeval_C, map_one, map_ofNat]
  rw [ha, norm_w]
  norm_num

lemma discr_K : NumberField.discr K = -19 := by
  classical
  let e : Fin pb.dim ≃ Fin 2 := finCongr pb_dim
  let b : Basis (Fin 2) ℚ K := pb.basis.reindex e
  have hb0 : b 0 = 1 := basis_zero e rfl
  have hb1 : b 1 = gen := basis_one e rfl
  have hdisc_b : Algebra.discr ℚ b = -19 := by
    have hcoe : (⇑b : Fin 2 → K) = ⇑pb.basis ∘ ⇑e.symm := by
      ext i
      simp [b, Basis.reindex_apply]
    have hre : Algebra.discr ℚ (⇑b) = Algebra.discr ℚ pb.basis := by
      rw [hcoe]
      exact Algebra.discr_reindex ℚ pb.basis e
    change Algebra.discr ℚ (⇑b) = -19
    exact hre.trans discr_power
  have hcoord_int : ∀ j : Fin 2, IsIntegral ℤ (b j) := by
    rw [Fin.forall_fin_two]
    exact ⟨by rw [hb0]; exact isIntegral_one, by rw [hb1]; exact isIntegral_ℤ_gen⟩
  have heq : Algebra.discr ℚ b = Algebra.discr ℚ (integralBasis K) := by
    refine Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K ?_ ?_
    · intro i j
      rw [Basis.toMatrix_apply]
      obtain ⟨s, t, hst⟩ := exists_int_coords (integralBasis K j) <| by
        rw [integralBasis_apply]
        exact RingOfIntegers.isIntegral_coe (RingOfIntegers.basis K j)
      have hrepr : b.repr (integralBasis K j) =
          Finsupp.single 0 (s : ℚ) + Finsupp.single 1 (t : ℚ) := by
        rw [hst, ← hb1]
        have : (s : K) + (t : K) * b 1 = (s : ℚ) • b 0 + (t : ℚ) • b 1 := by
          rw [Algebra.smul_def, Algebra.smul_def, hb0]
          simp only [mul_one]
          rfl
        rw [this, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self]
        simp [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hrepr]
      fin_cases i <;> simp [Finsupp.add_apply, Finsupp.single_apply]
      · exact ⟨X - C s, monic_X_sub_C s, by simp⟩
      · exact ⟨X - C t, monic_X_sub_C t, by simp⟩
    · intro i j
      rw [Basis.toMatrix_apply]
      have hint := hcoord_int j
      have hcoe : algebraMap (𝓞 K) K ⟨b j, hint⟩ = b j := rfl
      rw [← hcoe, integralBasis_repr_apply]
      exact ⟨X - C ((RingOfIntegers.basis K).repr ⟨b j, hint⟩ i), monic_X_sub_C _, by simp⟩
  have : (NumberField.discr K : ℚ) = -19 := by
    rw [NumberField.coe_discr, ← heq, hdisc_b]
  exact_mod_cast this

lemma no_real_root (r : ℝ) : r ^ 2 - r + 5 ≠ 0 := by
  intro h
  have : (2 * r - 1) ^ 2 = -19 := by linear_combination 4 * h
  nlinarith [sq_nonneg (2 * r - 1)]

lemma nrRealPlaces_K : nrRealPlaces K = 0 := by
  classical
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun w => by
    have hreal : ComplexEmbedding.IsReal (embedding w.1) := isReal_iff.mp w.2
    have hr : ((hreal.embedding gen : ℝ) : ℂ) = embedding w.1 gen :=
      ComplexEmbedding.IsReal.coe_embedding_apply hreal gen
    have h0 : embedding w.1 gen ^ 2 - embedding w.1 gen + 5 = 0 := by
      simpa [map_add, map_sub, map_pow, map_ofNat] using congrArg (embedding w.1) gen_sq
    have : ((hreal.embedding gen : ℝ) : ℂ) ^ 2 - ((hreal.embedding gen : ℝ) : ℂ) + 5 = 0 := by
      simpa [hr] using h0
    exact no_real_root (hreal.embedding gen) (by exact_mod_cast this)⟩

lemma nrComplexPlaces_K : nrComplexPlaces K = 1 := by
  have hrank := card_add_two_mul_card_eq_rank K
  rw [nrRealPlaces_K, zero_add, finrank_K] at hrank
  omega

lemma minkowski_eq :
    (4 / π) ^ nrComplexPlaces K *
      ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|) =
      (2 / π) * √(19 : ℝ) := by
  rw [nrComplexPlaces_K, finrank_K, discr_K, pow_one]
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hpow : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
  have habs : |((-19 : ℤ) : ℝ)| = 19 := by norm_num
  rw [hfac, hpow, habs]
  field_simp

lemma cast_ofSci {m e : ℕ}
    (h : (OfScientific.ofScientific m true e : ℚ) = Rat.ofScientific m true e) :
    (OfScientific.ofScientific m true e : ℝ) = (m : ℝ) / (10 : ℝ) ^ e := by
  rw [← Rat.cast_ofScientific, h, Rat.ofScientific_true_def, Rat.cast_mkRat_of_ne_zero]
  · simp [Nat.cast_pow]
  · rw [Nat.cast_pow]
    exact pow_ne_zero e (by norm_num : (10 : ℝ) ≠ 0)

lemma minkowski_lt_three : (2 / π) * √(19 : ℝ) < 3 := by
  have hsqrt : √(19 : ℝ) < 4.36 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hfrac : 2 / π < 2 / 3.14 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d2
  have h1 : (2 / π) * √(19 : ℝ) < (2 / 3.14) * √(19 : ℝ) :=
    mul_lt_mul_of_pos_right hfrac (Real.sqrt_pos.mpr (by norm_num))
  have h2 : (2 / 3.14) * √(19 : ℝ) < (2 / 3.14) * 4.36 :=
    mul_lt_mul_of_pos_left hsqrt (div_pos (by norm_num) (by norm_num))
  have h314 : (3.14 : ℝ) = (314 : ℝ) / 10 ^ 2 :=
    cast_ofSci (m := 314) (e := 2) (Rat.ofScientific_ofNat_ofNat).symm
  have h436 : (4.36 : ℝ) = (436 : ℝ) / 10 ^ 2 :=
    cast_ofSci (m := 436) (e := 2) (Rat.ofScientific_ofNat_ofNat).symm
  have h3 : (2 : ℝ) / (3.14 : ℝ) * (4.36 : ℝ) < (3 : ℝ) := by
    rw [h314, h436]
    norm_num
  linarith

lemma minkowski_ge_two : 2 ≤ (2 / π) * √(19 : ℝ) := by
  have hsqrt : 4.3 < √(19 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hfrac : 2 / 3.15 < 2 / π :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d2
  have h1 : (2 / 3.15) * 4.3 < (2 / π) * 4.3 :=
    mul_lt_mul_of_pos_right hfrac (by norm_num)
  have h2 : (2 / π) * 4.3 < (2 / π) * √(19 : ℝ) :=
    mul_lt_mul_of_pos_left hsqrt (div_pos (by norm_num) Real.pi_pos)
  have h315 : (3.15 : ℝ) = (315 : ℝ) / 10 ^ 2 :=
    cast_ofSci (m := 315) (e := 2) (Rat.ofScientific_ofNat_ofNat).symm
  have h43 : (4.3 : ℝ) = (43 : ℝ) / 10 ^ 1 :=
    cast_ofSci (m := 43) (e := 1) (Rat.ofScientific_ofNat_ofNat).symm
  have h3 : (2 : ℝ) < (2 : ℝ) / (3.15 : ℝ) * (4.3 : ℝ) := by
    rw [h315, h43]
    norm_num
  linarith

lemma floor_minkowski :
    ⌊(4 / π) ^ nrComplexPlaces K *
      ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)⌋₊ = 2 := by
  rw [minkowski_eq, Nat.floor_eq_iff (by positivity)]
  refine ⟨minkowski_ge_two, ?_⟩
  exact minkowski_lt_three.trans_eq (by norm_num)

lemma degree_mod_two_tail :
    degree (X + (1 : (ZMod 2)[X])) < degree (X ^ 2 : (ZMod 2)[X]) := by
  rw [degree_X_pow]
  refine lt_of_le_of_lt ?_ (WithBot.coe_lt_coe.mpr (by decide : 1 < 2))
  refine (degree_add_le _ _).trans ?_
  simp [degree_X, degree_one, max_eq_left (by decide : (0 : WithBot ℕ) ≤ 1)]

lemma natDegree_mod_two : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  have heq : X ^ 2 + (X + 1 : (ZMod 2)[X]) = X ^ 2 + X + 1 := by ring
  rw [← heq]
  apply natDegree_eq_of_degree_eq_some
  rw [degree_add_eq_left_of_degree_lt degree_mod_two_tail, degree_X_pow]

lemma monic_mod_two : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
  have heq : X ^ 2 + (X + 1 : (ZMod 2)[X]) = X ^ 2 + X + 1 := by ring
  have hdeg : degree (X + (1 : (ZMod 2)[X])) < (2 : ℕ) :=
    degree_mod_two_tail.trans_eq (degree_X_pow (R := ZMod 2) 2)
  rw [← heq]
  exact monic_X_pow_add hdeg

lemma irreducible_mod_two : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · simp [natDegree_mod_two, Finset.mem_Icc]
  · intro x hx
    have hx' : x ^ 2 + x + 1 = 0 := by
      simpa [IsRoot, eval_add, eval_pow, eval_X, eval_one] using hx
    have hval : x.val = 0 ∨ x.val = 1 := by
      have := ZMod.val_lt x
      omega
    rcases hval with h0 | h1
    · have hx0 : x = 0 := by
        rw [← ZMod.natCast_zmod_val x, h0]
        rfl
      rw [hx0] at hx'
      exact absurd hx' (by decide : (1 : ZMod 2) ≠ 0)
    · have hx1 : x = 1 := by
        rw [← ZMod.natCast_zmod_val x, h1]
        rfl
      rw [hx1] at hx'
      have : (1 : ZMod 2) ^ 2 + 1 + 1 = 1 := by decide
      rw [this] at hx'
      exact absurd hx' (by decide : (1 : ZMod 2) ≠ 0)

lemma minpoly_theta (θ : 𝓞 K) (hθ : algebraMap (𝓞 K) K θ = gen) :
    minpoly ℤ θ = X ^ 2 - X + C 5 := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← minpoly.algebraMap_eq (IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K) θ, hθ]
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_ℤ_gen, minpoly_gen]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, eq_intCast (algebraMap ℤ ℚ)]
  norm_cast

lemma map_minpoly_two (θ : 𝓞 K) (hθ : algebraMap (𝓞 K) K θ = gen) :
    (minpoly ℤ θ).map (Int.castRingHom (ZMod 2)) = X ^ 2 + X + 1 := by
  rw [minpoly_theta θ hθ]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  have h5 : Int.castRingHom (ZMod 2) (5 : ℤ) = 1 := by decide
  rw [h5, CharTwo.sub_eq_add, C_1]

set_option maxHeartbeats 2000000 in
lemma pid_ringOfIntegers : IsPrincipalIdealRing (𝓞 K) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ {gen}
  haveI : IsIntegralClosure A ℤ K := isIntegralClosure_adjoin
  let eAK : A ≃ₐ[ℤ] 𝓞 K := IsIntegralClosure.equiv ℤ A K (𝓞 K)
  let pbA : PowerBasis ℤ A := Algebra.adjoin.powerBasis' isIntegral_ℤ_gen
  let pbO : PowerBasis ℤ (𝓞 K) := pbA.map eAK
  let θ : 𝓞 K := pbO.gen
  have hθ : algebraMap (𝓞 K) K θ = gen := by
    simp only [θ, pbO, pbA, PowerBasis.map_gen, Algebra.adjoin.powerBasis'_gen, eAK,
      IsIntegralClosure.algebraMap_equiv]
    rfl
  have htop : Algebra.adjoin ℤ {θ} = ⊤ := pbO.adjoin_gen_eq_top
  have hexp : RingOfIntegers.exponent θ = 1 :=
    (RingOfIntegers.exponent_eq_one_iff (θ := θ)).2 htop
  have hp : ¬ 2 ∣ RingOfIntegers.exponent θ := by
    rw [hexp]
    decide
  let Q : (ZMod 2)[X] := X ^ 2 + X + 1
  have hQ : Q ∈ RingOfIntegers.monicFactorsMod (p := 2) (θ := θ) := by
    unfold RingOfIntegers.monicFactorsMod
    rw [map_minpoly_two θ hθ, UniqueFactorizationMonoid.normalizedFactors_irreducible
      irreducible_mod_two, monic_mod_two.normalize_eq_self]
    simp [Q]
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (fun p hpmem hpprime => ?_)
  have hfloor := floor_minkowski
  have hpI := Finset.mem_Icc.mp hpmem
  rw [hfloor] at hpI
  rcases hpI with ⟨hlo, hhi⟩
  have hp2 : p = 2 := by
    have : p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl
    · exact absurd hpprime Nat.not_prime_one
    · rfl
  subst hp2
  let eP := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (θ := θ) (p := 2) hp).symm ⟨Q, hQ⟩
  refine ⟨(eP : Ideal (𝓞 K)), eP.prop, Or.inl ?_⟩
  have hdeg := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (θ := θ) (p := 2) hp hQ
  have hnat : Q.natDegree = 2 := natDegree_mod_two
  rw [hdeg, hnat, hfloor]
  decide

set_option maxHeartbeats 2000000 in
theorem isPrincipalIdealRing_of_quadratic_integer_19 :
    IsPrincipalIdealRing (Algebra.adjoin ℤ {(1 + (Real.sqrt 19) * Complex.I) / 2}) ∧ IsDomain (Algebra.adjoin ℤ {(1 + (Real.sqrt 19) * Complex.I) / 2}) := by
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ {gen}
  haveI : IsIntegralClosure A ℤ K := isIntegralClosure_adjoin
  haveI : IsPrincipalIdealRing (𝓞 K) := pid_ringOfIntegers
  have hpidA : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective (RingOfIntegers.equiv (K := K) A)
      (RingOfIntegers.equiv (K := K) A).surjective
  set incl : K →ₐ[ℤ] ℂ := (IntermediateField.val (ℚ⟮α⟯)).restrictScalars ℤ
  have hincl : incl gen = α := by
    simp only [incl, AlgHom.restrictScalars_apply, IntermediateField.coe_val]
    rfl
  have hmap : A.map incl = Algebra.adjoin ℤ {α} := by
    rw [AlgHom.map_adjoin_singleton, hincl]
  have hα : Algebra.adjoin ℤ {α} =
      Algebra.adjoin ℤ {(1 + (Real.sqrt 19) * Complex.I) / 2} := rfl
  set psi : A →ₐ[ℤ] A.map incl := incl.subalgebraMap A
  set eps : A.map incl ≃ₐ[ℤ] Algebra.adjoin ℤ {α} := Subalgebra.equivOfEq _ _ hmap
  have hsurj : Function.Surjective (eps.toAlgHom.comp psi) :=
    (EquivLike.surjective eps).comp (AlgHom.subalgebraMap_surjective (f := incl) (S := A))
  have hpidα : IsPrincipalIdealRing (Algebra.adjoin ℤ {α}) :=
    IsPrincipalIdealRing.of_surjective (eps.toAlgHom.comp psi) hsurj
  rw [← hα]
  exact ⟨hpidα, inferInstance⟩

end Problem12
