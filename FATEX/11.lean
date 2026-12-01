import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

namespace Problem11

/--
Definition of a Euclidean norm taking value in \(\mathbb{N}\).
-/
class EuclideanNormNat (R : Type) [CommRing R] extends Nontrivial R where
  quotient : R → R → R
  quotient_zero : ∀ a, quotient a 0 = 0
  remainder : R → R → R
  quotient_mul_add_remainder_eq : ∀ a b, b * quotient a b + remainder a b = a
  norm : R → ℕ
  remainder_lt : ∀ (a) {b}, b ≠ 0 → norm (remainder a b) < norm b
  mul_left_not_lt : ∀ (a) {b}, b ≠ 0 → ¬ norm (a * b) < norm a

noncomputable section

private abbrev gen : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.C 1

private abbrev quad : Polynomial ℝ :=
  Polynomial.X ^ 2 + 1

private abbrev fPoly : Polynomial (Polynomial ℝ) :=
  Polynomial.X ^ 2 + Polynomial.C quad

private lemma fPoly_monic : fPoly.Monic := by
  have hlt : Polynomial.degree (Polynomial.C quad) < (2 : ℕ) :=
    lt_of_le_of_lt Polynomial.degree_C_le
      (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 1))
  simpa [fPoly] using Polynomial.monic_X_pow_add hlt

private lemma fPoly_degree : fPoly.degree = 2 := by
  rw [fPoly]
  have hlt : Polynomial.degree (Polynomial.C quad) <
      Polynomial.degree (Polynomial.X ^ 2 : Polynomial (Polynomial ℝ)) := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le
      (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 1))
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow, Nat.cast_ofNat]

private lemma fPoly_natDegree : fPoly.natDegree = 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some fPoly_degree

private lemma fPoly_ne_one : fPoly ≠ 1 := by
  intro h
  have hnat := congrArg Polynomial.natDegree h
  rw [fPoly_natDegree, Polynomial.natDegree_one] at hnat
  exact Nat.noConfusion hnat

private lemma fPoly_degree_ne_zero : fPoly.degree ≠ 0 := by
  rw [fPoly_degree]
  intro h
  exact Nat.noConfusion (WithBot.coe_injective h)

private lemma quad_natDegree : quad.natDegree = 2 := by
  rw [quad, ← Polynomial.C_1]
  exact Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ℝ))

private lemma quad_ne_zero : quad ≠ 0 := by
  intro h
  have hnat := congrArg Polynomial.natDegree h
  rw [quad_natDegree, Polynomial.natDegree_zero] at hnat
  exact Nat.noConfusion hnat

private def coeffRingEquiv : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)))

private lemma coeffRingEquiv_X : coeffRingEquiv (MvPolynomial.X 0) = Polynomial.X := by
  rw [coeffRingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_zero (R := ℝ) (n := 0),
    Polynomial.coe_mapAlgEquiv, Polynomial.map_X]

private lemma coeffRingEquiv_C (r : ℝ) :
    coeffRingEquiv (MvPolynomial.C r) = Polynomial.C r := by
  rw [coeffRingEquiv, AlgEquiv.trans_apply]
  have hcomm := (MvPolynomial.finSuccEquiv ℝ 0).commutes r
  rw [MvPolynomial.algebraMap_eq] at hcomm
  rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin 0) ℝ)
    (Polynomial (MvPolynomial (Fin 0) ℝ))] at hcomm
  rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] at hcomm
  rw [hcomm, Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  have hcomm2 := (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).commutes r
  rw [MvPolynomial.algebraMap_eq] at hcomm2
  rw [RingHom.coe_coe, hcomm2, Algebra.algebraMap_self, RingHom.id_apply]

private def toUnivariate : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv coeffRingEquiv)

private lemma finSucc_gen :
    MvPolynomial.finSuccEquiv ℝ 1 gen =
      Polynomial.X ^ 2 +
        Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ 2 + MvPolynomial.C (1 : ℝ)) := by
  have h0 : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X 0) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero (R := ℝ) (n := 1)
  have h1 : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X 1) =
      Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
    have hsucc :
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
          (MvPolynomial.X (Fin.succ (0 : Fin 1)) : MvPolynomial (Fin 2) ℝ) := rfl
    rw [hsucc]
    exact MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 1) (j := (0 : Fin 1))
  have hC : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.C (1 : ℝ)) =
      Polynomial.C (MvPolynomial.C (1 : ℝ)) := by
    have hcomm := (MvPolynomial.finSuccEquiv ℝ 1).commutes (1 : ℝ)
    rw [MvPolynomial.algebraMap_eq] at hcomm
    rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin 1) ℝ)
      (Polynomial (MvPolynomial (Fin 1) ℝ))] at hcomm
    rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] at hcomm
    exact hcomm
  simp only [gen, map_add, map_pow, h0, h1, hC]
  rw [← map_pow (Polynomial.C : MvPolynomial (Fin 1) ℝ →+* _) (MvPolynomial.X (0 : Fin 1)) 2,
    add_assoc,
    ← map_add (Polynomial.C : MvPolynomial (Fin 1) ℝ →+* _)
      ((MvPolynomial.X (0 : Fin 1)) ^ 2) (MvPolynomial.C 1)]

private lemma toUnivariate_gen : toUnivariate gen = fPoly := by
  rw [toUnivariate, AlgEquiv.trans_apply, finSucc_gen, Polynomial.coe_mapAlgEquiv,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hcoef :
      coeffRingEquiv ((MvPolynomial.X (0 : Fin 1)) ^ 2 + MvPolynomial.C 1) = quad := by
    rw [map_add, map_pow, coeffRingEquiv_X, coeffRingEquiv_C, Polynomial.C_1]
  rw [fPoly, RingHom.coe_coe]
  congr 1
  exact congrArg Polynomial.C hcoef

private def quotEquiv :
    (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {gen}) ≃ₐ[ℝ] AdjoinRoot fPoly :=
  Ideal.quotientEquivAlg (R₁ := ℝ) (Ideal.span {gen}) (Ideal.span {fPoly}) toUnivariate <| by
    show Ideal.span {fPoly} =
      Ideal.map (toUnivariate : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ))
        (Ideal.span {gen})
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, toUnivariate_gen]

private def aCoeff (z : AdjoinRoot fPoly) : Polynomial ℝ :=
  (AdjoinRoot.modByMonicHom fPoly_monic z).coeff 0

private def bCoeff (z : AdjoinRoot fPoly) : Polynomial ℝ :=
  (AdjoinRoot.modByMonicHom fPoly_monic z).coeff 1

private lemma rep_natDegree_lt (z : AdjoinRoot fPoly) :
    (AdjoinRoot.modByMonicHom fPoly_monic z).natDegree < 2 :=
  AdjoinRoot.induction_on fPoly z fun g => by
    rw [AdjoinRoot.modByMonicHom_mk]
    have hlt := Polynomial.natDegree_modByMonic_lt g fPoly_monic fPoly_ne_one
    rw [fPoly_natDegree] at hlt
    exact hlt

private lemma rep_eq (z : AdjoinRoot fPoly) :
    AdjoinRoot.modByMonicHom fPoly_monic z =
      Polynomial.C (aCoeff z) + Polynomial.C (bCoeff z) * Polynomial.X := by
  ext n
  cases n with
  | zero =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
        if_neg Nat.zero_ne_one, add_zero]
      unfold aCoeff
      rfl
  | succ n =>
      cases n with
      | zero =>
          rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg Nat.one_ne_zero,
            Polynomial.coeff_C_mul_X, if_pos rfl, zero_add]
          unfold bCoeff
          rw [zero_add]
      | succ n =>
          have hle : 2 ≤ n.succ.succ :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
          have hlt : (AdjoinRoot.modByMonicHom fPoly_monic z).natDegree < n.succ.succ :=
            Nat.lt_of_lt_of_le (rep_natDegree_lt z) hle
          have hne : n.succ.succ ≠ 1 := by
            intro h
            exact Nat.noConfusion (Nat.succ_injective h)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_add,
            Polynomial.coeff_C, if_neg (Nat.succ_ne_zero (n.succ)),
            Polynomial.coeff_C_mul_X, if_neg hne, add_zero]

private lemma mk_rep (z : AdjoinRoot fPoly) :
    AdjoinRoot.mk fPoly (Polynomial.C (aCoeff z) + Polynomial.C (bCoeff z) * Polynomial.X) = z := by
  rw [← rep_eq z]
  exact AdjoinRoot.mk_leftInverse fPoly_monic z

private lemma z_repr (z : AdjoinRoot fPoly) :
    z = AdjoinRoot.of fPoly (aCoeff z) +
      AdjoinRoot.of fPoly (bCoeff z) * AdjoinRoot.root fPoly := by
  conv_lhs => rw [← mk_rep z]
  rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C]

private lemma root_sq : AdjoinRoot.root fPoly ^ 2 = -AdjoinRoot.of fPoly quad := by
  have h := AdjoinRoot.eval₂_root fPoly
  simp only [fPoly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma eval₂_neg_root :
    fPoly.eval₂ (AdjoinRoot.of fPoly) (-AdjoinRoot.root fPoly) = 0 := by
  have hroot : fPoly.eval₂ (AdjoinRoot.of fPoly) (AdjoinRoot.root fPoly) = 0 :=
    AdjoinRoot.eval₂_root fPoly
  simp only [fPoly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hroot ⊢
  have hsq : (-AdjoinRoot.root fPoly) ^ 2 = AdjoinRoot.root fPoly ^ 2 := by ring
  rw [hsq]
  exact hroot

private def conjHom : AdjoinRoot fPoly →+* AdjoinRoot fPoly :=
  AdjoinRoot.lift (f := fPoly) (AdjoinRoot.of fPoly) (-AdjoinRoot.root fPoly) eval₂_neg_root

private lemma conj_z (z : AdjoinRoot fPoly) :
    conjHom z = AdjoinRoot.of fPoly (aCoeff z) -
      AdjoinRoot.of fPoly (bCoeff z) * AdjoinRoot.root fPoly := by
  conv_lhs => rw [z_repr z]
  simp only [map_add, map_mul, conjHom, AdjoinRoot.lift_of, AdjoinRoot.lift_root, mul_neg]
  ring

private def delta (z : AdjoinRoot fPoly) : Polynomial ℝ :=
  (aCoeff z) ^ 2 + quad * (bCoeff z) ^ 2

private lemma mul_conj (z : AdjoinRoot fPoly) :
    z * conjHom z = AdjoinRoot.of fPoly (delta z) := by
  set a : Polynomial ℝ := aCoeff z
  set b : Polynomial ℝ := bCoeff z
  have hz : z =
      AdjoinRoot.of fPoly a + AdjoinRoot.of fPoly b * AdjoinRoot.root fPoly := by
    simpa [a, b] using z_repr z
  have hc : conjHom z =
      AdjoinRoot.of fPoly a - AdjoinRoot.of fPoly b * AdjoinRoot.root fPoly := by
    simpa [a, b] using conj_z z
  conv_lhs =>
    rw [hc, hz]
  have hsq :
      (AdjoinRoot.of fPoly a + AdjoinRoot.of fPoly b * AdjoinRoot.root fPoly) *
        (AdjoinRoot.of fPoly a - AdjoinRoot.of fPoly b * AdjoinRoot.root fPoly) =
      AdjoinRoot.of fPoly a ^ 2 - (AdjoinRoot.of fPoly b * AdjoinRoot.root fPoly) ^ 2 := by
    ring
  rw [hsq]
  have hsq2 :
      (AdjoinRoot.of fPoly b * AdjoinRoot.root fPoly) ^ 2 =
        AdjoinRoot.of fPoly b ^ 2 * AdjoinRoot.root fPoly ^ 2 := by
    ring
  rw [hsq2, root_sq]
  have hneg :
      AdjoinRoot.of fPoly a ^ 2 -
          AdjoinRoot.of fPoly b ^ 2 * (-AdjoinRoot.of fPoly quad) =
        AdjoinRoot.of fPoly a ^ 2 +
          AdjoinRoot.of fPoly b ^ 2 * AdjoinRoot.of fPoly quad := by
    ring
  rw [hneg, ← map_pow, ← map_pow, ← map_mul, ← map_add]
  congr 1
  simp [delta, a, b]
  ring

private lemma delta_mul (z w : AdjoinRoot fPoly) : delta (z * w) = delta z * delta w := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero (f := fPoly) fPoly_degree_ne_zero
  calc
    AdjoinRoot.of fPoly (delta (z * w)) = (z * w) * conjHom (z * w) := (mul_conj (z * w)).symm
    _ = (z * w) * (conjHom z * conjHom w) := by rw [map_mul]
    _ = (z * conjHom z) * (w * conjHom w) := by ring
    _ = AdjoinRoot.of fPoly (delta z) * AdjoinRoot.of fPoly (delta w) := by
      rw [mul_conj z, mul_conj w]
    _ = AdjoinRoot.of fPoly (delta z * delta w) := by rw [map_mul]

private lemma one_mod : AdjoinRoot.modByMonicHom fPoly_monic (1 : AdjoinRoot fPoly) = 1 := by
  have hC : (Polynomial.C (1 : Polynomial ℝ)) = 1 := Polynomial.C_1
  have hmk : AdjoinRoot.mk fPoly (1 : Polynomial (Polynomial ℝ)) = 1 := by
    rw [← hC, AdjoinRoot.mk_C, map_one]
  rw [← hmk, AdjoinRoot.modByMonicHom_mk]
  exact (Polynomial.modByMonic_eq_self_iff fPoly_monic).2 <| by
    rw [Polynomial.degree_one, fPoly_degree]
    exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 1)

private lemma delta_one : delta (1 : AdjoinRoot fPoly) = 1 := by
  have ha : aCoeff (1 : AdjoinRoot fPoly) = 1 := by
    unfold aCoeff
    rw [one_mod, Polynomial.coeff_one_zero]
  have hb : bCoeff (1 : AdjoinRoot fPoly) = 0 := by
    unfold bCoeff
    rw [one_mod, Polynomial.coeff_one, if_neg Nat.one_ne_zero]
  rw [delta, ha, hb, zero_pow (Nat.succ_ne_zero 1), mul_zero, add_zero, one_pow]

private lemma delta_isUnit {z : AdjoinRoot fPoly} (hz : IsUnit z) : IsUnit (delta z) := by
  rcases isUnit_iff_exists_inv.mp hz with ⟨w, hw⟩
  have hmul := delta_mul z w
  rw [hw, delta_one] at hmul
  exact IsUnit.of_mul_eq_one (delta w) hmul.symm

private lemma bCoeff_eq_zero_of_isUnit_delta {z : AdjoinRoot fPoly}
    (hu : IsUnit (delta z)) : bCoeff z = 0 := by
  by_contra hb
  have hdeg0 : Polynomial.degree (delta z) = 0 :=
    Polynomial.isUnit_iff_degree_eq_zero.mp hu
  set a : Polynomial ℝ := aCoeff z
  set b : Polynomial ℝ := bCoeff z
  have hδ : delta z = a ^ 2 + quad * b ^ 2 := by
    unfold delta
    rfl
  have hlc_b : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
  have hlc_quad : quad.leadingCoeff = 1 := by
    unfold quad
    rw [← Polynomial.C_1]
    exact Polynomial.leadingCoeff_X_pow_add_C (n := 2) (hn := Nat.zero_lt_succ 1) (r := (1 : ℝ))
  have hnat_b2 : (b ^ 2).natDegree = 2 * b.natDegree :=
    Polynomial.natDegree_pow' (p := b) (n := 2) (pow_ne_zero 2 hlc_b)
  have hnat_q : (quad * b ^ 2).natDegree = 2 + 2 * b.natDegree := by
    have hmul := Polynomial.natDegree_mul' (p := quad) (q := b ^ 2) <| by
      rw [hlc_quad, Polynomial.leadingCoeff_pow]
      exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hlc_b)
    rw [hmul, quad_natDegree, hnat_b2]
  have hq_ne : quad * b ^ 2 ≠ 0 := mul_ne_zero quad_ne_zero (pow_ne_zero 2 hb)
  have hlc_q : (quad * b ^ 2).leadingCoeff = b.leadingCoeff ^ 2 := by
    rw [Polynomial.leadingCoeff_mul, hlc_quad, one_mul, Polynomial.leadingCoeff_pow]
  have hlc_sum : (a ^ 2).leadingCoeff + (quad * b ^ 2).leadingCoeff ≠ 0 := by
    rw [hlc_q, Polynomial.leadingCoeff_pow]
    exact ne_of_gt <| add_pos_of_nonneg_of_pos (sq_nonneg a.leadingCoeff)
      (sq_pos_of_ne_zero hlc_b)
  have hdeg := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero
    (p := a ^ 2) (q := quad * b ^ 2) hlc_sum
  have hmax : Polynomial.degree (delta z) =
      max (Polynomial.degree (a ^ 2)) (Polynomial.degree (quad * b ^ 2)) := by
    simpa [hδ] using hdeg
  rw [hdeg0] at hmax
  have hqdeg : Polynomial.degree (quad * b ^ 2) =
      ((2 + 2 * b.natDegree : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq_ne, hnat_q]
  have hle : Polynomial.degree (quad * b ^ 2) ≤
      max (Polynomial.degree (a ^ 2)) (Polynomial.degree (quad * b ^ 2)) :=
    le_max_right _ _
  rw [← hmax] at hle
  rw [hqdeg] at hle
  have hnatle : 2 + 2 * b.natDegree ≤ 0 := WithBot.coe_le_coe.mp hle
  have h2 : 2 ≤ 0 := le_trans (Nat.le_add_right 2 (2 * b.natDegree)) hnatle
  exact absurd h2 (Nat.not_succ_le_zero 1)

private lemma isUnit_iff_algebraMap (z : AdjoinRoot fPoly) :
    IsUnit z ↔ ∃ r : ℝ, r ≠ 0 ∧ z = algebraMap ℝ (AdjoinRoot fPoly) r := by
  constructor
  · intro hu
    have hd := delta_isUnit hu
    have hb := bCoeff_eq_zero_of_isUnit_delta hd
    have hdeg0 : Polynomial.degree (delta z) = 0 :=
      Polynomial.isUnit_iff_degree_eq_zero.mp hd
    have hδ : delta z = (aCoeff z) ^ 2 := by simp [delta, hb, mul_zero, add_zero]
    rw [hδ] at hdeg0
    have ha : aCoeff z ≠ 0 := by
      intro ha0
      rw [ha0, zero_pow (Nat.succ_ne_zero 1), Polynomial.degree_zero] at hdeg0
      exact absurd hdeg0 WithBot.bot_ne_coe
    have hnat0 : ((aCoeff z) ^ 2).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some hdeg0
    have hmul : ((aCoeff z) ^ 2).natDegree = 2 * (aCoeff z).natDegree :=
      Polynomial.natDegree_pow' (p := aCoeff z) (n := 2)
        (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr ha))
    rw [hmul] at hnat0
    have hnda : (aCoeff z).natDegree = 0 := by
      rcases Nat.mul_eq_zero.mp hnat0 with h2 | h0
      · exact absurd h2 (Nat.succ_ne_zero 1)
      · exact h0
    have hda : Polynomial.degree (aCoeff z) = 0 := by
      rw [Polynomial.degree_eq_natDegree ha, hnda, Nat.cast_zero]
    have heq : aCoeff z = Polynomial.C ((aCoeff z).coeff 0) :=
      Polynomial.eq_C_of_degree_eq_zero hda
    have hr : (aCoeff z).coeff 0 ≠ 0 := by
      intro hzero
      exact ha (by rw [heq, hzero, map_zero])
    refine ⟨(aCoeff z).coeff 0, hr, ?_⟩
    have hz := z_repr z
    rw [hb, heq] at hz
    rw [map_zero (AdjoinRoot.of fPoly), zero_mul, add_zero] at hz
    have hmap : algebraMap ℝ (AdjoinRoot fPoly) ((aCoeff z).coeff 0) =
        AdjoinRoot.of fPoly (Polynomial.C ((aCoeff z).coeff 0)) := by
      rw [AdjoinRoot.algebraMap_eq' (f := fPoly) (S := ℝ), Polynomial.algebraMap_eq,
        RingHom.comp_apply]
    exact hz.trans hmap.symm
  · rintro ⟨r, hr, rfl⟩
    exact IsUnit.map (algebraMap ℝ (AdjoinRoot fPoly)) (isUnit_iff_ne_zero.mpr hr)

private lemma eta_mod :
    AdjoinRoot.modByMonicHom fPoly_monic (AdjoinRoot.of fPoly Polynomial.X) =
      Polynomial.C Polynomial.X := by
  have hmk := (AdjoinRoot.mk_C (f := fPoly) (Polynomial.X : Polynomial ℝ)).symm
  rw [hmk, AdjoinRoot.modByMonicHom_mk]
  exact (Polynomial.modByMonic_eq_self_iff fPoly_monic).2 <| by
    rw [Polynomial.degree_C Polynomial.X_ne_zero, fPoly_degree]
    exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ 1)

private lemma eta_coeffs :
    aCoeff (AdjoinRoot.of fPoly Polynomial.X) = Polynomial.X ∧
      bCoeff (AdjoinRoot.of fPoly Polynomial.X) = 0 := by
  constructor
  · unfold aCoeff
    rw [eta_mod, Polynomial.coeff_C_zero]
  · unfold bCoeff
    rw [eta_mod, Polynomial.coeff_C, if_neg Nat.one_ne_zero]

private lemma eta_ne_zero : AdjoinRoot.of fPoly Polynomial.X ≠ 0 := by
  intro h
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (f := fPoly) fPoly_degree_ne_zero
  exact Polynomial.X_ne_zero (hinj (h.trans (map_zero _).symm))

private lemma eta_not_isUnit : ¬ IsUnit (AdjoinRoot.of fPoly Polynomial.X) := by
  intro hu
  have hd := delta_isUnit hu
  have hc := eta_coeffs
  have hδ : delta (AdjoinRoot.of fPoly Polynomial.X) = Polynomial.X ^ 2 := by
    rw [delta, hc.1, hc.2, zero_pow (Nat.succ_ne_zero 1), mul_zero, add_zero]
  rw [hδ] at hd
  have hdeg := Polynomial.isUnit_iff_degree_eq_zero.mp hd
  rw [Polynomial.degree_X_pow] at hdeg
  exact Nat.noConfusion (WithBot.coe_injective hdeg)

private lemma exists_min_norm {norm : AdjoinRoot fPoly → ℕ} {a0 : AdjoinRoot fPoly}
    (ha0 : a0 ≠ 0) (hu0 : ¬ IsUnit a0) :
    ∃ π : AdjoinRoot fPoly, π ≠ 0 ∧ ¬ IsUnit π ∧
      ∀ b : AdjoinRoot fPoly, b ≠ 0 → ¬ IsUnit b → norm π ≤ norm b := by
  classical
  let P : ℕ → Prop := fun n => ∃ a : AdjoinRoot fPoly, a ≠ 0 ∧ ¬ IsUnit a ∧ norm a = n
  have hP0 : P (norm a0) := ⟨a0, ha0, hu0, rfl⟩
  have key : ∀ n, P n → ∃ m, P m ∧ m ≤ n ∧ ∀ k, P k → m ≤ k := by
    intro n
    refine Nat.strongRecOn
      (motive := fun n => P n → ∃ m, P m ∧ m ≤ n ∧ ∀ k, P k → m ≤ k) n ?_
    intro n ih hn
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hPm⟩ := h
      obtain ⟨m0, hm0, hm0le, hmin⟩ := ih m hm hPm
      exact ⟨m0, hm0, hm0le.trans (Nat.le_of_lt hm), hmin⟩
    · refine ⟨n, hn, le_rfl, ?_⟩
      intro k hk
      exact Nat.le_of_not_lt fun hlt => h ⟨k, hlt, hk⟩
  obtain ⟨m, hm, -, hmin⟩ := key (norm a0) hP0
  obtain ⟨π, hπ0, hπu, hπn⟩ := hm
  refine ⟨π, hπ0, hπu, ?_⟩
  intro b hb0 hbu
  have hle : m ≤ norm b := hmin (norm b) ⟨b, hb0, hbu, rfl⟩
  rw [← hπn] at hle
  exact hle

set_option maxHeartbeats 200000 in
/--
Let \( A = \mathbb{R}[X, Y]/(X^2 + Y^2 + 1) \). Then it is not a Euclidean domain.
-/
theorem not_isomorphic_euclideanDomain : IsEmpty <| EuclideanNormNat (((MvPolynomial (Fin 2) ℝ) ⧸
    Ideal.span {(.X 0 ^ 2 + .X 1 ^ 2 + .C 1: MvPolynomial (Fin 2) ℝ)})) := by
  refine ⟨fun E => ?_⟩
  classical
  let e := quotEquiv.toRingEquiv
  let normA : AdjoinRoot fPoly → ℕ := fun x => E.norm (e.symm x)
  let quotA : AdjoinRoot fPoly → AdjoinRoot fPoly → AdjoinRoot fPoly :=
    fun x y => e (E.quotient (e.symm x) (e.symm y))
  let remA : AdjoinRoot fPoly → AdjoinRoot fPoly → AdjoinRoot fPoly :=
    fun x y => e (E.remainder (e.symm x) (e.symm y))
  have hdiv_eq : ∀ x y : AdjoinRoot fPoly, y * quotA x y + remA x y = x := by
    intro x y
    apply e.symm.injective
    simp only [quotA, remA, map_add, map_mul, RingEquiv.symm_apply_apply]
    exact E.quotient_mul_add_remainder_eq (e.symm x) (e.symm y)
  have hrem_lt : ∀ x y : AdjoinRoot fPoly, y ≠ 0 → normA (remA x y) < normA y := by
    intro x y hy
    have hy' : e.symm y ≠ 0 := by
      intro h
      apply hy
      simpa [RingEquiv.apply_symm_apply] using congrArg e h
    simpa [normA, remA, RingEquiv.symm_apply_apply] using
      E.remainder_lt (e.symm x) hy'
  let η : AdjoinRoot fPoly := AdjoinRoot.of fPoly Polynomial.X
  obtain ⟨π, hπ0, hπu, hmin⟩ := exists_min_norm (norm := normA) (a0 := η) eta_ne_zero eta_not_isUnit
  have hconst : ∀ x : AdjoinRoot fPoly, ∃ c : ℝ,
      remA x π = algebraMap ℝ (AdjoinRoot fPoly) c := by
    intro x
    have hlt := hrem_lt x π hπ0
    have htri : remA x π = 0 ∨ IsUnit (remA x π) := by
      by_contra h
      have hne : remA x π ≠ 0 := fun hz => h (Or.inl hz)
      have hnu : ¬ IsUnit (remA x π) := fun hu => h (Or.inr hu)
      exact lt_irrefl _ (lt_of_lt_of_le hlt (hmin _ hne hnu))
    rcases htri with h0 | hu
    · refine ⟨0, ?_⟩
      rw [h0]
      exact (map_zero (algebraMap ℝ (AdjoinRoot fPoly))).symm
    · rcases (isUnit_iff_algebraMap (remA x π)).1 hu with ⟨c, -, hc⟩
      exact ⟨c, hc⟩
  let α : AdjoinRoot fPoly := AdjoinRoot.root fPoly
  obtain ⟨u, hu⟩ := hconst α
  obtain ⟨v, hv⟩ := hconst η
  have hsubα : π * quotA α π = α - algebraMap ℝ (AdjoinRoot fPoly) u := by
    have hquot := hdiv_eq α π
    rw [hu] at hquot
    exact eq_sub_of_add_eq hquot
  have hsubη : π * quotA η π = η - algebraMap ℝ (AdjoinRoot fPoly) v := by
    have hquot := hdiv_eq η π
    rw [hv] at hquot
    exact eq_sub_of_add_eq hquot
  have hrel : α ^ 2 + η ^ 2 + 1 = 0 := by
    have hquad : AdjoinRoot.of fPoly quad = η ^ 2 + 1 := by
      simp [quad, η, map_add, map_pow, map_one]
    rw [root_sq, hquad]
    ring
  have hexp :
      (α - algebraMap ℝ (AdjoinRoot fPoly) u) * (α + algebraMap ℝ (AdjoinRoot fPoly) u) +
        (η - algebraMap ℝ (AdjoinRoot fPoly) v) * (η + algebraMap ℝ (AdjoinRoot fPoly) v) +
        algebraMap ℝ (AdjoinRoot fPoly) (u ^ 2 + v ^ 2 + 1) = 0 := by
    have hmap : algebraMap ℝ (AdjoinRoot fPoly) (u ^ 2 + v ^ 2 + 1) =
        (algebraMap ℝ (AdjoinRoot fPoly) u) ^ 2 +
          (algebraMap ℝ (AdjoinRoot fPoly) v) ^ 2 + 1 := by
      simp [map_add, map_pow, map_one]
    rw [hmap]
    have :
        (α - algebraMap ℝ (AdjoinRoot fPoly) u) * (α + algebraMap ℝ (AdjoinRoot fPoly) u) +
          (η - algebraMap ℝ (AdjoinRoot fPoly) v) * (η + algebraMap ℝ (AdjoinRoot fPoly) v) +
          ((algebraMap ℝ (AdjoinRoot fPoly) u) ^ 2 +
            (algebraMap ℝ (AdjoinRoot fPoly) v) ^ 2 + 1) =
        α ^ 2 + η ^ 2 + 1 := by
      ring
    rw [this, hrel]
  have hca : π ∣ algebraMap ℝ (AdjoinRoot fPoly) (u ^ 2 + v ^ 2 + 1) := by
    have hneg := eq_neg_of_add_eq_zero_right hexp
    rw [hneg]
    refine dvd_neg.mpr ?_
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left ⟨quotA α π, hsubα.symm⟩ _
    · exact dvd_mul_of_dvd_left ⟨quotA η π, hsubη.symm⟩ _
  have hc_pos : (0 : ℝ) < u ^ 2 + v ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg u) (sq_nonneg v)) zero_lt_one
  rcases hca with ⟨q, hq⟩
  have hu_c : IsUnit (algebraMap ℝ (AdjoinRoot fPoly) (u ^ 2 + v ^ 2 + 1)) :=
    IsUnit.map (algebraMap ℝ (AdjoinRoot fPoly)) (isUnit_iff_ne_zero.mpr (ne_of_gt hc_pos))
  rcases isUnit_iff_exists_inv.mp hu_c with ⟨w, hw⟩
  have hunit : IsUnit π :=
    IsUnit.of_mul_eq_one (q * w) <| by
      rw [← mul_assoc, ← hq, hw]
  exact hπu hunit

end

end Problem11
