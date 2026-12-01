import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.GroupTheory.PGroup

namespace Problem16

open IntermediateField

/--
A Galois extension such that the degree of the extension is a power of a prime \( p \) is
called a p-extension.
-/
class IsPExtension (F E : Type) [Field F] [Field E] [Algebra F E]
    (p : ℕ) : Prop extends IsGalois F E where
    rank_eq_pow : ∃ (n : ℕ), Module.rank F E = p ^ n

lemma finiteDimensional_of_rank_eq_pow (F E : Type) [Field F] [Field E] [Algebra F E]
    {p n : ℕ} (h : Module.rank F E = p ^ n) : FiniteDimensional F E :=
  Module.finite_of_rank_eq_nat (n := p ^ n) (by rw [Nat.cast_pow, h])

/--
Let $p$ be a prime and let $F$ be a field.
Let $K$ be a finite Galois extension of $F$ whose Galois group is a $p$-group (i.e., the degree
$[K : F]$ is a power of $p$). Such an extension is called a \emph{$p$-extension} (note that
$p$-extensions are Galois by definition). Let $L$ be a $p$-extension of $K$. Prove that the
Galois closure of $L$ over $F$ is a $p$-extension of $F$.
-/
theorem normalClosure_isPExtension_of_isPExtension (F E : Type) [Field F] [Field E]
    [Algebra F E] (L : IntermediateField F E) (K : IntermediateField F L) (p : ℕ) (hp : p.Prime)
    [IsPExtension F K p] [IsGalois K L] [IsPExtension K L p]
    (h_normalClosure : IsNormalClosure F L E) : IsPExtension F E p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨nK, hrK⟩ := IsPExtension.rank_eq_pow (F := F) (E := K) (p := p)
  obtain ⟨nL, hrL⟩ := IsPExtension.rank_eq_pow (F := K) (E := L) (p := p)
  haveI : FiniteDimensional F K := finiteDimensional_of_rank_eq_pow F K hrK
  haveI : FiniteDimensional K L := finiteDimensional_of_rank_eq_pow K L hrL
  haveI : FiniteDimensional F L := FiniteDimensional.trans F K L
  have hfinFK : Module.finrank F K = p ^ nK := by
    have h := congrArg Cardinal.toNat hrK
    simpa [Module.finrank, ← Nat.cast_pow] using h
  have hfinKL : Module.finrank K L = p ^ nL := by
    have h := congrArg Cardinal.toNat hrL
    simpa [Module.finrank, ← Nat.cast_pow] using h
  haveI : Normal F E := h_normalClosure.normal
  have hnc_top : normalClosure F L E = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff (F := F) (K := L) (L := E)).mp h_normalClosure |>.2
  haveI : FiniteDimensional F (normalClosure F L E) := normalClosure.is_finiteDimensional F L E
  let e_nc : normalClosure F L E ≃ₐ[F] E :=
    (IntermediateField.equivOfEq hnc_top).trans IntermediateField.topEquiv
  haveI : FiniteDimensional F E := e_nc.toLinearEquiv.finiteDimensional
  haveI : Algebra.IsSeparable F K := IsGalois.to_isSeparable
  haveI : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  haveI : Algebra.IsSeparable F L := Algebra.IsSeparable.trans F K L
  haveI : ∀ f : L →ₐ[F] E, Algebra.IsSeparable F f.fieldRange :=
    fun f => Algebra.IsSeparable.of_algHom F L (AlgEquiv.ofInjectiveField f).symm.toAlgHom
  haveI : Algebra.IsSeparable F (normalClosure F L E) := by
    rw [normalClosure_def]
    exact IntermediateField.isSeparable_iSup (F := F) (E := E) (t := fun f : L →ₐ[F] E => f.fieldRange)
  haveI : Algebra.IsSeparable F E :=
    Algebra.IsSeparable.of_algHom F (normalClosure F L E) e_nc.symm.toAlgHom
  haveI : IsGalois F E := ⟨⟩
  -- Let K' be the image of K inside E.
  let iK : K →ₐ[F] E := L.val.comp K.val
  let K' : IntermediateField F E := iK.fieldRange
  let eK' : K ≃ₐ[F] K' := AlgEquiv.ofInjectiveField iK
  haveI : IsGalois F K := IsPExtension.toIsGalois (F := F) (E := K) (p := p)
  haveI : IsGalois F K' := IsGalois.of_algEquiv eK'
  haveI : Normal F K' := IsGalois.to_normal
  have hfinFK' : Module.finrank F K' = p ^ nK := by
    rw [← eK'.toLinearEquiv.finrank_eq, hfinFK]
  have hK'_le_L : K' ≤ L := by
    rintro _ ⟨x, rfl⟩
    exact (K.val x).2
  let L_K' : IntermediateField K' E := IntermediateField.extendScalars hK'_le_L
  have hfinFL : Module.finrank F L = p ^ (nK + nL) := by
    rw [← Module.finrank_mul_finrank F K L, hfinFK, hfinKL, pow_add]
  have hfinK'L : Module.finrank K' L_K' = p ^ nL := by
    have hm := Module.finrank_mul_finrank F K' L_K'
    change Module.finrank F K' * Module.finrank K' L_K' = Module.finrank F L at hm
    rw [hfinFK', hfinFL, pow_add] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos nK) hm
  haveI : IsGalois K' L_K' := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [hfinK'L, ← hfinKL, ← IsGalois.card_aut_eq_finrank K L]
    apply Nat.card_congr
    refine
      { toFun := fun σ =>
          { toFun := fun x => ⟨(σ ⟨x.1, x.2⟩).1, (σ ⟨x.1, x.2⟩).2⟩
            invFun := fun x => ⟨(σ.symm ⟨x.1, x.2⟩).1, (σ.symm ⟨x.1, x.2⟩).2⟩
            left_inv := fun x => Subtype.ext (congrArg Subtype.val (σ.left_inv ⟨x.1, x.2⟩))
            right_inv := fun x => Subtype.ext (congrArg Subtype.val (σ.right_inv ⟨x.1, x.2⟩))
            map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (σ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
            map_add' := fun x y => Subtype.ext (congrArg Subtype.val (σ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
            commutes' := fun k => by
              apply Subtype.ext
              exact congrArg Subtype.val (σ.commutes ⟨(K.val k).1, ⟨k, rfl⟩⟩) }
        invFun := fun τ =>
          { toFun := fun x => ⟨(τ ⟨x.1, x.2⟩).1, (τ ⟨x.1, x.2⟩).2⟩
            invFun := fun x => ⟨(τ.symm ⟨x.1, x.2⟩).1, (τ.symm ⟨x.1, x.2⟩).2⟩
            left_inv := fun x => Subtype.ext (congrArg Subtype.val (τ.left_inv ⟨x.1, x.2⟩))
            right_inv := fun x => Subtype.ext (congrArg Subtype.val (τ.right_inv ⟨x.1, x.2⟩))
            map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (τ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
            map_add' := fun x y => Subtype.ext (congrArg Subtype.val (τ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
            commutes' := fun k' => by
              rcases k'.2 with ⟨k, hk⟩
              apply Subtype.ext
              have hτ := congrArg Subtype.val (τ.commutes k)
              have hk' : (⟨(K.val k).1, (K.val k).2⟩ : L) = ⟨k'.1, hK'_le_L k'.2⟩ :=
                Subtype.ext hk
              have hτ' : (τ ⟨k'.1, hK'_le_L k'.2⟩).1 = k'.1 := by
                rw [← hk']
                exact hτ.trans hk
              exact hτ' }
        left_inv := fun σ => by ext x; rfl
        right_inv := fun τ => by ext x; rfl }
  -- Now work in G = Gal(E/F) and H = K'.fixingSubgroup
  let H : Subgroup Gal(E/F) := K'.fixingSubgroup
  haveI : H.Normal := IsGalois.fixingSubgroup_normal_of_isGalois K'
  have hHP : IsPGroup p (Gal(E/F) ⧸ H) := by
    have hfix : fixedField H = K' := IsGalois.fixedField_fixingSubgroup K'
    have hcard : Nat.card (Gal(E/F) ⧸ H) = p ^ nK := by
      rw [Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv,
        IsGalois.card_aut_eq_finrank, hfix, hfinFK']
    exact IsPGroup.of_card hcard
  -- Let N' = L_K'.fixingSubgroup in Gal(E/K')
  haveI : IsGalois K' E := IsGalois.tower_top_of_isGalois F K' E
  haveI : FiniteDimensional K' E := FiniteDimensional.right F K' E
  let N' : Subgroup Gal(E/K') := L_K'.fixingSubgroup
  haveI : N'.Normal := IsGalois.fixingSubgroup_normal_of_isGalois L_K'
  have hcard_N' : Nat.card (Gal(E/K') ⧸ N') = p ^ nL := by
    have hfix : fixedField N' = L_K' := IsGalois.fixedField_fixingSubgroup L_K'
    rw [Nat.card_congr (IsGalois.normalAutEquivQuotient N').toEquiv,
      IsGalois.card_aut_eq_finrank, hfix, hfinK'L]
  -- Pull back N' along fixingSubgroupEquiv K' : H ≃* Gal(E/K')
  have hH_p : IsPGroup p H := by
    intro h_elem
    refine ⟨nL, ?_⟩
    apply Subtype.ext
    ext x
    change ((h_elem.1 ^ (p ^ nL)) : Gal(E/F)) x = x
    have hfix_map : ∀ g : Gal(E/F), L.map g.toAlgHom ≤
        IntermediateField.fixedField (Subgroup.zpowers (h_elem.1 ^ (p ^ nL))) := by
      intro g y hy
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
      rcases hy with ⟨z, hz, rfl⟩
      have hconj_in_H : g⁻¹ * h_elem.1 * g ∈ H :=
        Subgroup.Normal.conj_mem' ‹H.Normal› h_elem.1 h_elem.2 g
      let c_K' : Gal(E/K') := fixingSubgroupEquiv K' ⟨g⁻¹ * h_elem.1 * g, hconj_in_H⟩
      have hc_quot : (QuotientGroup.mk c_K' : Gal(E/K') ⧸ N') ^ (p ^ nL) = 1 := by
        rw [← hcard_N', Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hc_mem_N' : c_K' ^ (p ^ nL) ∈ N' := by
        rw [← QuotientGroup.eq_one_iff]
        exact hc_quot
      have hc_zpow_mem : (c_K' ^ (p ^ nL)) ^ k ∈ N' := Subgroup.zpow_mem N' hc_mem_N' k
      have hfix_z : ((c_K' ^ (p ^ nL)) ^ k) z = z := hc_zpow_mem ⟨z, hz⟩
      have hmap_pow : ((fixingSubgroupEquiv K').symm ((c_K' ^ (p ^ nL)) ^ k)).1 =
          g⁻¹ * ((h_elem.1 ^ (p ^ nL)) ^ k) * g := by
        have h1 : (fixingSubgroupEquiv K').symm ((c_K' ^ (p ^ nL)) ^ k) =
            (⟨g⁻¹ * h_elem.1 * g, hconj_in_H⟩ ^ (p ^ nL)) ^ k := by
          simp [c_K']
        rw [h1, Subgroup.coe_zpow, Subgroup.coe_pow]
        change (((MulAut.conj g⁻¹) h_elem.1) ^ (p ^ nL)) ^ k =
          (MulAut.conj g⁻¹) ((h_elem.1 ^ (p ^ nL)) ^ k)
        rw [← map_pow, ← map_zpow]
      have hfix_z' : (g⁻¹ * ((h_elem.1 ^ (p ^ nL)) ^ k) * g) z = z := by
        rw [← hmap_pow]
        exact hfix_z
      change (((h_elem.1 ^ (p ^ nL)) ^ k : Gal(E/F)) (g z)) = g z
      calc
        (((h_elem.1 ^ (p ^ nL)) ^ k : Gal(E/F)) (g z))
          = (g * (g⁻¹ * ((h_elem.1 ^ (p ^ nL)) ^ k) * g)) z := by
            simp [mul_assoc, AlgEquiv.mul_apply]
        _ = g ((g⁻¹ * ((h_elem.1 ^ (p ^ nL)) ^ k) * g) z) := rfl
        _ = g z := by rw [hfix_z']
    have htop_le : (⊤ : IntermediateField F E) ≤
        IntermediateField.fixedField (Subgroup.zpowers (h_elem.1 ^ (p ^ nL))) := by
      rw [← hnc_top, normalClosure_def'']
      exact iSup_le hfix_map
    have hx_in := htop_le (IntermediateField.mem_top (x := x))
    rw [IntermediateField.mem_fixedField_iff] at hx_in
    exact hx_in (h_elem.1 ^ (p ^ nL)) (Subgroup.mem_zpowers _)
  have hG_p : IsPGroup p Gal(E/F) := by
    intro g
    obtain ⟨j, hj⟩ := hHP (QuotientGroup.mk g)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hj
    obtain ⟨k, hk⟩ := hH_p ⟨g ^ p ^ j, hj⟩
    rw [Subtype.ext_iff, H.coe_pow, Subtype.coe_mk, ← pow_mul, ← pow_add] at hk
    exact ⟨j + k, hk⟩
  obtain ⟨nE, hnE⟩ := (IsPGroup.iff_card (G := Gal(E/F)) (p := p)).mp hG_p
  refine ⟨⟨nE, ?_⟩⟩
  rw [← Module.finrank_eq_rank, ← IsGalois.card_aut_eq_finrank, hnE, Nat.cast_pow]

end Problem16
