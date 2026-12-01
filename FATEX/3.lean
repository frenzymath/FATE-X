import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Problem3

open Classical Subgroup QuotientGroup

lemma exists_common_of_finite (G : Type) [Group G] [Finite G] (H : Subgroup G) :
    ∃ S : Set G, IsComplement S H ∧ IsComplement H S := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let L := G ⧸ H
  let R := Quotient (rightRel H)
  haveI : Fintype L := Fintype.ofFinite L
  haveI : Fintype R := Fintype.ofFinite R
  haveI : DecidableEq L := Classical.decEq L
  haveI : DecidableEq R := Classical.decEq R
  let t : L → Finset R := fun q =>
    Finset.univ.filter fun r => ∃ g : G, (g : L) = q ∧ Quotient.mk (rightRel H) g = r
  have hall : ∀ s : Finset L, s.card ≤ (s.biUnion t).card := by
    intro s
    let fiberL : L → Finset G := fun q => Finset.univ.filter fun g => (g : L) = q
    let fiberR : R → Finset G := fun r => Finset.univ.filter fun g => Quotient.mk (rightRel H) g = r
    have hcardL (q : L) : (fiberL q).card = Fintype.card H := by
      let e : H ≃ {g : G // (g : L) = q} := {
        toFun := fun h => ⟨q.out * h.1, by simp [q.out_eq']⟩
        invFun := fun g => ⟨q.out⁻¹ * g.1, by
          have h1 : (q.out : L) = q := q.out_eq'
          have h2 : (g.1 : L) = q := g.2
          exact QuotientGroup.eq.mp (h1.trans h2.symm)⟩
        left_inv := fun h => by ext; simp
        right_inv := fun g => by ext; simp }
      rw [← Fintype.card_of_subtype (p := fun g : G => (g : L) = q) (fiberL q)
        (fun g => by simp [fiberL, Finset.mem_filter])]
      exact Fintype.card_congr e.symm
    have hdisL : (s : Set L).PairwiseDisjoint fiberL := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_iff_ne.mpr ?_
      intro a ha b hb hab
      have ha' : (a : L) = q₁ := by simpa [fiberL] using ha
      have hb' : (b : L) = q₂ := by simpa [fiberL] using hb
      exact hne (ha'.symm.trans (hab ▸ hb'))
    have hunion : (s.biUnion fiberL).card = s.card * Fintype.card H := by
      rw [Finset.card_biUnion hdisL, Finset.sum_congr rfl (fun q _ => hcardL q),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub : s.biUnion fiberL ⊆ (s.biUnion t).biUnion fiberR := by
      intro g hg
      obtain ⟨q, hq, hgq⟩ := Finset.mem_biUnion.mp hg
      have hgcos : (g : L) = q := by simpa [fiberL] using hgq
      let r : R := Quotient.mk (rightRel H) g
      refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨g, hgcos, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, rfl⟩
    have hdisR : ((s.biUnion t : Finset R) : Set R).PairwiseDisjoint fiberR := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_iff_ne.mpr ?_
      intro a ha b hb hab
      have ha' : Quotient.mk (rightRel H) a = r₁ := by simpa [fiberR] using ha
      have hb' : Quotient.mk (rightRel H) b = r₂ := by simpa [fiberR] using hb
      exact hne (ha'.symm.trans (hab ▸ hb'))
    have hcardR (r : R) : (fiberR r).card = Fintype.card H := by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep r
      let e : H ≃ {g : G // Quotient.mk (rightRel H) g = Quotient.mk (rightRel H) a} := {
        toFun := fun h => ⟨(h : G) * a, by
          show Quotient.mk (rightRel H) ((h : G) * a) = Quotient.mk (rightRel H) a
          rw [Quotient.eq'', rightRel_apply]
          simp⟩
        invFun := fun g => ⟨g.1 * a⁻¹, by
          have hmem : a * g.1⁻¹ ∈ H := rightRel_apply.mp ((Quotient.eq'').mp g.2)
          have : g.1 * a⁻¹ = (a * g.1⁻¹)⁻¹ := by simp [mul_inv_rev]
          rw [this]
          exact inv_mem hmem⟩
        left_inv := fun h => by ext; simp
        right_inv := fun g => by ext; simp }
      rw [← Fintype.card_of_subtype
        (p := fun g : G => Quotient.mk (rightRel H) g = Quotient.mk (rightRel H) a)
        (fiberR (Quotient.mk (rightRel H) a)) (fun g => by simp [fiberR, Finset.mem_filter])]
      exact Fintype.card_congr e.symm
    have hright : ((s.biUnion t).biUnion fiberR).card =
        (s.biUnion t).card * Fintype.card H := by
      rw [Finset.card_biUnion hdisR, Finset.sum_congr rfl (fun r _ => hcardR r),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hineq := Finset.card_le_card hsub
    rw [hunion, hright] at hineq
    exact Nat.le_of_mul_le_mul_right hineq Fintype.card_pos
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let spec (q : L) : ∃ g : G, (g : L) = q ∧ Quotient.mk (rightRel H) g = f q := by
    have htq := hmem q
    simpa [t, Finset.mem_filter] using htq
  let g : L → G := fun q => Classical.choose (spec q)
  have hgL : ∀ q, (g q : L) = q := fun q => (Classical.choose_spec (spec q)).1
  have hgR : ∀ q, Quotient.mk (rightRel H) (g q) = f q := fun q => (Classical.choose_spec (spec q)).2
  have hleft : IsComplement (Set.range g) H := isComplement_range_left hgL
  have hcardLR : Fintype.card L = Fintype.card R := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (quotientRightRelEquivQuotientLeftRel H)).symm
  have e : L ≃ R := Fintype.equivOfCardEq hcardLR
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv e).mp hf
  let gR : R → G := fun r => g (Function.invFun f r)
  have hgReq : ∀ r, Quotient.mk (rightRel H) (gR r) = r := by
    intro r
    have hmk := hgR (Function.invFun f r)
    rwa [Function.rightInverse_invFun hsurj r] at hmk
  have hright : IsComplement H (Set.range gR) := isComplement_range_right hgReq
  have hrange : Set.range gR = Set.range g := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨Function.invFun f r, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨f q, by simp [gR, Function.leftInverse_invFun hf q]⟩
  exact ⟨Set.range g, hleft, by rwa [hrange] at hright⟩

/--
Let $H$ be a subgroup of finite index of a group $G$. Show that there exists a subset $S$ of $G$,
such that $S$ is both a set of representatives of the left and the right cosets of $H$ in $G$.
-/
theorem exists_leftCoset_rightCoset_representative
    (G : Type) [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ S : Set G, Subgroup.IsComplement S H ∧ Subgroup.IsComplement H S := by
  classical
  let C := H.normalCore
  have hC : C ≤ H := H.normalCore_le
  have hker : C = (MulAction.toPermHom G (G ⧸ H)).ker := H.normalCore_eq_ker
  haveI : Finite (G ⧸ C) := by
    rw [hker]
    exact Finite.of_equiv _
      (QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G (G ⧸ H))).symm.toEquiv
  let π := QuotientGroup.mk' C
  let Q := G ⧸ C
  haveI : Finite Q := inferInstance
  let H' : Subgroup Q := H.map π
  have hcomap : H'.comap π = H :=
    Subgroup.comap_map_eq_self (by simpa [π, QuotientGroup.ker_mk'] using hC)
  obtain ⟨S', hL, hR⟩ := exists_common_of_finite Q H'
  let S : Set G := Quotient.out '' S'
  have hmemS {g : G} : g ∈ S ↔ π g ∈ S' ∧ g = Quotient.out (π g) := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hπ : π (Quotient.out q) = q := Quotient.out_eq' q
      exact ⟨hπ.symm ▸ hq, (congrArg Quotient.out hπ).symm⟩
    · rintro ⟨hq, hg⟩
      exact ⟨π g, hq, hg.symm⟩
  refine ⟨S, ?_, ?_⟩
  · rw [isComplement_subgroup_right_iff_existsUnique_quotientGroupMk]
    intro q
    obtain ⟨g0, hg0⟩ := QuotientGroup.mk_surjective q
    have hLq := (isComplement_subgroup_right_iff_existsUnique_quotientGroupMk.mp hL)
      (QuotientGroup.mk (π g0))
    obtain ⟨s', hs', honly⟩ := hLq
    let s : G := Quotient.out s'.1
    have hsS : s ∈ S := ⟨s'.1, s'.2, rfl⟩
    have hsH : (s : G ⧸ H) = q := by
      have hsame : (π s)⁻¹ * π g0 ∈ H' := by
        have hπs : π s = s'.1 := s'.1.out_eq'
        exact QuotientGroup.eq.mp (hπs.symm ▸ hs')
      have hpre : s⁻¹ * g0 ∈ H := hcomap ▸ Subgroup.mem_comap.mpr hsame
      rw [← hg0]
      exact QuotientGroup.eq.mpr hpre
    refine ⟨⟨s, hsS⟩, hsH, ?_⟩
    intro t ht
    apply Subtype.ext
    have htS' : π t.1 ∈ S' := (hmemS.mp t.2).1
    have htq : QuotientGroup.mk (s := H') (π t.1) = QuotientGroup.mk (π g0) := by
      apply QuotientGroup.eq.mpr
      exact Subgroup.mem_comap.mp (hcomap.symm ▸ QuotientGroup.eq.mp (ht.trans hg0.symm))
    have : π t.1 = s'.1 := by
      have := honly ⟨π t.1, htS'⟩ htq
      exact congrArg Subtype.val this
    have hout : t.1 = Quotient.out (π t.1) := (hmemS.mp t.2).2
    rw [hout, this]
  · rw [isComplement_subgroup_left_iff_existsUnique_quotientMk'']
    intro q
    obtain ⟨g0, hg0⟩ := Quotient.exists_rep q
    have hRq := (isComplement_subgroup_left_iff_existsUnique_quotientMk''.mp hR)
      (Quotient.mk (rightRel H') (π g0))
    obtain ⟨s', hs', honly⟩ := hRq
    let s : G := Quotient.out s'.1
    have hsS : s ∈ S := ⟨s'.1, s'.2, rfl⟩
    have hsH : Quotient.mk (rightRel H) s = q := by
      have hsame : rightRel H' (π s) (π g0) := by
        have hπs : π s = s'.1 := s'.1.out_eq'
        exact hπs.symm ▸ (Quotient.eq'').mp hs'
      have hmem : π g0 * (π s)⁻¹ ∈ H' := rightRel_apply.mp hsame
      have hpre : g0 * s⁻¹ ∈ H := hcomap ▸ Subgroup.mem_comap.mpr hmem
      have : rightRel H s g0 := by
        rw [rightRel_apply]
        simpa using hpre
      rw [← hg0]
      exact (Quotient.eq'').mpr this
    refine ⟨⟨s, hsS⟩, hsH, ?_⟩
    intro t ht
    apply Subtype.ext
    have htS' : π t.1 ∈ S' := (hmemS.mp t.2).1
    have htq : Quotient.mk (rightRel H') (π t.1) = Quotient.mk (rightRel H') (π g0) := by
      apply (Quotient.eq'').mpr
      rw [rightRel_apply]
      have hrel : g0 * t.1⁻¹ ∈ H := by
        have hrel0 : rightRel H t.1 g0 := (Quotient.eq'').mp (ht.trans hg0.symm)
        rw [rightRel_apply] at hrel0
        exact hrel0
      have hπ : π (g0 * t.1⁻¹) ∈ H' := Subgroup.mem_comap.mp (hcomap.symm ▸ hrel)
      simpa [map_mul, map_inv] using hπ
    have : π t.1 = s'.1 := by
      have := honly ⟨π t.1, htS'⟩ htq
      exact congrArg Subtype.val this
    rw [(hmemS.mp t.2).2, this]

end Problem3
