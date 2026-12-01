import Mathlib.GroupTheory.Sylow

namespace Problem9

open Sylow

lemma lt_normalizer_of_isPGroup {H : Type} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]
    (hH : IsPGroup p H) {K : Subgroup H} (hK : K ≠ ⊤) : K < K.normalizer := by
  have hindex : ∃ n, K.index = p ^ n := hH.index K
  have hdiv : p ∣ Nat.card (H ⧸ K) := by
    obtain ⟨n, hn⟩ := hindex
    have hpos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      have : K.index = 1 := by simpa [hn0] using hn
      exact hK (Subgroup.index_eq_one.mp this)
    have : p ∣ K.index := by
      rw [hn]
      exact dvd_pow_self p (Nat.ne_of_gt hpos)
    simpa [Subgroup.index_eq_card] using this
  have hcong := (hH.to_subgroup K).card_modEq_card_fixedPoints (H ⧸ K)
  have hfix : p ∣ Nat.card (MulAction.fixedPoints K (H ⧸ K)) :=
    (Nat.modEq_zero_iff_dvd.mp (hcong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
  have hone : QuotientGroup.mk (1 : H) ∈ MulAction.fixedPoints K (H ⧸ K) := by
    rw [mem_fixedPoints_mul_left_cosets_iff_mem_normalizer]
    exact one_mem _
  have hbig : 1 < Nat.card (MulAction.fixedPoints K (H ⧸ K)) := by
    have hp : 1 < p := Nat.Prime.one_lt Fact.out
    have hpos : 0 < Nat.card (MulAction.fixedPoints K (H ⧸ K)) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨QuotientGroup.mk (1 : H), hone⟩⟩, inferInstance⟩
    exact lt_of_lt_of_le hp (Nat.le_of_dvd hpos hfix)
  obtain ⟨y, hy⟩ : ∃ y : MulAction.fixedPoints K (H ⧸ K),
      y ≠ ⟨QuotientGroup.mk (1 : H), hone⟩ := by
    have : Nontrivial (MulAction.fixedPoints K (H ⧸ K)) :=
      Finite.one_lt_card_iff_nontrivial.mp hbig
    exact exists_ne _
  obtain ⟨x, hxq⟩ := QuotientGroup.mk_surjective (y : H ⧸ K)
  have hxN : x ∈ K.normalizer :=
    (mem_fixedPoints_mul_left_cosets_iff_mem_normalizer).mp (hxq ▸ y.2)
  have hxK : x ∉ K := by
    intro hx
    apply hy
    ext
    change (y : H ⧸ K) = QuotientGroup.mk (1 : H)
    rw [← hxq]
    exact (QuotientGroup.eq).mpr (by simpa using hx)
  refine lt_of_le_of_ne K.le_normalizer ?_
  intro hEq
  exact hxK (hEq ▸ hxN)

/--
Let $G$ be a finite group and let $\mathrm{Syl}_p(G)$ denote its set of Sylow $p$-subgroups.
Suppose that $S$ and $T$ are distinct members of
$\mathrm{Syl}_p(G)$ chosen so that $\#(S \cap T)$ is maximal
among all such intersections. Prove that the normalizer $N_G(S \cap  T)$ does not admit normal
Sylow $p$-subgroup.
-/
theorem sylow_subgroup_not_normal_of_maximal_intersection (G : Type) [Finite G] [Group G]
    (p : ℕ) [Fact (Nat.Prime p)] (S T : Sylow p G) (h_ne : S ≠ T)
    (h_maximal : ∀ (S' T' : Sylow p G), S' ≠ T' →
    ((S' : Set G) ⊓ T').ncard ≤ ((S : Set G) ⊓ T).ncard) :
    ∀ (P : Sylow p ((S : Subgroup G) ⊓ T).normalizer), ¬ P.Normal := by
  intro P hPn
  let D : Subgroup G := (S : Subgroup G) ⊓ T
  let N : Subgroup G := D.normalizer
  have hcardST : Nat.card (S : Subgroup G) = Nat.card (T : Subgroup G) := by
    rw [card_eq_multiplicity, card_eq_multiplicity]
  have hDS : D.subgroupOf (S : Subgroup G) ≠ ⊤ := by
    intro htop
    have hle : (S : Subgroup G) ≤ T := by
      intro x hx
      have : (⟨x, hx⟩ : S) ∈ D.subgroupOf (S : Subgroup G) := by simp [htop]
      exact (Subgroup.mem_subgroupOf.mp this).2
    have hcardEq : Nat.card ((S : Subgroup G).subgroupOf T) = Nat.card (T : Subgroup G) := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcardST]
    have hge : (T : Subgroup G) ≤ S :=
      (Subgroup.subgroupOf_eq_top).mp ((Subgroup.card_eq_iff_eq_top
        (H := (S : Subgroup G).subgroupOf T)).mp hcardEq)
    exact h_ne (Sylow.ext (le_antisymm hle hge))
  have hDT : D.subgroupOf (T : Subgroup G) ≠ ⊤ := by
    intro htop
    have hle : (T : Subgroup G) ≤ S := by
      intro x hx
      have : (⟨x, hx⟩ : T) ∈ D.subgroupOf (T : Subgroup G) := by simp [htop]
      exact (Subgroup.mem_subgroupOf.mp this).1
    have hcardEq : Nat.card ((T : Subgroup G).subgroupOf S) = Nat.card (S : Subgroup G) := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcardST.symm]
    have hge : (S : Subgroup G) ≤ T :=
      (Subgroup.subgroupOf_eq_top).mp ((Subgroup.card_eq_iff_eq_top
        (H := (T : Subgroup G).subgroupOf S)).mp hcardEq)
    exact h_ne (Sylow.ext (le_antisymm hge hle))
  have hSN : D.subgroupOf (S : Subgroup G) < N.subgroupOf (S : Subgroup G) := by
    have hlt := lt_normalizer_of_isPGroup S.isPGroup' hDS
    exact (Subgroup.subgroupOf_normalizer_eq
      (show D ≤ (S : Subgroup G) from inf_le_left)).symm ▸ hlt
  have hTN : D.subgroupOf (T : Subgroup G) < N.subgroupOf (T : Subgroup G) := by
    have hlt := lt_normalizer_of_isPGroup T.isPGroup' hDT
    exact (Subgroup.subgroupOf_normalizer_eq
      (show D ≤ (T : Subgroup G) from inf_le_right)).symm ▸ hlt
  have extra {A : Sylow p G}
      (hlt : D.subgroupOf (A : Subgroup G) < N.subgroupOf (A : Subgroup G)) :
      ∃ g : G, g ∈ A ∧ g ∈ N ∧ g ∉ D := by
    have hex : ∃ g : A, g ∈ N.subgroupOf (A : Subgroup G) ∧ g ∉ D.subgroupOf (A : Subgroup G) := by
      by_contra h
      push_neg at h
      apply ne_of_gt hlt
      exact le_antisymm (fun g hg => h g hg) (by
        intro g hg
        exact Subgroup.mem_subgroupOf.mpr (D.le_normalizer (Subgroup.mem_subgroupOf.mp hg)))
    obtain ⟨g, hgN, hgD⟩ := hex
    exact ⟨g.1, g.2, Subgroup.mem_subgroupOf.mp hgN,
      fun hd => hgD (Subgroup.mem_subgroupOf.mpr hd)⟩
  obtain ⟨s, hsS, hsN, hsD⟩ := extra hSN
  obtain ⟨t, htT, htN, htD⟩ := extra hTN
  haveI : Finite (Sylow p G) :=
    Finite.of_injective (fun Q : Sylow p G => (Q : Subgroup G)) (fun _ _ h => Sylow.ext h)
  haveI : Finite (Sylow p ↥N) := inferInstance
  letI := unique_of_normal P hPn
  let M : Subgroup G := (P : Subgroup ↥N).map N.subtype
  have contained (A : Sylow p G) : (A : Subgroup G) ⊓ N ≤ M := by
    let Q : Subgroup ↥N := ((A : Subgroup G) ⊓ N).subgroupOf N
    have hQ : IsPGroup p Q := by
      intro g
      have hgA : (g : G) ∈ A := by
        have hgQ : (g : ↥N) ∈ Q := g.2
        exact (Subgroup.mem_subgroupOf.mp hgQ).1
      obtain ⟨k, hk⟩ := A.isPGroup' ⟨(g : G), hgA⟩
      exact ⟨k, Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : G)) hk))⟩
    obtain ⟨R, hR⟩ := hQ.exists_le_sylow
    have hReq : R = P := Subsingleton.elim R P
    rw [hReq] at hR
    intro x hx
    have hxN : x ∈ N := hx.2
    have hxQ : (⟨x, hxN⟩ : ↥N) ∈ Q := by simpa [Subgroup.mem_subgroupOf] using hx
    exact ⟨⟨x, hxN⟩, hR hxQ, rfl⟩
  have hSM : (S : Subgroup G) ⊓ N ≤ M := contained S
  have hTM : (T : Subgroup G) ⊓ N ≤ M := contained T
  have hPgroup : IsPGroup p M := P.isPGroup'.map N.subtype
  obtain ⟨Sstar, hSstar⟩ := hPgroup.exists_le_sylow
  by_cases hstar : Sstar = S
  · apply htD
    have htM : t ∈ M := hTM ⟨htT, htN⟩
    have htS : t ∈ (S : Subgroup G) := by
      have : t ∈ (Sstar : Subgroup G) := hSstar htM
      simpa [hstar] using this
    exact ⟨htS, htT⟩
  · have hss : (D : Set G) ⊂ (Sstar : Set G) ⊓ (S : Set G) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · exact ⟨hSstar (hSM ⟨hx.1, D.le_normalizer hx⟩), hx.1⟩
      · intro hsub
        exact hsD (hsub ⟨hSstar (hSM ⟨hsS, hsN⟩), hsS⟩)
    have hltn : ((S : Set G) ⊓ T).ncard < ((Sstar : Set G) ⊓ S).ncard := by
      simpa [D, Set.inter_comm] using Set.ncard_lt_ncard hss (Set.toFinite _)
    exact not_lt_of_ge (h_maximal Sstar S hstar) hltn

end Problem9
