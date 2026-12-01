import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

open Subgroup QuotientGroup ConjAct

namespace Problem5

/--
In a finite `p`-group, a maximal normal abelian subgroup equals its centralizer,
so it is maximal among all abelian subgroups.
-/
theorem maximal_abelian_normal_subgroup_of_p_group_is_maximal_abelian_subgroup
    (p : ℕ) (hp : p.Prime) (G : Type) [Group G] [Finite G] (h_pgroup : IsPGroup p G)
    (H : Subgroup G) (h_normal : H.Normal) (h_comm : IsMulCommutative H)
    (h_maximal_normal_abelian :
      ∀ K : Subgroup G, K.Normal → IsMulCommutative K → H ≤ K → H = K) :
    ∀ K : Subgroup G, IsMulCommutative K → H ≤ K → H = K := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := h_comm
  suffices hself : centralizer (H : Set G) = H by
    intro K hK hle
    haveI := hK
    have hKle : K ≤ centralizer (H : Set G) := by
      intro k hk
      rw [mem_centralizer_iff]
      intro h hh
      have hmul : (⟨k, hk⟩ : K) * ⟨h, hle hh⟩ = ⟨h, hle hh⟩ * ⟨k, hk⟩ := mul_comm _ _
      simpa using (congrArg Subtype.val hmul).symm
    rw [hself] at hKle
    exact le_antisymm hle hKle
  have hHle : H ≤ centralizer (H : Set G) := @le_centralizer G _ H h_comm
  have hCnorm : (centralizer (H : Set G)).Normal := by
    refine ⟨fun c hc g => ?_⟩
    rw [mem_centralizer_iff] at hc ⊢
    intro h hh
    have hconj : g⁻¹ * h * g ∈ H := by simpa using h_normal.conj_mem h hh g⁻¹
    have hcomm : (g⁻¹ * h * g) * c = c * (g⁻¹ * h * g) := hc _ hconj
    have hswap : g * (g⁻¹ * h * g) * c = g * c * (g⁻¹ * h * g) := by
      calc
        g * (g⁻¹ * h * g) * c = g * ((g⁻¹ * h * g) * c) := by group
        _ = g * (c * (g⁻¹ * h * g)) := by rw [hcomm]
        _ = g * c * (g⁻¹ * h * g) := by group
    calc
      h * (g * c * g⁻¹) = g * (g⁻¹ * h * g) * c * g⁻¹ := by group
      _ = g * c * (g⁻¹ * h * g) * g⁻¹ := by rw [hswap]
      _ = (g * c * g⁻¹) * h := by group
  by_contra hne
  let Q := G ⧸ H
  have hQ : IsPGroup p Q := h_pgroup.to_quotient H
  let Cq : Subgroup Q := (centralizer (H : Set G)).map (mk' H)
  haveI : Cq.Normal := by
    simpa [Cq] using (map_normal (N := H) (M := centralizer (H : Set G)))
  have hCq : IsPGroup p Cq := hQ.to_subgroup Cq
  have hCqne : Cq ≠ ⊥ := by
    intro hbot
    apply hne
    apply le_antisymm _ hHle
    intro c hc
    have hmem : (mk' H) c ∈ Cq := mem_map.mpr ⟨c, hc, rfl⟩
    rw [hbot, mem_bot] at hmem
    exact (eq_one_iff _).mp hmem
  have hcard : p ∣ Nat.card Cq := by
    rcases hCq.card_eq_or_dvd with h1 | hpdiv
    · exact absurd ((eq_bot_iff_card Cq).2 h1) hCqne
    · exact hpdiv
  have hConj : IsPGroup p (ConjAct Q) := hQ.of_equiv toConjAct
  have hmod := hConj.card_modEq_card_fixedPoints (α := Cq)
  have hfixdvd : p ∣ Nat.card (MulAction.fixedPoints (ConjAct Q) Cq) := by
    rw [Nat.dvd_iff_mod_eq_zero, ← hmod, Nat.mod_eq_zero_of_dvd hcard]
  haveI : Nonempty (MulAction.fixedPoints (ConjAct Q) Cq) := ⟨⟨1, fun g => by simp⟩⟩
  have hcardne : Nat.card (MulAction.fixedPoints (ConjAct Q) Cq) ≠ 1 := by
    intro h1
    exact hp.not_dvd_one (by simpa [h1] using hfixdvd)
  haveI : Nontrivial (MulAction.fixedPoints (ConjAct Q) Cq) :=
    not_subsingleton_iff_nontrivial.mp fun hsub =>
      hcardne ((Nat.card_eq_one_iff_unique).2 ⟨hsub, inferInstance⟩)
  obtain ⟨x, hx1⟩ :=
    exists_ne (⟨1, fun g => by simp⟩ : MulAction.fixedPoints (ConjAct Q) Cq)
  let q : Q := x.1
  have hq1 : q ≠ 1 := by
    intro h
    apply hx1
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hqcent : q ∈ center Q := by
    rw [mem_center_iff]
    intro g
    have hact : toConjAct g • x.1 = x.1 := x.2 (toConjAct g)
    have hconj : g * q * g⁻¹ = q := by
      have hval := congrArg (fun z : Cq => (z : Q)) hact
      simpa [q, Subgroup.val_conj_smul, ConjAct.smul_def, ofConjAct_toConjAct] using hval
    calc
      g * q = g * q * g⁻¹ * g := by group
      _ = q * g := by rw [hconj]
  have hzn : (zpowers q).Normal := by
    refine ⟨fun y hy g => ?_⟩
    rw [mem_zpowers_iff] at hy ⊢
    obtain ⟨k, rfl⟩ := hy
    refine ⟨k, ?_⟩
    have hcom : Commute g q := mem_center_iff.mp hqcent g
    have hcomk := hcom.zpow_right k
    calc
      q ^ k = q ^ k * g * g⁻¹ := by group
      _ = g * q ^ k * g⁻¹ := by rw [← hcomk.eq]
  let M : Subgroup G := (zpowers q).comap (mk' H)
  haveI : M.Normal := hzn.comap (mk' H)
  obtain ⟨c, hcC, hcq⟩ := mem_map.mp (SetLike.coe_mem x.1)
  have hcM : c ∈ M := by
    rw [mem_comap, hcq]
    exact mem_zpowers q
  have hcHnot : c ∉ H := by
    intro hcH
    have h1 : (mk' H) c = 1 := (eq_one_iff _).mpr hcH
    rw [hcq] at h1
    exact hq1 (by simpa [q] using h1)
  have hHM : H ≤ M := by
    intro h hh
    apply mem_comap.mpr
    have : (h : Q) = 1 := (eq_one_iff _).mpr hh
    change (h : Q) ∈ zpowers q
    rw [this]
    exact one_mem _
  haveI : IsMulCommutative M := ⟨⟨fun u v => Subtype.ext <| by
    have hu := mem_zpowers_iff.mp (mem_comap.mp u.property)
    have hv := mem_zpowers_iff.mp (mem_comap.mp v.property)
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    have hiu : (c ^ i) / (u : G) ∈ H := by
      have hiuq : (mk' H) (c ^ i) = (mk' H) (u : G) := by
        rw [map_zpow, hcq]
        simpa [q] using hi
      exact (eq_iff_div_mem).mp hiuq
    have hjv : (c ^ j) / (v : G) ∈ H := by
      have hjvq : (mk' H) (c ^ j) = (mk' H) (v : G) := by
        rw [map_zpow, hcq]
        simpa [q] using hj
      exact (eq_iff_div_mem).mp hjvq
    have hHu : Commute c ((c ^ i) / (u : G)) :=
      ((mem_centralizer_iff.mp hcC) _ hiu).symm
    have hHv : Commute c ((c ^ j) / (v : G)) :=
      ((mem_centralizer_iff.mp hcC) _ hjv).symm
    have hu' : (u : G) = ((c ^ i) / (u : G))⁻¹ * c ^ i := by simp
    have hv' : (v : G) = ((c ^ j) / (v : G))⁻¹ * c ^ j := by simp
    have hciu : Commute (c ^ i) ((c ^ j) / (v : G))⁻¹ :=
      (hHv.inv_right).zpow_left i
    have hciu' : Commute (c ^ j) ((c ^ i) / (u : G))⁻¹ :=
      (hHu.inv_right).zpow_left j
    have hHH : ((c ^ i) / (u : G))⁻¹ * ((c ^ j) / (v : G))⁻¹ =
        ((c ^ j) / (v : G))⁻¹ * ((c ^ i) / (u : G))⁻¹ := by
      haveI := h_comm
      exact congrArg Subtype.val
        (mul_comm (⟨(c ^ i) / (u : G), hiu⟩⁻¹ : H) (⟨(c ^ j) / (v : G), hjv⟩⁻¹ : H))
    change (u : G) * (v : G) = (v : G) * (u : G)
    rw [hu', hv']
    calc
      ((c ^ i) / u)⁻¹ * c ^ i * (((c ^ j) / v)⁻¹ * c ^ j)
          = ((c ^ i) / u)⁻¹ * (c ^ i * ((c ^ j) / v)⁻¹) * c ^ j := by group
      _ = ((c ^ i) / u)⁻¹ * (((c ^ j) / v)⁻¹ * c ^ i) * c ^ j := by rw [hciu.eq]
      _ = ((c ^ i) / u)⁻¹ * ((c ^ j) / v)⁻¹ * (c ^ i * c ^ j) := by group
      _ = ((c ^ j) / v)⁻¹ * ((c ^ i) / u)⁻¹ * (c ^ j * c ^ i) := by
        rw [hHH]
        have hpow : c ^ i * c ^ j = c ^ j * c ^ i := ((Commute.refl c).zpow_zpow i j).eq
        rw [hpow]
      _ = ((c ^ j) / v)⁻¹ * (((c ^ i) / u)⁻¹ * c ^ j) * c ^ i := by group
      _ = ((c ^ j) / v)⁻¹ * (c ^ j * ((c ^ i) / u)⁻¹) * c ^ i := by rw [hciu'.eq]
      _ = ((c ^ j) / v)⁻¹ * c ^ j * (((c ^ i) / u)⁻¹ * c ^ i) := by group
  ⟩⟩
  have hneM : H ≠ M := by
    intro hEq
    exact hcHnot (hEq ▸ hcM)
  exact hneM (h_maximal_normal_abelian M inferInstance inferInstance hHM)

end Problem5
