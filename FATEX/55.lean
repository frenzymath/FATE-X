import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Set

open Finsupp LinearMap Module

namespace Problem55

/--
A module \( M \) over a ring \( R \) is \textit{stably free} if there exists a free finitely
generated module \( F \) over \( R \) such that
\[
M \oplus F
\]
is a free module.
-/
def IsStablyFree (R : Type) (M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N),
    Module.Finite R N ∧ Module.Free R N ∧ Module.Free R (M × N)

def natEquivFinSumNat (n : ℕ) : ℕ ≃ Fin n ⊕ ℕ where
  toFun k := if h : k < n then Sum.inl ⟨k, h⟩ else Sum.inr (k - n)
  invFun
    | Sum.inl i => i
    | Sum.inr k => k + n
  left_inv k := by
    by_cases h : k < n
    · simp [h]
    · have hk : n ≤ k := Nat.le_of_not_lt h
      simp [h, Nat.sub_add_cancel hk]
  right_inv
    | Sum.inl i => by
        have hi : (i : ℕ) < n := i.isLt
        simp [hi]
    | Sum.inr k => by
        have hk : ¬ k + n < n := by omega
        simp [hk]

/-- An infinite free module absorbs a finite free module on the left. -/
lemma finsupp_absorb_finite (R ι κ : Type) [CommRing R] [Infinite ι] [Fintype κ] :
    Nonempty ((ι →₀ R) ≃ₗ[R] (κ →₀ R) × (ι →₀ R)) := by
  classical
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let n := Fintype.card κ
  let eκ : κ ≃ Fin n := Fintype.equivFin κ
  let eShift : ℕ ≃ Fin n ⊕ ℕ := natEquivFinSumNat n
  let rangeSet : Set ι := Set.range emb
  let eRange : ℕ ≃ rangeSet := Equiv.ofInjective emb emb.injective
  let eSplit : rangeSet ⊕ ↑(rangeSetᶜ) ≃ ι := Equiv.Set.sumCompl rangeSet
  let eι : ι ≃ ℕ ⊕ ↑(rangeSetᶜ) :=
    eSplit.symm.trans (eRange.sumCongr (Equiv.refl ↑(rangeSetᶜ))).symm
  let eAbs : ι ≃ Fin n ⊕ ι :=
    eι.trans <|
      (eShift.sumCongr (Equiv.refl ↑(rangeSetᶜ))).trans <|
        (Equiv.sumAssoc (Fin n) ℕ ↑(rangeSetᶜ)).trans <|
          (Equiv.refl (Fin n)).sumCongr eι.symm
  have eF : (ι →₀ R) ≃ₗ[R] (Fin n ⊕ ι →₀ R) := Finsupp.domLCongr eAbs
  have eProd : (Fin n ⊕ ι →₀ R) ≃ₗ[R] (Fin n →₀ R) × (ι →₀ R) :=
    Finsupp.sumFinsuppLEquivProdFinsupp R
  have eκF : (κ →₀ R) ≃ₗ[R] (Fin n →₀ R) := Finsupp.domLCongr eκ
  exact ⟨eF.trans eProd |>.trans (eκF.prodCongr (LinearEquiv.refl R (ι →₀ R))).symm⟩

lemma free_of_stablyFree_of_not_finite (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (hM : ¬ Module.Finite R M) (h : IsStablyFree R M) : Module.Free R M := by
  classical
  obtain ⟨N, _, _, hNfin, hNfree, hMNfree⟩ := h
  let κ := Module.Free.ChooseBasisIndex R N
  let ι := Module.Free.ChooseBasisIndex R (M × N)
  haveI : Fintype κ := Module.Free.ChooseBasisIndex.fintype R N
  haveI : Module.Free R N := hNfree
  haveI : Module.Free R (M × N) := hMNfree
  let bN := Module.Free.chooseBasis R N
  let b := Module.Free.chooseBasis R (M × N)
  have hι : Infinite ι := by
    by_contra hfin
    haveI : Finite ι := not_infinite_iff_finite.mp hfin
    haveI : Module.Finite R (M × N) := Module.Finite.of_basis b
    haveI : Module.Finite R M :=
      Module.Finite.of_surjective (LinearMap.fst R M N) (fun m => ⟨(m, 0), rfl⟩)
    exact hM this
  let e : (M × N) ≃ₗ[R] (ι →₀ R) := b.repr
  let supp : Finset ι :=
    (Finset.univ : Finset κ).biUnion fun i => (e (LinearMap.inr R M N (bN i))).support
  let s : Set ι := supp
  let FS : Submodule R (ι →₀ R) := Finsupp.supported R R s
  let FC : Submodule R (ι →₀ R) := Finsupp.supported R R sᶜ
  let NM : Submodule R (ι →₀ R) := LinearMap.range (e.toLinearMap ∘ₗ LinearMap.inr R M N)
  let MM : Submodule R (ι →₀ R) := LinearMap.range (e.toLinearMap ∘ₗ LinearMap.inl R M N)
  have hgen : ∀ i : κ, e (LinearMap.inr R M N (bN i)) ∈ FS := by
    intro i
    rw [Finsupp.mem_supported]
    exact Finset.subset_biUnion_of_mem (s := (Finset.univ : Finset κ))
      (fun i => (e (LinearMap.inr R M N (bN i))).support) (Finset.mem_univ i)
  have hNle : NM ≤ FS := by
    rintro _ ⟨n, rfl⟩
    have hsum :
        (e.toLinearMap ∘ₗ LinearMap.inr R M N)
            (Finsupp.sum (bN.repr n) fun i c => c • bN i) =
          Finsupp.sum (bN.repr n) fun i c => c • e (LinearMap.inr R M N (bN i)) := by
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hrepr :
        Finsupp.sum (bN.repr n) (fun i c => c • bN i) = n := by
      rw [← Finsupp.linearCombination_apply, bN.linearCombination_repr]
    rw [hrepr] at hsum
    change (e.toLinearMap ∘ₗ LinearMap.inr R M N) n ∈ FS
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgen i)
  have hCompl : IsCompl NM MM := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxN hxM
      obtain ⟨n, hn⟩ := hxN
      obtain ⟨m, hm⟩ := hxM
      have hmn : LinearMap.inl R M N m = LinearMap.inr R M N n :=
        e.injective (hm.trans hn.symm)
      simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.ext_iff] at hmn
      obtain ⟨-, hn0⟩ := hmn
      rw [← hn, hn0.symm]
      simp
    · rw [codisjoint_iff_le_sup]
      intro x _
      obtain ⟨mn, rfl⟩ := e.surjective x
      refine Submodule.mem_sup.mpr
        ⟨e (LinearMap.inr R M N mn.2), ⟨mn.2, rfl⟩,
         e (LinearMap.inl R M N mn.1), ⟨mn.1, rfl⟩, ?_⟩
      rw [add_comm, ← map_add]
      congr
      ext <;> simp [LinearMap.inl_apply, LinearMap.inr_apply]
  have hsplit : IsCompl FS FC := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxs hxc
      rw [Finsupp.mem_supported'] at hxs hxc
      ext i
      by_cases hi : i ∈ s
      · exact hxc i (by simpa using hi)
      · exact hxs i hi
    · rw [codisjoint_iff_le_sup]
      intro x _
      have hdecomp := (Finsupp.filter_pos_add_filter_neg x (· ∈ s)).symm
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [Finsupp.mem_supported']
        intro i hi
        simp [hi]
      · rw [Finsupp.mem_supported']
        intro i hi
        have hin : i ∈ s := by simpa using hi
        simp [hin]
  haveI : Infinite ι := hι
  haveI : Infinite (↑sᶜ) := by
    rw [Set.infinite_coe_iff]
    exact (Finset.finite_toSet supp).infinite_compl
  let P : Submodule R FS := (FS ⊓ MM).comap FS.subtype
  let Q : Submodule R FS := NM.comap FS.subtype
  have hPQ : IsCompl P Q := by
    constructor
    · rw [Submodule.disjoint_def]
      intro y hyP hyQ
      apply Subtype.ext
      have hyMM : (y : ι →₀ R) ∈ MM :=
        (Submodule.mem_inf.mp (Submodule.mem_comap.mp hyP)).2
      have hyNM : (y : ι →₀ R) ∈ NM := Submodule.mem_comap.mp hyQ
      simpa using hCompl.disjoint.le_bot (show (y : ι →₀ R) ∈ NM ⊓ MM from ⟨hyNM, hyMM⟩)
    · rw [codisjoint_iff_le_sup]
      intro y _
      have hyTop : (y : ι →₀ R) ∈ NM ⊔ MM := by
        rw [hCompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨b, hbNM, a, haMM, hab⟩ := Submodule.mem_sup.mp hyTop
      have hbFS : b ∈ FS := hNle hbNM
      have haFS : a ∈ FS := by
        have ha : a = (y : ι →₀ R) - b := by
          rw [← hab, add_comm, add_sub_cancel_right]
        rw [ha]
        exact Submodule.sub_mem _ y.property hbFS
      refine Submodule.mem_sup.mpr
        ⟨⟨a, haFS⟩, (Submodule.mem_inf.mpr ⟨haFS, haMM⟩), ⟨b, hbFS⟩, hbNM, ?_⟩
      apply Subtype.ext
      rw [add_comm]
      exact hab
  let eFS := Submodule.prodEquivOfIsCompl P Q hPQ
  let eQ : Q ≃ₗ[R] NM := Submodule.comapSubtypeEquivOfLe hNle
  let eNM : NM ≃ₗ[R] N :=
    (LinearEquiv.ofInjective (e.toLinearMap ∘ₗ LinearMap.inr R M N)
      (e.injective.comp LinearMap.inr_injective)).symm
  let eκ : N ≃ₗ[R] (κ →₀ R) := bN.repr
  have hle : FS ⊓ MM ≤ FS := fun x hx => (Submodule.mem_inf.mp hx).1
  let eP := Submodule.comapSubtypeEquivOfLe hle
  let U : Submodule R (ι →₀ R) := (FS ⊓ MM) ⊔ FC
  have hU : IsCompl NM U := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxN hxU
      obtain ⟨a, ha, c, hc, hxc⟩ := Submodule.mem_sup.mp hxU
      have hc0 : c = 0 := by
        have hcFS : c ∈ FS := by
          have hc' : c = x - a := by rw [← hxc, add_sub_cancel_left]
          rw [hc']
          exact Submodule.sub_mem _ (hNle hxN) ha.1
        exact hsplit.disjoint.le_bot ⟨hcFS, hc⟩
      rw [hc0, add_zero] at hxc
      exact hCompl.disjoint.le_bot ⟨hxN, hxc ▸ ha.2⟩
    · rw [codisjoint_iff_le_sup]
      intro x _
      have hxFS : x ∈ FS ⊔ FC := by
        rw [hsplit.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨fs, hfs, fc, hfc, hx⟩ := Submodule.mem_sup.mp hxFS
      have hfsNM : fs ∈ NM ⊔ MM := by
        rw [hCompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨b, hbNM, a, haMM, hab⟩ := Submodule.mem_sup.mp hfsNM
      have haFS : a ∈ FS := by
        have ha : a = fs - b := by rw [← hab, add_comm, add_sub_cancel_right]
        rw [ha]
        exact Submodule.sub_mem _ hfs (hNle hbNM)
      refine Submodule.mem_sup.mpr ⟨b, hbNM, a + fc, ?_, ?_⟩
      · exact Submodule.mem_sup.mpr ⟨a, ⟨haFS, haMM⟩, fc, hfc, rfl⟩
      · rw [← hx, ← hab]
        abel
  let eMM : MM ≃ₗ[R] U :=
    (Submodule.quotientEquivOfIsCompl NM MM hCompl).symm.trans
      (Submodule.quotientEquivOfIsCompl NM U hU)
  let PU : Submodule R U := (FS ⊓ MM).comap U.subtype
  let CU : Submodule R U := FC.comap U.subtype
  have hPC : IsCompl PU CU := by
    constructor
    · rw [Submodule.disjoint_def]
      intro y hyP hyC
      apply Subtype.ext
      have hyMM : (y : ι →₀ R) ∈ FS ⊓ MM := Submodule.mem_comap.mp hyP
      have hyC : (y : ι →₀ R) ∈ FC := Submodule.mem_comap.mp hyC
      exact hsplit.disjoint.le_bot ⟨hyMM.1, hyC⟩
    · rw [codisjoint_iff_le_sup]
      intro y _
      obtain ⟨a, ha, c, hc, hab⟩ := Submodule.mem_sup.mp y.property
      refine Submodule.mem_sup.mpr
        ⟨⟨a, (le_sup_left : FS ⊓ MM ≤ U) ha⟩, ha, ⟨c, (le_sup_right : FC ≤ U) hc⟩, hc,
          Subtype.ext hab⟩
  let eU := Submodule.prodEquivOfIsCompl PU CU hPC
  let ePU := Submodule.comapSubtypeEquivOfLe (le_sup_left : FS ⊓ MM ≤ U)
  let eCU := Submodule.comapSubtypeEquivOfLe (le_sup_right : FC ≤ U)
  let eM : M ≃ₗ[R] MM :=
    LinearEquiv.ofInjective (e.toLinearMap ∘ₗ LinearMap.inl R M N)
      (e.injective.comp LinearMap.inl_injective)
  obtain ⟨eAbs⟩ := finsupp_absorb_finite R (↑sᶜ) κ
  let eSplit : (s ⊕ ↑sᶜ) ≃ ι := Equiv.Set.sumCompl s
  let eFree : (ι →₀ R) ≃ₗ[R] (s →₀ R) × (↑sᶜ →₀ R) :=
    (Finsupp.domLCongr eSplit.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp R)
  let eSupp : (s →₀ R) ≃ₗ[R] FS := (Finsupp.supportedEquivFinsupp (R := R) (M := R) s).symm
  let eComp : (↑sᶜ →₀ R) ≃ₗ[R] FC :=
    (Finsupp.supportedEquivFinsupp (R := R) (M := R) sᶜ).symm
  let e1 : (ι →₀ R) ≃ₗ[R] (FS × FC) := eFree.trans (eSupp.prodCongr eComp)
  let e2 : (FS × FC) ≃ₗ[R] ((P × Q) × FC) := eFS.symm.prodCongr (LinearEquiv.refl R FC)
  let e3 : ((P × Q) × FC) ≃ₗ[R] (P × (Q × FC)) := LinearEquiv.prodAssoc R P Q FC
  let e4 : (Q × FC) ≃ₗ[R] ((κ →₀ R) × (↑sᶜ →₀ R)) :=
    (eQ.trans eNM |>.trans eκ).prodCongr eComp.symm
  let e5 : (P × (Q × FC)) ≃ₗ[R] (P × ((κ →₀ R) × (↑sᶜ →₀ R))) :=
    (LinearEquiv.refl R P).prodCongr e4
  let e6 : (P × ((κ →₀ R) × (↑sᶜ →₀ R))) ≃ₗ[R] (P × (↑sᶜ →₀ R)) :=
    (LinearEquiv.refl R P).prodCongr eAbs.symm
  let e7 := eP.prodCongr eComp
  let e8 := ePU.symm.prodCongr eCU.symm
  let e9 : (PU × CU) ≃ₗ[R] U := eU
  let e10 : U ≃ₗ[R] MM := eMM.symm
  let e11 : MM ≃ₗ[R] M := eM.symm
  exact Module.Free.of_equiv
    (e1.trans e2 |>.trans e3 |>.trans e5 |>.trans e6 |>.trans e7 |>.trans e8 |>.trans e9
      |>.trans e10 |>.trans e11)

/--
Prove that if $M$ is stably free and not finitely generated then $M$ is free.
-/
theorem stablyFree_iff_free_of_not_fg (R : Type) (M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (h : ¬ Module.Finite R M) : Module.Free R M ↔ IsStablyFree R M := by
  constructor
  · intro hfree
    haveI : Unique (Fin 0 → R) :=
      { default := 0
        uniq := fun f => by ext i; exact Fin.elim0 i }
    haveI : Module.Free R (Fin 0 → R) := Module.Free.of_basis (Pi.basisFun R (Fin 0))
    haveI : Module.Finite R (Fin 0 → R) := Module.Finite.of_basis (Pi.basisFun R (Fin 0))
    refine ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    exact Module.Free.of_equiv
      (LinearEquiv.prodUnique (R := R) (M := M) (M₂ := Fin 0 → R)).symm
  · exact free_of_stablyFree_of_not_finite R M h

end Problem55
