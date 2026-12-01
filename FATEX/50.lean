import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Zorn
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.OfPrime

namespace Problem50

/-- A maximal non-finitely-generated ideal of an `m`-adically complete local ring, with `m`
finitely generated, is finitely generated. The argument is the one in
Gómez-Ramírez–Vélez–Gallego: such an ideal is prime by the Oka property of `Ideal.FG`, it cannot
contain `m`, and a generator of `(z) + P` outside `P` produces a Cauchy series for every element
of `P`. -/
private theorem fg_of_maximal_not_fg (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hfg : (IsLocalRing.maximalIdeal R).FG) {P : Ideal R}
    (hmax : Maximal (fun I : Ideal R => ¬ I.FG) P) : P.FG := by
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hprime : P.IsPrime := Ideal.isOka_fg.isPrime_of_maximal_not hmax
  have hmmax : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  have hnotle : ¬ m ≤ P := by
    intro hle
    exact hmax.prop ((hmmax.eq_of_le hprime.ne_top hle) ▸ hfg)
  obtain ⟨z, hzm, hzP⟩ := SetLike.not_le_iff_exists.mp hnotle
  have hlt : P < P ⊔ Ideal.span {z} := (Submodule.lt_sup_iff_notMem (a := z)).mpr hzP
  have hsupFG : (P ⊔ Ideal.span {z}).FG := of_not_not (hmax.not_prop_of_gt hlt)
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hsupFG
  rw [Ideal.submodule_span_eq] at hv
  have decomp (i : Fin n) : ∃ genP genZ : R, genP ∈ P ∧ v i = genP + genZ * z := by
    have hvmem : v i ∈ Ideal.span (Set.range v) :=
      Submodule.subset_span (Set.mem_range_self i)
    rw [hv] at hvmem
    obtain ⟨genP, hgenP, w, hw, hsum⟩ := Submodule.mem_sup.mp hvmem
    obtain ⟨genZ, hgenZ⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨genP, genZ, hgenP, by rw [← hsum, ← hgenZ]⟩
  let genP (i : Fin n) : R := Classical.choose (decomp i)
  let genZ (i : Fin n) : R := Classical.choose (Classical.choose_spec (decomp i))
  have hdecomp (i : Fin n) : genP i ∈ P ∧ v i = genP i + genZ i * z :=
    Classical.choose_spec (Classical.choose_spec (decomp i))
  have hgenP (i : Fin n) : genP i ∈ P := (hdecomp i).1
  have hvEq (i : Fin n) : v i = genP i + genZ i * z := (hdecomp i).2
  have exists_approx (x : R) (hx : x ∈ P) :
      ∃ g : Fin n → R, ∃ x' : R, x' ∈ P ∧ x = ∑ i, g i * genP i + z * x' := by
    have hxspan : x ∈ Ideal.span (Set.range v) := by
      rw [hv]
      exact Ideal.mem_sup_left hx
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hxspan
    have heq : x = ∑ i, g i * genP i + z * ∑ i, g i * genZ i := by
      calc
        x = ∑ i, g i * v i := hg.symm
        _ = ∑ i, g i * (genP i + genZ i * z) := by simp_rw [hvEq]
        _ = ∑ i, (g i * genP i + (g i * genZ i) * z) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_add, mul_assoc]
        _ = ∑ i, g i * genP i + ∑ i, (g i * genZ i) * z := by rw [Finset.sum_add_distrib]
        _ = ∑ i, g i * genP i + (∑ i, g i * genZ i) * z := by rw [Finset.sum_mul]
        _ = ∑ i, g i * genP i + z * ∑ i, g i * genZ i := by
            rw [mul_comm (∑ i, g i * genZ i) z]
    have hx' : ∑ i, g i * genZ i ∈ P := by
      have hsum : ∑ i, g i * genP i ∈ P := by
        apply P.sum_mem
        intro i _
        exact P.mul_mem_left (g i) (hgenP i)
      have hsub : x - ∑ i, g i * genP i ∈ P := P.sub_mem hx hsum
      rw [heq, add_sub_cancel_left] at hsub
      exact (hprime.mem_or_mem hsub).resolve_left hzP
    exact ⟨g, ∑ i, g i * genZ i, hx', heq⟩
  have hInSpan (f : R) (hf : f ∈ P) : f ∈ Ideal.span (Set.range genP) := by
    let stepG : {y // y ∈ P} → Fin n → R :=
      fun x => Classical.choose (exists_approx x.1 x.2)
    have stepSpec (x : {y // y ∈ P}) :
        ∃ x' : R, x' ∈ P ∧ x.1 = ∑ i, stepG x i * genP i + z * x' :=
      Classical.choose_spec (exists_approx x.1 x.2)
    let stepX' : {y // y ∈ P} → R := fun x => Classical.choose (stepSpec x)
    have stepX'Spec (x : {y // y ∈ P}) :
        stepX' x ∈ P ∧ x.1 = ∑ i, stepG x i * genP i + z * stepX' x :=
      Classical.choose_spec (stepSpec x)
    let seq : ℕ → {y // y ∈ P} :=
      Nat.rec (motive := fun _ => {y // y ∈ P}) ⟨f, hf⟩
        (fun _ prev => ⟨stepX' prev, (stepX'Spec prev).1⟩)
    let coeff : ℕ → Fin n → R := fun t => stepG (seq t)
    have seq_val_succ (t : ℕ) : (seq (t + 1)).1 = stepX' (seq t) := rfl
    have seq_eq (t : ℕ) :
        (seq t).1 = ∑ i, coeff t i * genP i + z * (seq (t + 1)).1 := by
      rw [seq_val_succ]
      exact (stepX'Spec (seq t)).2
    have hpartial (N : ℕ) :
        f = ∑ i, (∑ t ∈ Finset.range N, z ^ t * coeff t i) * genP i +
          z ^ N * (seq N).1 := by
      induction N with
      | zero =>
        have hseq : (seq 0).1 = f := rfl
        simp only [hseq, Finset.sum_range_zero, zero_mul, Finset.sum_const_zero, pow_zero,
          one_mul, zero_add]
      | succ N ih =>
        rw [ih, seq_eq N, mul_add, Finset.mul_sum]
        simp_rw [← mul_assoc]
        rw [← pow_succ, ← add_assoc, ← Finset.sum_add_distrib]
        simp_rw [← add_mul, ← Finset.sum_range_succ]
    have hCauchy (i : Fin n) {p q : ℕ} (hpq : p ≤ q) :
        (∑ t ∈ Finset.range p, z ^ t * coeff t i) ≡
          (∑ t ∈ Finset.range q, z ^ t * coeff t i)
            [SMOD (m ^ p • (⊤ : Submodule R R))] := by
      simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      rw [← add_tsub_cancel_of_le hpq, Finset.sum_range_add, ← sub_sub, sub_self, zero_sub,
        (m ^ p).neg_mem_iff]
      refine (m ^ p).sum_mem fun j _ => ?_
      rw [pow_add, mul_assoc]
      exact Ideal.mul_mem_right (z ^ j * coeff (p + j) i) (m ^ p) (Ideal.pow_mem_pow hzm p)
    have hconv (i : Fin n) :
        ∃ L : R, ∀ N,
          (∑ t ∈ Finset.range N, z ^ t * coeff t i) ≡ L
            [SMOD (m ^ N • (⊤ : Submodule R R))] :=
      IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete : IsPrecomplete m R) (hCauchy i)
    let L (i : Fin n) : R := Classical.choose (hconv i)
    have hL (i : Fin n) :
        ∀ N, (∑ t ∈ Finset.range N, z ^ t * coeff t i) ≡ L i
          [SMOD (m ^ N • (⊤ : Submodule R R))] :=
      Classical.choose_spec (hconv i)
    have hmod (i : Fin n) (N : ℕ) :
        (∑ t ∈ Finset.range N, z ^ t * coeff t i) ≡ L i [SMOD (m ^ N : Ideal R)] := by
      have h := hL i N
      simp only [smul_eq_mul, Ideal.mul_top] at h
      exact h
    have hdiffN (N : ℕ) : f - ∑ i, L i * genP i ∈ m ^ N := by
      have h1 : f ≡ ∑ i, (∑ t ∈ Finset.range N, z ^ t * coeff t i) * genP i
          [SMOD (m ^ N : Ideal R)] := by
        rw [SModEq.sub_mem]
        have hrepr : f - ∑ i, (∑ t ∈ Finset.range N, z ^ t * coeff t i) * genP i =
            z ^ N * (seq N).1 := by
          rw [hpartial N, add_sub_cancel_left]
        rw [hrepr]
        exact Ideal.mul_mem_right ((seq N).1) (m ^ N) (Ideal.pow_mem_pow hzm N)
      have h2 : (∑ i, (∑ t ∈ Finset.range N, z ^ t * coeff t i) * genP i) ≡
          (∑ i, L i * genP i) [SMOD (m ^ N : Ideal R)] :=
        SModEq.sum fun i _ => SModEq.mul (hmod i N) (SModEq.refl (genP i))
      exact SModEq.sub_mem.mp (h1.trans h2)
    have hfsum : f = ∑ i, L i * genP i := by
      apply sub_eq_zero.mp
      apply IsHausdorff.haus (IsAdicComplete.toIsHausdorff : IsHausdorff m R)
      intro N
      simp only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
      exact hdiffN N
    rw [Ideal.mem_span_range_iff_exists_fun]
    exact ⟨L, hfsum.symm⟩
  have hspan : P = Ideal.span (Set.range genP) := by
    apply le_antisymm
    · intro f hf
      exact hInSpan f hf
    · rw [Ideal.span_le]
      rintro x ⟨i, rfl⟩
      exact hgenP i
  rw [hspan]
  exact Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n, genP, rfl⟩

/--
Let \((A, \mathfrak{m}, K)\) be a complete local ring containing a field,
and suppose that \(\mathfrak{m}\) is finitely generated over \(A\). Then \(A\) is Noetherian.
-/
theorem isNoetherianRing_of_isLocalRing_of_field_inj_of_adicComplete_of_maximalIdeal_finite
    (R : Type) [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (k : Type) [Field k] [Algebra k R] [NoZeroSMulDivisors k R]
    (hfg : (IsLocalRing.maximalIdeal R).FG) : IsNoetherianRing R := by
  have _hinj : Function.Injective (algebraMap k R) := by
    intro x y hxy
    rw [← sub_eq_zero]
    have hsmul : (x - y) • (1 : R) = 0 := by
      rw [Algebra.smul_def, map_sub, hxy, sub_self, mul_one]
    rcases eq_zero_or_eq_zero_of_smul_eq_zero hsmul with h | h
    · exact h
    · exact absurd h one_ne_zero
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  apply of_not_not
  intro hJ
  obtain ⟨P, _hJP, hmax⟩ :=
    zorn_le_nonempty₀ {I : Ideal R | ¬ I.FG}
      (fun C hCsub hchain y hy ↦ by
        refine ⟨sSup C, ?_, fun z hz => le_sSup hz⟩
        intro hCsup
        obtain ⟨G, hG⟩ := hCsup
        obtain ⟨J, hJmem, hGJ⟩ : ∃ J ∈ C, (G : Set R) ⊆ J := by
          refine hchain.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨y, hy⟩
            (fun _ hx ↦ ?_)
          simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
          exact (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 <|
            hG ▸ Submodule.subset_span hx
        have hJeq : J = sSup C :=
          le_antisymm (le_sSup hJmem) (by
            rw [← hG]
            exact Ideal.span_le.mpr hGJ)
        exact hCsub hJmem ⟨G, hG.trans hJeq.symm⟩)
      J hJ
  have hmaxFun : Maximal (fun I : Ideal R => ¬ I.FG) P := by
    refine ⟨Set.mem_setOf.mp hmax.prop, ?_⟩
    intro Q hQ hle
    exact hmax.2 (Set.mem_setOf.mpr hQ) hle
  exact hmaxFun.prop (fg_of_maximal_not_fg R hfg hmaxFun)

end Problem50
