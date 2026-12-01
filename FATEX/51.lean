import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Algebra

open TensorProduct

namespace Problem51

lemma adicCompletion_smul_top_ne_top (A : Type) [CommRing A]
    (I m : Ideal A) (hm : m.IsMaximal) (hIJ : I ≤ Ring.jacobson A) :
    m • (⊤ : Submodule A (AdicCompletion I A)) ≠ ⊤ := by
  have hIm : I ≤ m := by
    refine le_trans hIJ ?_
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact sInf_le hm
  have h1_mem : ∀ x ∈ m • (⊤ : Submodule A (AdicCompletion I A)),
      ∃ r ∈ m, Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal A) r = AdicCompletion.eval I A 1 x := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      rw [map_smul]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I A 1 y)
      rw [← hs]
      refine ⟨r * s, m.mul_mem_right s hr, ?_⟩
      change Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal A) (r * s) = r • Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal A) s
      rw [map_mul, Algebra.smul_def]
      rfl
    · rintro u v ⟨ru, hru, hu⟩ ⟨rv, hrv, hv⟩
      refine ⟨ru + rv, m.add_mem hru hrv, ?_⟩
      rw [map_add, map_add, hu, hv]
  intro htop
  have h1_top : (1 : AdicCompletion I A) ∈ m • (⊤ : Submodule A (AdicCompletion I A)) := by
    rw [htop]
    trivial
  obtain ⟨r, hr, hmk⟩ := h1_mem 1 h1_top
  have hdiff : 1 - r ∈ (I ^ 1 • ⊤ : Ideal A) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    change (1 : A ⧸ (I ^ 1 • ⊤ : Ideal A)) - Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal A) r = 0
    have h1_eq : AdicCompletion.eval I A 1 1 = 1 := rfl
    rw [hmk, h1_eq, sub_self]
  have hdiff_I : 1 - r ∈ I := by
    simpa [pow_one, Ideal.mul_top] using hdiff
  have h1_in_m : (1 : A) ∈ m := by
    have h1r : 1 - r ∈ m := hIm hdiff_I
    have hadd := m.add_mem h1r hr
    simpa using hadd
  exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr h1_in_m)

lemma le_jacobson_of_adicCompletion_faithfullyFlat (A : Type) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [Module.FaithfullyFlat A (AdicCompletion I A)] :
    I ≤ Ring.jacobson A := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  suffices htop : Ideal.span ({1 + x * y} : Set A) = ⊤ by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨z, hz⟩ := htop
    refine ⟨z, ?_⟩
    rw [Submodule.mem_bot]
    calc
      z * y * x + z - 1 = (1 + x * y) * z - 1 := by ring
      _ = 1 - 1 := by rw [← hz]
      _ = 0 := sub_self 1
  let J : Ideal A := Ideal.span ({1 + x * y} : Set A)
  let M : Type := A ⧸ J
  have h_smul_top : (I • ⊤ : Submodule A M) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1_add : Ideal.Quotient.mk J (1 + x * y) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton (1 + x * y))
    have h1_eq : (Ideal.Quotient.mk J 1 : M) = -(Ideal.Quotient.mk J (x * y) : M) := by
      have h0 : Ideal.Quotient.mk J 1 + Ideal.Quotient.mk J (x * y) = 0 := by
        rw [← map_add, h1_add]
      exact add_eq_zero_iff_eq_neg.mp h0
    have ha_eq : (Ideal.Quotient.mk J a : M) = x • (Ideal.Quotient.mk J (-a * y) : M) := by
      calc
        (Ideal.Quotient.mk J a : M) = (Ideal.Quotient.mk J a) * (Ideal.Quotient.mk J 1) := by
          rw [map_one, mul_one]
        _ = (Ideal.Quotient.mk J a) * (-(Ideal.Quotient.mk J (x * y))) := by rw [h1_eq]
        _ = Ideal.Quotient.mk J (x * (-a * y)) := by
          rw [← map_neg, ← map_mul]
          congr 1
          ring
        _ = x • (Ideal.Quotient.mk J (-a * y) : M) := by
          change Ideal.Quotient.mk J (x * (-a * y)) = (Ideal.Quotient.mk J x) * (Ideal.Quotient.mk J (-a * y))
          rw [map_mul]
    rw [ha_eq]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  have h_pow_top : ∀ n : ℕ, (I ^ n • ⊤ : Submodule A M) = ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ, mul_smul, h_smul_top, ih]
  haveI : Subsingleton (AdicCompletion I M) := by
    refine ⟨fun u v => AdicCompletion.ext (fun n => ?_)⟩
    haveI : Subsingleton (M ⧸ (I ^ n • ⊤ : Submodule A M)) :=
      Submodule.Quotient.subsingleton_iff.mpr (h_pow_top n)
    exact Subsingleton.elim _ _
  haveI : Subsingleton (AdicCompletion I A ⊗[A] M) :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).toEquiv.subsingleton
  haveI : Subsingleton M :=
    Module.FaithfullyFlat.lTensor_reflects_triviality A (AdicCompletion I A) M
  exact Submodule.Quotient.subsingleton_iff.mp inferInstance

/--
A Noetherian topological ring in which the topology is defined by an ideal contained in the
Jacobson radical is called a \textit{Zariski ring}.
Let \( A \) be a Noetherian ring, \( \mathfrak{a} \) an ideal of \( A \), and \( \widehat{A} \)
the \( \mathfrak{a} \)-adic completion of $A$.
Prove that \( \widehat{A} \) is faithfully flat over \( A \) if and only if \( A \) is a Zariski
ring for the \( \mathfrak{a} \)-topology.
-/
theorem adicCompletion_faithfullyFlat_iff (A : Type) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : Module.FaithfullyFlat A (AdicCompletion I A) ↔ I ≤ Ring.jacobson A := by
  constructor
  · intro hFF
    exact le_jacobson_of_adicCompletion_faithfullyFlat A I
  · intro hIJ
    refine ⟨fun m hm => adicCompletion_smul_top_ne_top A I m hm hIJ⟩

end Problem51
