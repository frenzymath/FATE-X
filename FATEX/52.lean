import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

open Polynomial

namespace Problem52

lemma poly_mem_smul_top_of_map_mk_eq_zero {R : Type} [CommRing R] (m : Ideal R)
    (I : Ideal R[X]) (H : R[X]) (hH : H.map (Ideal.Quotient.mk m) = 0) :
    Ideal.Quotient.mk I H ∈ (m • ⊤ : Submodule R (R[X] ⧸ I)) := by
  rw [H.as_sum_range, map_sum]
  refine Submodule.sum_mem (m • ⊤ : Submodule R (R[X] ⧸ I)) ?_
  intro i _
  have hcoeff : H.coeff i ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg (fun p : (R ⧸ m)[X] => p.coeff i) hH
    simpa [Polynomial.coeff_map] using h
  have hmon : (Ideal.Quotient.mk I) (monomial i (H.coeff i)) =
      (H.coeff i) • (Ideal.Quotient.mk I (X ^ i)) := by
    rw [← smul_X_eq_monomial]
    rfl
  rw [hmon]
  exact Submodule.smul_mem_smul hcoeff Submodule.mem_top

/--
Let $R$ be a ring, \( \mathfrak{m} \) is an ideal in the Jacobson radical of \( R \),
and \( G_{1}, G_{2} \in R[x] \) are polynomials such that $G_1$ is monic.
If $G_i \mod \mathfrak{m}$ gnerate the unit ideal of $R/\mathfrak{m}[x]$,
then \( G_{1}, G_{2} \) together generate the unit ideal of \( R[x] \).
-/
theorem generate_unit_ideal_of_quotient (R : Type) [CommRing R] (m : Ideal R)
    (h_le_jac : m ≤ Ring.jacobson R) (G₁ G₂ : Polynomial R) (h_monic : G₁.Monic)
    (h_gen : Ideal.span {G₁.map (Ideal.Quotient.mk m), G₂.map (Ideal.Quotient.mk m)} = ⊤) :
    Ideal.span {G₁, G₂} = ⊤ := by
  let I : Ideal R[X] := Ideal.span {G₁, G₂}
  have hsurj : Function.Surjective (Polynomial.map (Ideal.Quotient.mk m)) :=
    Polynomial.map_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
  have h1_top : (1 : (R ⧸ m)[X]) ∈ Ideal.span {G₁.map (Ideal.Quotient.mk m), G₂.map (Ideal.Quotient.mk m)} := by
    rw [h_gen]
    trivial
  rw [Ideal.mem_span_pair] at h1_top
  obtain ⟨abar, bbar, hab⟩ := h1_top
  obtain ⟨A, rfl⟩ := hsurj abar
  obtain ⟨B, rfl⟩ := hsurj bbar
  have hFG : (⊤ : Submodule R (R[X] ⧸ I)).FG := by
    haveI : Module.Finite R (R[X] ⧸ Ideal.span ({G₁} : Set R[X])) := h_monic.finite_quotient
    have hle : Ideal.span ({G₁} : Set R[X]) ≤ I :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
    haveI : Module.Finite R (R[X] ⧸ I) :=
      Module.Finite.of_surjective (Ideal.Quotient.factorₐ R hle).toLinearMap
        (Ideal.Quotient.factor_surjective hle)
    exact Module.Finite.fg_top
  have hle_smul : (⊤ : Submodule R (R[X] ⧸ I)) ≤ m • ⊤ := by
    intro z _
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective z
    let H : R[X] := F - F * (A * G₁ + B * G₂)
    have hH_map : H.map (Ideal.Quotient.mk m) = 0 := by
      dsimp [H]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_mul]
      have hmul : A.map (Ideal.Quotient.mk m) * G₁.map (Ideal.Quotient.mk m) +
          B.map (Ideal.Quotient.mk m) * G₂.map (Ideal.Quotient.mk m) = 1 := by
        linear_combination hab
      rw [hmul, mul_one, sub_self]
    have hH_mem : Ideal.Quotient.mk I H ∈ (m • ⊤ : Submodule R (R[X] ⧸ I)) :=
      poly_mem_smul_top_of_map_mk_eq_zero m I H hH_map
    have hFG_mem : F * (A * G₁ + B * G₂) ∈ I := by
      have hG₁ : G₁ ∈ I := Ideal.subset_span (by simp)
      have hG₂ : G₂ ∈ I := Ideal.subset_span (by simp)
      exact I.mul_mem_left F (I.add_mem (I.mul_mem_left A hG₁) (I.mul_mem_left B hG₂))
    have hmk_eq : Ideal.Quotient.mk I F = Ideal.Quotient.mk I H := by
      dsimp [H]
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hFG_mem, sub_zero]
    rwa [hmk_eq]
  have hjac : m ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rwa [Ideal.jacobson_bot]
  have hbot : (⊤ : Submodule R (R[X] ⧸ I)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m ⊤ hFG hle_smul hjac
  rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem]
  have h1_mem_top : (Ideal.Quotient.mk I 1 : R[X] ⧸ I) ∈ (⊤ : Submodule R (R[X] ⧸ I)) :=
    Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at h1_mem_top
  exact h1_mem_top

end Problem52
