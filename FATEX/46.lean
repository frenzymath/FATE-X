import Mathlib.RingTheory.Flat.EquationalCriterion

namespace Problem46

/--
Let \(M\) be an \(R\)-module. Then \(M\) is flat if and only if the following condition holds:
if \(P\) is a finitely presented \(R\)-module and \(f: P \to M\) a \(R\)-linear map,
then there is a free finite \(R\)-module \(F\) and module maps \(h: P \to F\) and \(g: F \to M\)
such that \(f = g \circ h\).
-/
theorem module_flat_iff (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
    ∀ P : Type, ∀ (_ : AddCommGroup P), ∀ (_ : Module R P), ∀ f : P →ₗ[R] M, Module.FinitePresentation R P →
      ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F), Module.Finite R F ∧ Module.Free R F ∧
      ∃ h : P →ₗ[R] F, ∃ g : F →ₗ[R] M, f = g.comp h := by
  constructor
  · intro hFlat P _ _ f hFP
    obtain ⟨k, h, g, rfl⟩ := Module.Flat.exists_factorization_of_isFinitelyPresented f
    exact ⟨Fin k →₀ R, inferInstance, inferInstance, inferInstance, inferInstance, h, g, rfl⟩
  · intro H
    apply Module.Flat.of_forall_exists_factorization
    intro l f x hxf
    let K : Submodule R (Fin l →₀ R) := Submodule.span R {f}
    have hFP : Module.FinitePresentation R ((Fin l →₀ R) ⧸ K) :=
      Module.finitePresentation_of_surjective K.mkQ (Submodule.mkQ_surjective K)
        (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span_singleton f)
    have hle : K ≤ LinearMap.ker x :=
      (Submodule.span_singleton_le_iff_mem f (LinearMap.ker x)).mpr hxf
    let x' : ((Fin l →₀ R) ⧸ K) →ₗ[R] M := K.liftQ x hle
    obtain ⟨F, _, _, hFin, hFree, h, g, hx'⟩ :=
      H ((Fin l →₀ R) ⧸ K) inferInstance inferInstance x' hFP
    let e := ((Module.Free.chooseBasis R F).reindex (Fintype.equivFin _)).repr
    refine ⟨Fintype.card (Module.Free.ChooseBasisIndex R F),
      (e.toLinearMap.comp h).comp K.mkQ, g.comp e.symm.toLinearMap, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      have hx_v : x' (K.mkQ v) = x v := Submodule.liftQ_apply K x v
      simp [← hx_v, hx']
    · have hfK : K.mkQ f = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_span_singleton_self f)
      simp [hfK]

end Problem46
