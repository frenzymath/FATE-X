import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

open LinearMap Finsupp

namespace Problem84

noncomputable def finsuppProdLEquiv (R : Type*) [Semiring R] (α M₁ M₂ : Type*)
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] :
    ((α →₀ M₁) × (α →₀ M₂)) ≃ₗ[R] (α →₀ M₁ × M₂) where
  toFun p := p.1.zipWith Prod.mk (by simp) p.2
  invFun f := (f.mapRange Prod.fst rfl, f.mapRange Prod.snd rfl)
  map_add' p q := by
    ext a <;> simp
  map_smul' c p := by
    ext a <;> simp
  left_inv p := by
    ext a <;> simp
  right_inv f := by
    ext a <;> simp

noncomputable def splitSurjectionEquivProd {R P F : Type*} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]
    (π : F →ₗ[R] P) (s : P →ₗ[R] F) (hπs : π ∘ₗ s = LinearMap.id) :
    (P × LinearMap.ker π) ≃ₗ[R] F where
  toFun x := s x.1 + x.2.1
  invFun y :=
    (π y, ⟨y - s (π y), by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hπs, LinearMap.id_apply, sub_self]⟩)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_add]
  left_inv x := by
    have h1 : π (s x.1 + x.2.1) = x.1 := by
      rw [map_add, ← LinearMap.comp_apply, hπs, LinearMap.id_apply, LinearMap.mem_ker.mp x.2.2,
        add_zero]
    ext
    · exact h1
    · simp [h1]
  right_inv y := by
    simp

def sumUnitNatEquivNat : Unit ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl () => 0
    | Sum.inr n => n + 1
  invFun
    | 0 => Sum.inl ()
    | n + 1 => Sum.inr n
  left_inv x := by
    rcases x with ⟨⟩ | n <;> rfl
  right_inv n := by
    cases n <;> rfl

/--
For a projective module \(M\) over a commutative ring \(R\),
there exists a free \(R\)-module \(N\), such that \(M \oplus N\) is free.
-/
theorem exists_directSum_free_free_of_projective (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N),
    Module.Free R N ∧ Module.Free R (N × M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  let F := M →₀ R
  let π : F →ₗ[R] M := Finsupp.linearCombination R id
  let K := LinearMap.ker π
  have eMK : (M × K) ≃ₗ[R] F := splitSurjectionEquivProd π s hs
  let N := ℕ →₀ F
  refine ⟨N, inferInstance, inferInstance, inferInstance, ?_⟩
  have eN : N ≃ₗ[R] ((ℕ →₀ M) × (ℕ →₀ K)) :=
    (Finsupp.mapRange.linearEquiv eMK.symm).trans (finsuppProdLEquiv R ℕ M K).symm
  have eUnitM : M ≃ₗ[R] (Unit →₀ M) :=
    (LinearEquiv.finsuppUnique (R := R) (M := M) (α := Unit)).symm
  have eShiftM : ((Unit →₀ M) × (ℕ →₀ M)) ≃ₗ[R] (ℕ →₀ M) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp R (α := Unit) (β := ℕ) (M := M)).symm.trans
      (Finsupp.domLCongr (R := R) (M := M) sumUnitNatEquivNat)
  have eMM : (M × (ℕ →₀ M)) ≃ₗ[R] (ℕ →₀ M) :=
    (eUnitM.prodCongr (LinearEquiv.refl R (ℕ →₀ M))).trans eShiftM
  have eRearr : (((ℕ →₀ M) × (ℕ →₀ K)) × M) ≃ₗ[R] ((M × (ℕ →₀ M)) × (ℕ →₀ K)) :=
    (LinearEquiv.prodComm R ((ℕ →₀ M) × (ℕ →₀ K)) M).trans
      (LinearEquiv.prodAssoc R M (ℕ →₀ M) (ℕ →₀ K)).symm
  have eTotal : (N × M) ≃ₗ[R] N :=
    ((eN.prodCongr (LinearEquiv.refl R M)).trans eRearr).trans
      ((eMM.prodCongr (LinearEquiv.refl R (ℕ →₀ K))).trans eN.symm)
  exact Module.Free.of_equiv eTotal.symm

end Problem84
