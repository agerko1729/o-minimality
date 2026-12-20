module

public import PeriodGeometricAffine.Prime

@[expose] public section

/-!
# A smooth coframed component is cut out by an open and closed projector
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricAffine

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : Ideal A)

variable [_root_.IsReduced A] (h : P ∈ minimalPrimes A)

def diff (δ : Derivation ℂ A A) : (A ⧸ P) →+ (A ⧸ P) :=
  QuotientAddGroup.map P.toAddSubgroup P.toAddSubgroup δ.toLinearMap.toAddMonoidHom
    (fun _ ha => stable P h δ ha)

theorem eval (δ : Derivation ℂ A A) (a : A) :
    diff P h δ (P.mkQ a) = P.mkQ (δ a) := rfl

def action : Derivation ℂ A A →ₗ[A] ((A ⧸ P) →+ (A ⧸ P)) where
  toFun := diff P h
  map_add' d e := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := P.mkQ_surjective x
    rw [AddMonoidHom.add_apply,eval,eval,eval,Derivation.add_apply,map_add]
  map_smul' b d := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := P.mkQ_surjective x
    rw [AddMonoidHom.smul_apply,eval,eval,Derivation.smul_apply,map_smul,RingHom.id_apply]

def quotient : FormalConnection.Flat A (A ⧸ P) where
  apply := action P h
  leibniz d b x := by
    obtain ⟨a,rfl⟩ := P.mkQ_surjective x
    change diff P h d (b • P.mkQ a) = d b • P.mkQ a + b • diff P h d (P.mkQ a)
    rw [← map_smul,eval,eval,← map_smul,← map_smul,← map_add]
    congr 1
    rw [smul_eq_mul,d.leibniz]
    simp only [smul_eq_mul,mul_comm,add_comm]
  bracket d e f hf x := by
    obtain ⟨a,rfl⟩ := P.mkQ_surjective x
    change diff P h f (P.mkQ a) = diff P h d (diff P h e (P.mkQ a)) - diff P h e (diff P h d (P.mkQ a))
    simp only [eval,hf,map_sub]

include h in
theorem projector [Algebra.Smooth ℂ A] {n : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) :
    ∃ t : A, 1-t ∈ P ∧ ∀ x ∈ P, x*t = 0 := by
  have := TensorConnection.projective C (quotient P h)
  obtain ⟨s,hs⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  let t := s (P.mkQ 1)
  have ht : P.mkQ t = P.mkQ 1 := DFunLike.congr_fun hs (P.mkQ 1)
  refine ⟨t,?_,fun x hx => ?_⟩
  · rw [← Submodule.ker_mkQ P,LinearMap.mem_ker,map_sub,ht,sub_self]
  · have he : P.mkQ x = 0 := LinearMap.mem_ker.mp ((Submodule.ker_mkQ P).symm ▸ hx)
    change x • s (P.mkQ 1) = 0
    rw [← map_smul,← map_smul,smul_eq_mul,mul_one,he,map_zero]

end SharpPeriods.GeometricAffine
