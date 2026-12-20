module

public import PeriodArithmeticOpen.Generic
public import PeriodIntegralTraits.Theorem
public import PeriodRationalMorphism.Theorem

@[expose] public section

/-!
# Global nilpotence of every regular realization of the same solutions
-/

namespace SharpPeriods.ArithmeticOpen

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

/-!
## Transporting a coframe by an algebraic bundle isomorphism
-/

section oIsoChart

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
open AlgebraicBundle RationalMorphism
variable (b : N ≅ M)

def equiv (U : X.left.Opens) : Γ(N,U) ≃ₗ[Γ(X.left,U)] Γ(M,U) where
  __ := sections b.hom U
  invFun := sections b.inv U
  left_inv x := congrArg (fun f : N ⟶ N => sections f U x) b.hom_inv_id
  right_inv x := congrArg (fun f : M ⟶ M => sections f U x) b.inv_hom_id

def frame (B : Frame.Basis N U) : Frame.Basis M U where
  r := B.r
  frame {V} h := (B.frame h).map (equiv b V)
  res h k i := by
    simp only [Module.Basis.map_apply]
    exact (restrict b.hom k _).symm.trans (congrArg (equiv b _) (B.res h k i))

def chart (C : Chart N) : Chart M := ⟨C.U,frame b C.basis,C.n,C.t,C.d,C.coordinates,C.Q⟩

theorem identical (C : Chart N) {F : Connection M} {G : Connection N} (h : Flat F G b.hom) :
    (chart b C).matrix F = C.matrix G := by
  funext i j k
  change Fin C.n at i
  change Fin C.r at j k
  let A := C.frame
  let E := equiv b C.U.val
  let d := C.d i
  change (A.map E).repr ((F.affine C.U).apply d (A.map E j)) k = A.repr ((G.affine C.U).apply d (A j)) k
  have he : (F.affine C.U).apply d (E (A j)) = E ((G.affine C.U).apply d (A j)) := h C.U d (A j)
  rw [Module.Basis.map_apply,he,Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end oIsoChart

/-!
## Global nilpotence of every regular realization of the same solutions
-/

section oGlobal

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
open AlgebraicBundle RationalMorphism
variable (b : N ≅ M)
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable {F : Connection M} {G : Connection N}

theorem invariant (h : Flat F G b.hom) (hf : WeylKatz.Bundle.Global F) :
    WeylKatz.Bundle.Global G := by
  apply global G
  intro K _ _ p _
  obtain ⟨C,hx,_⟩ := shrink N ⊤ p.center (by trivial)
  obtain ⟨Q,_⟩ := IntegralModels.chart (chart b C) F hf finite_empty
  refine ⟨C,hx,?_⟩
  have he : IntegralModels.row (chart b C).d ((chart b C).matrix F) = IntegralModels.row C.d (C.matrix G) :=
    congrArg (IntegralModels.row C.d) (identical b C h)
  exact he ▸ ⟨Q⟩

theorem comparison (e : RationalTransport.Iso F G) (h : WeylKatz.Bundle.Global F)
    (hg : RegularSingular G) : WeylKatz.Bundle.Global G := by
  obtain ⟨A,⟨_,hA,_⟩,_⟩ := regular_iso e (IntegralTraits.rational F h) hg
  exact invariant A hA h

theorem regular_iff (e : RationalTransport.Iso F G) (h : WeylKatz.Bundle.Global F) :
    RegularSingular G ↔ WeylKatz.Bundle.Global G :=
  ⟨comparison e h,fun hg => (IntegralTraits.rational G hg).singular G⟩

def Claims : Prop :=
  ∀ (X : Schemes.Space) [Smooth X.hom] (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M),
    (WeylKatz.Bundle.Global F ↔ Generically F) ∧
    (∀ U : X.left.Opens, Dense (U : Set X.left) → (∀ x ∈ U, Here F x) → WeylKatz.Bundle.Global F) ∧
    (∀ (N : X.left.Modules) [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
      (G : Connection N), Nonempty (RationalTransport.Iso F G) → WeylKatz.Bundle.Global F →
      (RegularSingular G ↔ WeylKatz.Bundle.Global G))

theorem verified : Claims :=
  fun _ _ _ _ _ F => ⟨iff_generic F,dense F,fun _ _ _ _ ⟨e⟩ h => regular_iff e h⟩

end oGlobal

end
end SharpPeriods.ArithmeticOpen
