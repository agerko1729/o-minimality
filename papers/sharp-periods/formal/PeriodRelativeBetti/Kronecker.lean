module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The Kronecker pairing on homology of a chain complex and its dual
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Module

namespace Kronecker

variable {R : Type} [CommRing R]

abbrev Short (R : Type) [CommRing R] := ShortComplex (ModuleCat.{0} R)

variable (S : Short R)

abbrev Closed := S.g.hom.ker
abbrev Exact := S.moduleCatToCycles.range

def quotient : S.homology ≃ₗ[R] (Closed S ⧸ Exact S) := S.moduleCatHomologyIso.toLinearEquiv

def cls : Closed S →ₗ[R] S.homology :=
  (quotient S).symm.toLinearMap.comp (Exact S).mkQ

theorem onto : Function.Surjective (cls S) :=
  ((quotient S).symm.surjective).comp (Exact S).mkQ_surjective

theorem cls_zero (z : Closed S) : cls S z = 0 ↔ z.val ∈ S.f.hom.range := by
  change (quotient S).symm ((Exact S).mkQ z) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  refine (Submodule.Quotient.mk_eq_zero (Exact S)).trans ?_
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,congrArg Subtype.val h⟩
  · rintro ⟨x,h⟩
    exact ⟨x,Subtype.ext h⟩

def factor {M : Type} [AddCommGroup M] [Module R M] (f : Closed S →ₗ[R] M)
    (h : ∀ x, f (S.moduleCatToCycles x) = 0) : S.homology →ₗ[R] M :=
  ((Exact S).liftQ f (by rintro _ ⟨x,rfl⟩;exact h x)).comp (quotient S).toLinearMap

theorem factor_cls {M : Type} [AddCommGroup M] [Module R M] (f : Closed S →ₗ[R] M)
    (h : ∀ x, f (S.moduleCatToCycles x) = 0) (x : Closed S) : factor S f h (cls S x) = f x := by
  unfold cls factor
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  have e : (quotient S).toLinearMap ((quotient S).symm.toLinearMap ((Exact S).mkQ x)) =
      (Exact S).mkQ x := (quotient S).apply_symm_apply _
  rw [e]
  rfl

abbrev dual : Short R :=
  ShortComplex.mk (ModuleCat.ofHom S.g.hom.dualMap) (ModuleCat.ofHom S.f.hom.dualMap) (by
    ext a x
    change a (S.g (S.f x)) = 0
    rw [S.moduleCat_zero_apply,map_zero])

abbrev Cocycles := Closed (dual S)

theorem vanish (a : Cocycles S) (x : S.X₁) : a.val (S.f x) = 0 := LinearMap.congr_fun a.2 x

def functional (a : Cocycles S) : Dual R S.homology :=
  factor S (a.val.comp (Closed S).subtype) (vanish S a)

theorem functional_cls (a : Cocycles S) (z : Closed S) : functional S a (cls S z) = a.val z.val :=
  factor_cls S _ _ _

def linear : Cocycles S →ₗ[R] Dual R S.homology where
  toFun := functional S
  map_add' a b := LinearMap.ext fun x => by
    obtain ⟨z,rfl⟩ := onto S x
    rw [LinearMap.add_apply,functional_cls,functional_cls,functional_cls]
    rfl
  map_smul' c a := LinearMap.ext fun x => by
    obtain ⟨z,rfl⟩ := onto S x
    rw [LinearMap.smul_apply,functional_cls,functional_cls]
    rfl

theorem boundary (b : (dual S).X₁) : linear S ((dual S).moduleCatToCycles b) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := onto S x
  change functional S _ (cls S z) = 0
  rw [functional_cls]
  change b (S.g.hom z.val) = 0
  rw [show S.g.hom z.val = 0 from z.2,map_zero]

/-- Canonical evaluation of cocycles on cycles. -/
def pair : (dual S).homology →ₗ[R] Dual R S.homology := factor (dual S) (linear S) (boundary S)

theorem eval (a : Cocycles S) (z : Closed S) : pair S (cls (dual S) a) (cls S z) = a.val z.val := by
  rw [pair,factor_cls]
  exact functional_cls S a z

end Kronecker

end SharpPeriods.RelativeBetti
