module

public import PeriodAffineArithmetic.Valuation

@[expose] public section

/-!
# Recovering the integral chart model from its affine realization
-/

namespace SharpPeriods.AffineArithmetic

open Set Function Filter AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## The restriction of a bundle to an affine coordinate chart
-/

section fLocal

open AlgebraicBundle AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
open FreeConnection (space model fieldFrame coefficient standard sheaf)
variable (C : Chart M) (F : Connection M)

scoped instance smooth (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] : Smooth (space A).hom :=
  (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap ℂ A))).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

def restriction : Connection (sheaf C.ring C.r) :=
  model (coframe C.coordinates) (free (F.affine C.U) C.frame)

theorem chart_matrix :
    matrix (coframe C.coordinates) (free (F.affine C.U) C.frame) = C.matrix F :=
  free_matrix (F.affine C.U) C.frame C.coordinates

variable [Smooth X.hom]

theorem chart_regular : RegularSingular (restriction C F) ↔ CurveTest.Stable C.t (C.matrix F) := by
  rw [restriction,singular_iff,chart_matrix]; rfl

theorem chart_rational : Rational (restriction C F) ↔ CurveTest.Test C.t (C.matrix F) := by
  rw [restriction,rational_iff,chart_matrix]; rfl

theorem chart_global (h : Nonempty (IntegralModels.Model (IntegralModels.row C.d (C.matrix F)))) :
    WeylKatz.Bundle.Global (restriction C F) := by
  apply global
  rw [component,chart_matrix]
  exact h.some

end fLocal

/-!
## Recovering the integral chart model from its affine realization
-/

section fExtract

open AlgebraicBundle AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
open FreeConnection (space model fieldFrame coefficient standard sheaf)
variable (C : Chart M) (F : Connection M)
open ArithmeticOpen (everywhere Here)
variable [Smooth X.hom] (s : C.Pieces)

theorem generic (h : WeylKatz.Bundle.Global (restriction C F)) (i : Fin C.n) :
    IntegralModels.Global (IntegralModels.generic C F s i) := by
  let G := restriction C F
  let T := C.generic s
  let p : FieldPoint (space C.ring) T.K := Schemes.specMap (C.into s)
  let v := (fieldFrame p C.r).equivFun
  let hs := constants C.Q T
  let B := p.partials G T.D hs T.commutes
  have he : B.matrix v = (C.system F s).atPoint T := by
    funext a b c
    have hh := partials (coframe C.coordinates) (free (F.affine C.U) C.frame) p T.D hs T.commutes a b c
    rw [chart_matrix,show Schemes.algebraMapOf p = C.into s from map_spec _] at hh
    change B.matrix v a b c = ∑ j, T.D.diff a (C.into s (C.t j)) * C.into s (C.matrix F j b c) at hh
    have ht (j) : T.D.diff a (C.into s (C.t j)) = if a=j then 1 else 0 := axes C.Q rfl T a j
    simp only [ht,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
    exact hh.trans (evaluated C.Q rfl T (C.matrix F) a b c).symm
  have hg : Mixed.Global B := Here.field G p T.frame T.D T.extension_rule hs T.commutes (everywhere G h _)
  have ha := IntegralModels.field B v (hg.arithmetic T.frame T.extension_rule v) i
  rwa [he] at ha

theorem integral (h : WeylKatz.Bundle.Global (restriction C F)) :
    Nonempty (IntegralModels.Model (IntegralModels.row C.d (C.matrix F))) := by
  let _ := Fintype.ofFinite C.Pieces
  obtain ⟨A,ha,_,hc⟩ := IntegralModels.stable C.d (C.matrix F) (s := ∅) finite_empty
  have he i := IntegralModels.recover (IntegralModels.embedding C) _ _ ha (hc i) (IntegralModels.separate C)
    (fun s => IntegralModels.embedding_maps C F s i) (fun s => generic C F s h i)
  obtain ⟨Q,_⟩ := IntegralModels.model (IntegralModels.commuting C F) he finite_empty
  exact ⟨Q⟩

end fExtract

end
end SharpPeriods.AffineArithmetic
