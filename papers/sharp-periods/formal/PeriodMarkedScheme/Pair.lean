module

public import PeriodMarkedScheme.Joint
public import PeriodBettiModel.Transport

@[expose] public section

/-!
# The actual geometric pair over a smooth affine base
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


variable [Smooth (affine B).hom]

theorem finite : LocallyOfFiniteType (affine P.Ring).hom := by
  have := P.smooth
  have : LocallyOfFiniteType (projection P).left :=
    (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType) (φ:=CommRingCat.ofHom P.c)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  rw [← (projection P).w]
  infer_instance

def pair : GeometricPeriods.Pair (affine B) where
  X := affine P.Ring
  Y := affine (Marks.Ring B m)
  p := projection P
  i := inclusion M
  finite := finite
  degree := 1
  stable := stable M

abbrev read (x : Pt B) : (model M).V x ≃ₗ[ℂ] MixedComparison.V (pair M) x :=
  (comparison M).act 1 x

theorem natural {x y : Pt B} (γ : Path x y) (v : (model M).V x) :
    RelativeBetti.Monodromy.forms (pair M) γ (read M x v)=read M y ((model M).move γ v) :=
  (comparison M).along 1 (stable M) (model M).stable γ 1 γ.target v

theorem integral (x : Pt B) (v : (model M).V x) :
    read M x v∈(pair M).lattice.carrier x ↔ v∈RelativeBetti.lattice ((model M).space.pair x) 1 :=
  (comparison M).integral 1 x v


end SharpPeriods.MarkedScheme
