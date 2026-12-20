module

public import PeriodDiagramStack.Base

@[expose] public section

/-!
# Affine coordinate rings and their relative arrows on the simplicial ladder
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram DiagramCover Hyperdescent Hyperdescent.Stack
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]
variable {N : ℕ} (M : Resolution S N)

structure Layout where
  R : (shape G N).Node → Type
  [ring : ∀ j, CommRing (R j)]
  [alg : ∀ j, Algebra ℂ (R j)]
  [smooth : ∀ j, Algebra.Smooth ℂ (R j)]
  iso : ∀ j, affine (R j) ≅ (ladder S M).term j

attribute [instance] Layout.ring Layout.alg Layout.smooth

def standard : Layout S M where
  R j := (whole ((ladder S M).term j)).ring
  smooth _ := Pair.whole_smooth _
  iso _ := Pair.wholeIso _

namespace Layout

variable {S M} (A : Layout S M) {j l m : (shape G N).Node}

def param (j) : K →ₐ[ℂ] A.R j := algebraMapOf ((A.iso j).hom ≫ parameter S M j)

instance instBase (j) : Algebra K (A.R j) := (A.param j).toRingHom.toAlgebra
instance tower (j) : IsScalarTower ℂ K (A.R j) := IsScalarTower.of_algebraMap_eq fun z =>
  ((A.param j).commutes z).symm

def pull (g : (ladder S M).term l ⟶ (ladder S M).term j) : A.R j →ₐ[ℂ] A.R l :=
  algebraMapOf ((A.iso l).hom ≫ g ≫ (A.iso j).inv)

theorem pull_spec (g : (ladder S M).term l ⟶ (ladder S M).term j) :
    specMap (A.pull g) = (A.iso l).hom ≫ g ≫ (A.iso j).inv := spec_recover _

theorem pull_comp (g : (ladder S M).term l ⟶ (ladder S M).term j)
    (h : (ladder S M).term m ⟶ (ladder S M).term l) :
    (A.pull h).comp (A.pull g) = A.pull (h ≫ g) := by
  apply spec_inj
  simp only [spec_comp,pull_spec,Category.assoc,Iso.inv_hom_id_assoc]

def Preserves (g : (ladder S M).term l ⟶ (ladder S M).term j) :=
  g ≫ parameter S M j = parameter S M l

theorem pull_param (g : (ladder S M).term l ⟶ (ladder S M).term j) (h : Preserves (M := M) g) :
    (A.pull g).comp (A.param j) = A.param l := by
  apply spec_inj
  unfold Preserves at h
  simp only [spec_comp,param,spec_recover,pull_spec,Category.assoc,Iso.inv_hom_id_assoc,h]

def relative (g : (ladder S M).term l ⟶ (ladder S M).term j) (h : Preserves (M := M) g) : A.R j →ₐ[K] A.R l :=
  {(A.pull g).toRingHom with commutes' x := DFunLike.congr_fun (A.pull_param g h) x}

def edge (j l) (e : (shape G N).Edge j l) : A.R j →ₐ[K] A.R l :=
  A.relative ((ladder S M).arrow j l e) (arrow_parameter S M _ _ e)

end Layout

end SharpPeriods.DiagramStack
