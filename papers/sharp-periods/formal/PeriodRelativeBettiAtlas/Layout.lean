module

public import PeriodRelativeBettiAtlas.Whole
public import PeriodRelativeBettiResolve.Classes
public import PeriodAlgebraicBundleDiagram.Rings

@[expose] public section

/-!
# Writing the positive terms and arrows over an affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes AffineRings

variable {K : Type} [CommRing K] [Algebra ℂ K] {N : ℕ} {X Y : Space} {i : Y ⟶ X}
  (C : Hypercover.Pair i N N) (p : X ⟶ affine K)

structure Layout (C : Hypercover.Pair i N N) (_p : X ⟶ affine K) where
  R : (shape N).Node → Type
  [ring : ∀ j, CommRing (R j)]
  [alg : ∀ j, Algebra ℂ (R j)]
  [smooth : ∀ j, Algebra.Smooth ℂ (R j)]
  iso : ∀ j, affine (R j) ≅ (ladder C.map).term j

attribute [instance] Layout.ring Layout.alg Layout.smooth

def standard : Layout C p where
  R j := (whole ((ladder C.map).term j)).ring
  smooth _ := whole_smooth _
  iso _ := wholeIso _

namespace Layout

variable {C p} (A : Layout C p) {j l m : (shape N).Node}

def param (j) : K →ₐ[ℂ] A.R j := algebraMapOf ((A.iso j).hom ≫ Base.parameter C p j)

instance base (j) : Algebra K (A.R j) := (A.param j).toRingHom.toAlgebra
instance tower (j) : IsScalarTower ℂ K (A.R j) := IsScalarTower.of_algebraMap_eq fun z =>
  ((A.param j).commutes z).symm

def pull (g : (ladder C.map).term l ⟶ (ladder C.map).term j) : A.R j →ₐ[ℂ] A.R l :=
  algebraMapOf ((A.iso l).hom ≫ g ≫ (A.iso j).inv)

theorem pull_spec (g : (ladder C.map).term l ⟶ (ladder C.map).term j) :
    specMap (A.pull g) = (A.iso l).hom ≫ g ≫ (A.iso j).inv := spec_recover _

theorem pull_comp (g : (ladder C.map).term l ⟶ (ladder C.map).term j)
    (h : (ladder C.map).term m ⟶ (ladder C.map).term l) :
    (A.pull h).comp (A.pull g) = A.pull (h ≫ g) := by
  apply spec_inj
  simp only [spec_comp,pull_spec,Category.assoc,Iso.inv_hom_id_assoc]

def Preserves (g : (ladder C.map).term l ⟶ (ladder C.map).term j) :=
  g ≫ Base.parameter C p j = Base.parameter C p l

theorem pull_param (g : (ladder C.map).term l ⟶ (ladder C.map).term j) (h : Preserves (p := p) g) :
    (A.pull g).comp (A.param j) = A.param l := by
  apply spec_inj
  unfold Preserves at h
  simp only [spec_comp,param,spec_recover,pull_spec,Category.assoc,Iso.inv_hom_id_assoc,h]

def relative (g : (ladder C.map).term l ⟶ (ladder C.map).term j) (h : Preserves (p := p) g) : A.R j →ₐ[K] A.R l :=
  {(A.pull g).toRingHom with commutes' x := DFunLike.congr_fun (A.pull_param g h) x}

def edge (j l) (e : (shape N).Edge j l) : A.R j →ₐ[K] A.R l :=
  A.relative ((ladder C.map).arrow j l e) (Base.arrow_parameter C p _ _ e)

end Layout

end SharpPeriods.Hyperdescent.Pair
