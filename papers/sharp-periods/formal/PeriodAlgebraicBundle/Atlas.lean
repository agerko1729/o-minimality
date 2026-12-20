module

public import PeriodAlgebraicBundle.Sheaf
public import PeriodSchemes.Intersection
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import PeriodAlgebraicBundle.Implicit

@[expose] public section

/-! # The affine site of a smooth scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

abbrev Op (X : Schemes.Space) := X.left.affineOpens

namespace Op

variable {X : Schemes.Space} (U V : Op X)

abbrev ring := Γ(X.left,U.val)
abbrev sections (M : X.left.Modules) := Γ(M,U.val)
def chart := Schemes.Chart.fromOpen U.val U.property
instance : Algebra ℂ (ring U) := (chart U).algebra

theorem maps : Spec.map (CommRingCat.ofHom (algebraMap ℂ (ring U))) = U.property.fromSpec ≫ X.hom :=
  (chart U).enter.w.symm

def rho (h : V ≤ U) : ring U ⟶ ring V :=
  X.left.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op

theorem commutes (h : V ≤ U) :
    CommRingCat.ofHom (algebraMap ℂ (ring U)) ≫ rho U V h =
    CommRingCat.ofHom (algebraMap ℂ (ring V)) := by
  apply Spec.map_injective
  rw [Spec.map_comp,maps,maps,← Category.assoc,rho,U.property.map_fromSpec V.property]

def res (h : V ≤ U) : ring U →ₐ[ℂ] ring V :=
  {(rho U V h).hom with commutes' z := ConcreteCategory.congr_hom (commutes U V h) z}

instance [Smooth X.hom] : Algebra.Smooth ℂ (ring U) := by
  apply RingHom.smooth_algebraMap.mp
  apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap ℂ (ring U)))).mp
  let hU : IsAffineOpen U.val := U.property
  have e : Smooth (hU.fromSpec ≫ X.hom) := inferInstance
  rw [maps]
  exact e

end Op

end SharpPeriods.AlgebraicBundle


end

/-! ## Standard smooth affine refinements -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Op

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

variable {X : Schemes.Space}

theorem neighborhood (O : X.left.Opens) (x : X.left) (hx : x ∈ O) :
    ∃ U : Op X, x ∈ U.val ∧ U.val ≤ O := by
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVO⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open hx O.2
  exact ⟨⟨V,hV⟩,hxV,hVO⟩

def basic (U : Op X) (f : ring U) : Op X := ⟨X.left.basicOpen f,U.property.basicOpen f⟩

theorem basic_le (U : Op X) (f : ring U) : basic U f ≤ U := X.left.basicOpen_le f

theorem standard [Smooth X.hom] (O : X.left.Opens) (x : X.left) (hx : x ∈ O) :
    ∃ U : Op X, x ∈ U.val ∧ U.val ≤ O ∧ Algebra.IsStandardSmooth ℂ (ring U) := by
  obtain ⟨U,hu,ho⟩ := neighborhood O x hx
  have h : RingHom.Smooth (algebraMap ℂ (ring U)) := RingHom.smooth_algebraMap.mpr inferInstance
  obtain ⟨s,hs,hf⟩ := (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
    h.locally_isStandardSmooth
  rw [← iSup_basicOpen_of_span_eq_top U.val _ hs,Opens.mem_iSup] at hu
  obtain ⟨r,hr⟩ := hu
  obtain ⟨hm,hx'⟩ := Opens.mem_iSup.mp hr
  let V := basic U r
  have hv : V ≤ U := basic_le U r
  let _ := (res U V hv).toRingHom.toAlgebra
  let _ : IsLocalization.Away r (ring V) := U.property.isLocalization_basicOpen r
  have he : (algebraMap (ring U) (ring V)).comp (algebraMap ℂ (ring U)) = algebraMap ℂ (ring V) :=
    RingHom.ext (res U V hv).commutes
  have hi := hf r hm (ring V)
  rw [he] at hi
  exact ⟨V,hx',(show V.val ≤ U.val from hv).trans ho,RingHom.isStandardSmooth_algebraMap.mp hi⟩

end SharpPeriods.AlgebraicBundle.Op


end

/-! ## Finite affine covers with differential coordinates and a basis of sections -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open CategoryTheory AlgebraicGeometry Variation Variation.SmoothBase
open scoped AlgebraicGeometry

variable {X : Schemes.Space} (M : X.left.Modules)

/-- An étale parameter system and a frame are chosen on the same affine open. -/
structure Chart where
  U : Op X
  [standard : Algebra.IsStandardSmooth ℂ (Op.ring U)]
  [nz : Nontrivial (Op.ring U)]
  basis : Frame.Basis M U.val
  n : ℕ
  t : Fin n → (Op.ring U)
  d : Fin n → Derivation ℂ (Op.ring U) (Op.ring U)
  coordinates : Coordinates t d
  Q : Equations (Op.ring U) n

attribute [instance] Chart.standard Chart.nz

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem shrink (O : X.left.Opens) (x : X.left) (hx : x ∈ O) :
    ∃ C : Chart M, x ∈ C.U.val ∧ C.U.val ≤ O := by
  obtain ⟨W,hw,⟨b⟩⟩ := Frame.local_basis M x
  obtain ⟨V,hv,hs,h⟩ := Op.standard (X := X) (O ⊓ W) x ⟨hx,hw⟩
  let _ := Frame.nontrivial hv
  obtain ⟨n,t,d,hc⟩ := standard_coordinates (Op.ring V)
  obtain ⟨Q⟩ := smooth_equations hc
  exact ⟨⟨V,b.restrict (hs.trans inf_le_right),n,t,d,hc,Q⟩,hv,hs.trans inf_le_left⟩

theorem cover_compact (O : X.left.Opens) (hc : IsCompact (O : Set X.left)) :
    ∃ s : Finset (Chart M), (∀ C ∈ s, C.U.val ≤ O) ∧ ∀ x ∈ O, ∃ C ∈ s, x ∈ C.U.val := by
  choose C hC hs using fun x : O => shrink M O x x.property
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x => ((C x).U.val : Set X.left))
    (fun x => (C x).U.val.isOpen) (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hC ⟨x,h⟩⟩)
  refine ⟨t.image C,fun c h => ?_,fun x h => ?_⟩
  · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact hs y
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht h)
  exact ⟨C y,Finset.mem_image_of_mem _ hy,hxy⟩

end SharpPeriods.AlgebraicBundle


end

/-! ## Complex points and values of regular sections -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Op

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} (U V W : Op X)

def locus : Set (Schemes.Point X) := {x | Schemes.origin x ∈ U.val}
def point : (ring U →ₐ[ℂ] ℂ) → Schemes.Point X := (chart U).map

theorem embedding : Topology.IsOpenEmbedding (point U) := (chart U).embedding
theorem range_point : range (point U) = locus U := by
  change range (chart U).map = _
  have he : (chart U).support = U.val := Schemes.Chart.support_open_eq U.val U.property
  rw [Schemes.Chart.image,he]
  rfl

theorem open_locus : IsOpen (locus U) := (range_point U) ▸ (embedding U).isOpen_range

theorem mem (a : ring U →ₐ[ℂ] ℂ) : point U a ∈ locus U := (range_point U) ▸ mem_range_self a

theorem mono (h : V ≤ U) : locus V ⊆ locus U := fun _ hx => h hx

theorem point_res (h : V ≤ U) (p : ring V →ₐ[ℂ] ℂ) : point U (p.comp (res U V h)) = point V p := by
  apply Over.OverMorphism.ext
  change Spec.map (rho U V h ≫ CommRingCat.ofHom p.toRingHom) ≫ U.property.fromSpec =
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫ V.property.fromSpec
  rw [Spec.map_comp,Category.assoc,rho,U.property.map_fromSpec V.property]

def char {x : Schemes.Point X} (hx : x ∈ locus U) : ring U →ₐ[ℂ] ℂ := ((range_point U).symm ▸ hx).choose

theorem point_char {x : Schemes.Point X} (hx : x ∈ locus U) : point U (char U hx) = x :=
  ((range_point U).symm ▸ hx).choose_spec

theorem char_point (a : ring U →ₐ[ℂ] ℂ) : char U (mem U a) = a := (embedding U).injective (point_char ..)

theorem char_res (h : V ≤ U) {x : Schemes.Point X} (hx : x ∈ locus V) :
    (char V hx).comp (res U V h) = char U (mono U V h hx) := by
  apply (embedding U).injective
  rw [point_res,point_char,point_char]

/-- Evaluation extended by zero outside the affine open. -/
def value (a : ring U) (x : Schemes.Point X) := if h : x ∈ locus U then char U h a else 0

theorem value_eq (a : ring U) {x : Schemes.Point X} (hx : x ∈ locus U) : value U a x = char U hx a :=
  dite_eq_left hx

theorem value_res (h : V ≤ U) (a : ring U) {x : Schemes.Point X} (hx : x ∈ locus V) :
    value V (res U V h a) x = value U a x := by
  rw [value_eq _ _ hx,value_eq _ _ (mono U V h hx),← char_res U V h hx]
  rfl

end SharpPeriods.AlgebraicBundle.Op
