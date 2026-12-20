module

public import PeriodPureActions.Integration
public import PeriodPureHyperScheme

@[expose] public section

/-! # Regular maps obtained by gluing two compatible affine formulas -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes PureAtlas PureHyperScheme
variable {X Y : Space} {R A : Type} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {u v : R →ₐ[ℂ] A} (F : Two X u v)

variable (a b : affine R ⟶ Y) (eq : specMap u ≫ a = specMap v ≫ b)

include eq in
theorem joint {Z : Scheme} (f g : Z ⟶ (affine R).left)
    (e : f ≫ F.l.left = g ≫ F.r.left) : f ≫ a.left = g ≫ b.left := by
  have h : range (f ≫ F.l.left) ⊆ range F.o.left := by
    rw [F.joint]
    rintro _ ⟨s,rfl⟩
    refine ⟨⟨f s,rfl⟩,g s,?_⟩
    rw [e];rfl
  let w := IsOpenImmersion.lift F.o.left (f ≫ F.l.left) h
  have hl : w ≫ F.o.left = f ≫ F.l.left := IsOpenImmersion.lift_fac ..
  have fw : w ≫ (specMap u).left = f := by
    apply (cancel_mono F.l.left).mp
    rw [Category.assoc,←Over.comp_left,F.wl,hl]
  have gw : w ≫ (specMap v).left = g := by
    apply (cancel_mono F.r.left).mp
    rw [Category.assoc,←Over.comp_left,F.wr,hl,e]
  rw [←fw,←gw,Category.assoc,Category.assoc,←Over.comp_left,←Over.comp_left,eq]

def sides : Bool → (affine R ⟶ Y) := fun j => if j then a else b

include eq in
theorem agree {Z : Scheme} (f g : Z ⟶ (affine R).left) (i j : Bool)
    (e : f ≫ (side F i).left = g ≫ (side F j).left) :
    f ≫ (sides a b i).left = g ≫ (sides a b j).left := by
  cases i <;> cases j
  · rw [(cancel_mono F.r.left).mp e]
  · exact (joint F a b eq g f e.symm).symm
  · exact joint F a b eq f g e
  rw [(cancel_mono F.l.left).mp e]

include eq in
theorem glue : ∃! t : X ⟶ Y,F.l ≫ t = a ∧ F.r ≫ t = b := by
  let U := opens F
  let f (i : U.I₀) : U.X i ⟶ Y.left := (sides a b i).left
  have he (i j : U.I₀) : pullback.fst (U.f i) (U.f j) ≫ f i =
      pullback.snd (U.f i) (U.f j) ≫ f j :=
    agree F a b eq _ _ i j pullback.condition
  let g := U.glueMorphisms f he
  have h (i : U.I₀) : U.f i ≫ g = f i := U.ι_glueMorphisms f he i
  let t : X ⟶ Y := Over.homMk g (by
    apply U.hom_ext
    intro i
    rw [←Category.assoc,h]
    exact (sides a b i).w.trans (side F i).w.symm)
  refine ⟨t,⟨Over.OverMorphism.ext (h true),Over.OverMorphism.ext (h false)⟩,?_⟩
  intro v e
  apply Over.OverMorphism.ext
  refine U.hom_ext _ _ fun i => ?_
  change U.f i ≫ v.left = U.f i ≫ g
  rw [h]
  cases i
  · exact congrArg Over.Hom.left e.2
  exact congrArg Over.Hom.left e.1

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes PureAtlas PureHyperScheme
variable {X Y : Space} {R A : Type} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {u v : R →ₐ[ℂ] A} (F : Two X u v)
variable {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    {w e : B →ₐ[ℂ] C} (G : Two Y w e)

theorem point_unique (p q : X ⟶ affine ℂ) : p=q := by
  have t : (affine ℂ).hom = 𝟙 _ := Spec.map_id _
  have v := p.w.trans q.w.symm
  rw [t,Category.comp_id,Category.comp_id] at v
  exact Over.OverMorphism.ext v

theorem unmarked [IsEmpty X.left] (f g : X ⟶ Y) : f=g :=
  Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext f.left g.left)

/-- A regular map given by homomorphisms on both affine charts and their overlap. -/
structure Maps (u v : R →ₐ[ℂ] A) (w e : B →ₐ[ℂ] C) where
  west : B →ₐ[ℂ] R
  east : B →ₐ[ℂ] R
  joint : C →ₐ[ℂ] A
  l : u.comp west = joint.comp w
  r : v.comp east = joint.comp e

namespace Maps
variable (M : Maps u v w e)

theorem exists_map : ∃! t : X ⟶ Y,F.l ≫ t = specMap M.west ≫ G.l ∧ F.r ≫ t = specMap M.east ≫ G.r := by
  apply glue
  rw [←Category.assoc,←Category.assoc,←spec_comp,←spec_comp,M.l,M.r,spec_comp,spec_comp,
    Category.assoc,Category.assoc,G.wl,G.wr]

def scheme : X ⟶ Y := (exists_map F G M).exists.choose

theorem left : F.l ≫ M.scheme F G = specMap M.west ≫ G.l := (exists_map F G M).exists.choose_spec.1
theorem right : F.r ≫ M.scheme F G = specMap M.east ≫ G.r := (exists_map F G M).exists.choose_spec.2
theorem middle : F.o ≫ M.scheme F G = specMap M.joint ≫ G.o := by
  rw [←F.wl,Category.assoc,left,←Category.assoc,←spec_comp,M.l,spec_comp,Category.assoc,G.wl]

theorem range_into {P Q : Space} (s : P ⟶ X) (t : Q ⟶ Y) (r : P ⟶ Q)
    (h : s ≫ M.scheme F G = r ≫ t) : MapsTo (M.scheme F G).left (range s.left) (range t.left) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨r.left x,congrArg (fun a : P ⟶ Y => a.left x) h.symm⟩

variable {X' Y' : Space} (p : X ⟶ affine ℂ) (q : Y ⟶ affine ℂ)
  (a : X' ⟶ X) (b : Y' ⟶ Y) (t : X' ⟶ Y') (z : a ≫ M.scheme F G = t ≫ b)

def named : CoverMap q b G.cover p a F.cover (AlgHom.id ℂ ℂ) where
  proj := M.scheme F G
  rel := t
  slot := point_unique _ _
  pair := z
  inside i := by
    fin_cases i
    · exact range_into F G M _ _ _ (left F G M)
    exact range_into F G M _ _ _ (right F G M)

end Maps
end SharpPeriods.PureActions
