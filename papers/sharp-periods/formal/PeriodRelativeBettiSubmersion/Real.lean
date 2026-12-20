module

public import PeriodRelativeBettiSubmersion.Refine
public import PeriodSchemes.Near
public import PeriodSchemes.Embedding

@[expose] public section

/-!
# Real coordinates for the Čech nerve of a scheme morphism
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Function Topology CategoryTheory AlgebraicGeometry
open scoped AffineRings Schemes

namespace RealCharts

open Schemes

variable {X Y : Space} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  (E : AffineRings.Affine A) (F : AffineRings.Affine B)

theorem closed : IsClosed (E.locus ⊥) := by
  obtain ⟨s,hs⟩ := E.finite_equations ⊥
  rw [show E.locus ⊥ = {x | ∀ p : s, E.ev x p.val = 0} from
    Set.ext fun x => by simpa only [mem_ofPred_eq,Subtype.forall] using hs x,ofPred_forall]
  exact isClosed_iInter fun p => isClosed_eq (AffineRings.CPoly.eval p.val).smooth.continuous continuous_const

def characters : E.locus ⊥ ≃ₜ Character A :=
  ((E.homeo ⊥).symm.trans (Homeomorph.setCongr (eq_univ_of_forall fun x =>
    show (⊥ : Ideal A) ≤ RingHom.ker x.toRingHom from bot_le))).trans
    (Homeomorph.Set.univ _)

def points : E.locus ⊥ ≃ₜ Point (affine A) := (characters E).trans (affineHomeo A)

theorem coordinates (g : affine B ⟶ affine A) (x : F.locus ⊥) :
    ((points E).symm (along g (points F x))).val = E.pre F (algebraMapOf g) x.val := by
  let y := (points E).symm (along g (points F x))
  have h : specMap (E.point y.2) = specMap ((F.point x.2).comp (algebraMapOf g)) :=
    ((points E).apply_symm_apply _).trans (affine_apply g _)
  change y.val = _
  rw [← E.store_point y.property,spec_inj h,← E.pre_store,F.store_point]

variable [LocallyOfFiniteType Y.hom] (C : Chart Y)

abbrev frame := AffineRings.affine C.ring

abbrev chart : Patch (Point Y) where
  dim := (frame C).dim
  region := (frame C).locus ⊥
  tame := (frame C).described ⊥
  f := C.map ∘ characters (frame C)
  open' := C.embedding.comp (characters (frame C)).isOpenEmbedding

theorem image : range (chart C).f = range C.map := (characters (frame C)).surjective.range_comp C.map

abbrev incidence (f : X ⟶ Y) : (TopCat.of (Point Y)) → (TopCat.of (Point X)) → Prop :=
  fun y x => y = along f x

theorem charted [LocallyOfFiniteType X.hom] (f : X ⟶ Y) : Charted (incidence f) (chart C) := by
  intro y x hx
  change (chart C).f y = along f x at hx
  obtain ⟨J,hJ,g,hg⟩ := near f C x (by rw [← hx,← image]; exact mem_range_self _)
  let U := frame C
  let W := frame J
  refine ⟨chart J,by rw [image]; exact hJ,U.pre W (algebraMapOf g),U.pre_poly W _,fun v w => ?_⟩
  have he : along f ((chart J).f w) = along C.enter (along g (points W w)) := by
    change (points W w ≫ J.enter) ≫ f = (points W w ≫ g) ≫ C.enter
    rw [Category.assoc,Category.assoc,hg]
  change along C.enter (points U v) = along f ((chart J).f w) ↔ v.val = _
  rw [he,(along_embedding _).injective.eq_iff,← coordinates U W g w]
  exact ((points U).eq_symm_apply).symm.trans Subtype.ext_iff

end RealCharts

end SharpPeriods.Hyperdescent
