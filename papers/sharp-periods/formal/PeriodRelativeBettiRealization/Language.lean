module

public import PeriodRelativeBettiRealization.Reduction
public import PeriodGeometricGlobal.Language

@[expose] public section

/-!
# The rational Riemann–Hilbert period language on smooth algebraic strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard


open Set SharpLN.Filtration SharpLN.LN Converse

/-- Take all regular left modules realizing the indicated rational
perverse cohomology. The shift is the complex dimension of the
smooth finite-type stratum. -/
def all : Selection := fun {S _ P} D => CompactSpace S.left ∧
  ∃ d : ℕ, SmoothOfRelativeDimension d S.hom ∧ ∃ E : Realization P d, E.image = D

/-- Take only the constructed left module, and only on smooth
affine strata of pure dimension. -/
def affine : Selection := fun {S _ P} D => IsAffine S.left ∧
  ∃ d : ℕ, SmoothOfRelativeDimension d S.hom ∧ (canonical P d).image = D

def periods : Assignment := GeometricScalar.language all
def constructed : Assignment := GeometricScalar.language affine

structure Choice (R : Selection) : Prop where
  regular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P}, R D → RegularSingular D.F
  available : Available R

theorem all_choice : Choice all where
  regular := by rintro _ _ _ _ ⟨_,_,_,E,rfl⟩; exact E.regular
  available := fun d hd P => ⟨canonical P d,inferInstance,d,hd,canonical P d,rfl⟩

theorem affine_choice : Choice affine where
  regular := by rintro S _ P _ ⟨_,d,_,rfl⟩; exact (canonical P d).regular
  available := fun d hd P => ⟨canonical P d,inferInstance,d,hd,rfl⟩

namespace Choice
variable {R : Selection} (h : Choice R)
include h

theorem included : Included (GeometricScalar.language R) GeometricScalar.periods := by
  apply of_atoms
  rintro _ _ _ _ ⟨_,_,D,hd,W,a,f,hb⟩
  have e : Included GeometricScalar.periods GeometricScalar.periods := fun _ _ ha => ha
  exact e.atom ⟨rfl,rfl,.scalar D (h.regular hd) W a f hb⟩

theorem equivalent (n : ℕ) (X : Set (RealSpace n)) :
    Def (GeometricScalar.language R) X ↔ Def GeometricScalar.periods X :=
  ⟨h.included n X,(Available.contains h.available) n X⟩

theorem scope : Common.Scope (GeometricScalar.language R) :=
  GeometricScalar.scope.of_equivalent (Available.contains h.available) h.included

theorem estimates : LocalPeriods.LocalClass.Conclusion (GeometricScalar.language R) :=
  LocalPeriods.LocalClass.conclusion h.scope

end Choice

theorem equivalent (n : ℕ) (X : Set (RealSpace n)) :
    Def constructed X ↔ Def periods X :=
  (affine_choice.equivalent n X).trans (all_choice.equivalent n X).symm

theorem graphs {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (D : Realization P d) {k v : ℕ} {U : Locus.Domain S k} {a : Reading P k v}
    {f : RealSpace k → Hodge.Vec v} (ha : D.image.Algebraic U a) (hb : Branch P U a f) :
    Def constructed (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) := by
  apply Available.contains affine_choice.available
  exact GeometricScalar.graph D.image (GeometricScalar.reads GeometricComparison.regular) D.regular ha hb

theorem estimates : LocalPeriods.LocalClass.Conclusion periods := all_choice.estimates

theorem unconditional : LocalPeriods.LocalClass.Conclusion constructed := affine_choice.estimates

end SharpPeriods.PerversePeriods
