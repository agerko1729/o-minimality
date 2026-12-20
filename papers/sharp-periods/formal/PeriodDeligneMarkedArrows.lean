module

public import PeriodDeligneMarkedReduction

@[expose] public section

/-! # Isomorphisms of the ambient schemes and agreement of marked sets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneArrows (Map)

variable {A B:Family K}
structure Iso (A B:Family K) where
  e : A.X≅B.X
  right : e.hom≫B.p=A.p
  equal : marks A=along e.hom ⁻¹' marks B
namespace Iso
variable (s:Iso A B)
def map : Map A B := ⟨s.e.hom,s.right,fun _ hx => s.equal.subset hx⟩
def symm : Iso B A where
  e:=s.e.symm
  right:=by rw [←s.right,CategoryTheory.Iso.symm_hom,CategoryTheory.Iso.inv_hom_id_assoc]
  equal:=by
    rw [s.equal,←preimage_comp,←along_comp,CategoryTheory.Iso.symm_hom,s.e.inv_hom_id]
    exact Set.ext fun x => by simp [along]
variable (x:Point (affine K))
omit [Algebra.FiniteType ℂ K]
theorem inverse : s.map.arrow.map x≫s.symm.map.arrow.map x=𝟙 _ := by
  apply Cycles.Transport.pair_ext
  ext z
  apply Subtype.ext
  change (z.val≫s.e.hom)≫s.e.inv=z.val
  simp
instance : IsIso (s.map.arrow.pair x) := by
  have : IsIso (s.map.arrow.map x) := ⟨⟨s.symm.map.arrow.map x,s.inverse x,s.symm.inverse x⟩⟩
  unfold BoundaryPinching.Arrow.pair
  infer_instance
theorem bijective (k:ℕ) : Bijective (RelativeBetti.pull k (s.map.arrow.pair x)) :=
  (DeligneStrata.induced (asIso (s.map.arrow.pair x)) k).dualMap.bijective
end Iso

end SharpPeriods.DeligneMarkedArrows


end

/-! ## The induced horizontal integral map respects the two intrinsic filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneArrows (Map)
variable {N:Type} [CommRing N] [Algebra ℂ N] [Algebra.Smooth ℂ N] [Smooth (affine N).hom]
  {A:Family K} {B:Family L} {g:affine N⟶affine K} {t:affine N⟶affine L}
  (u:A.supports (range g.left)) (v:B.supports (range t.left)) (k:ℕ)

variable (f:Map (restrict B t) (restrict A g))
def map : BoundaryProjection.Map (A.into g u k) (B.into t v k) where
  cycle := f.arrow.push k
  along γ _ _ a := f.arrow.travels γ k a
variable [Eligible A] [Eligible B]
theorem respects : DeligneDescentFlags.Maps (map u v k f) (structureOn A g u k) (structureOn B t v k) := by
  intro x
  erw [computes,computes]
  change (actualMixed A g x k).Maps (actualMixed B t x k) (RelativeBetti.pull k (f.arrow.pair x))
  rw [f.computes]
  exact DeligneMarked.natural (marked A g x) (marked B t x) (f.fiber x) _ k
variable (s:Iso (restrict B t) (restrict A g))
theorem sub : DeligneSubflags.Sub (map u v k s.map) (structureOn A g u k) (structureOn B t v k) :=
  ⟨fun x => (s.bijective x k).injective,respects u v k s.map⟩
open DeligneSubquotient (Has Both)
include s in
theorem results {d l:ℕ} :
    (Has (structureOn B t v k) d l → Has (structureOn A g u k) d l) ∧
    (Both (structureOn B t v k) d l → Both (structureOn A g u k) d l) :=
  ⟨DeligneSubquotient.sub (sub u v k s) le_rfl,DeligneSubquotient.subBoth (sub u v k s) le_rfl⟩

end SharpPeriods.DeligneMarkedArrows


end

/-! ## Restriction after a change of marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneArrows (Map)

open DeligneMarkedReduction (Data)
variable {A:Family K} {g:affine L⟶affine K} (D:Data g A)
abbrev model : Family L := DeligneArrows.replace (restrict A g) D.j
instance [Eligible A] : Eligible (model D) where
  standard x := standard A g (specMap x)
  finite x := DeligneProjectiveVariation.finite (pr₂ A.p g) D.j x
abbrev fibers [Eligible A] : DeligneProjectiveVariation.Fibers (model D).p :=
  fun x => DeligneProjectiveCurves.profile (Eligible.standard (A:=model D) x)
instance [Eligible A] : DeligneFamilies.PureAt (model D).p (model D).i :=
  DeligneProjectiveVariation.pure (pr₂ A.p g) D.j (fibers D)
variable {N:Type} [CommRing N] [Algebra ℂ N] [Algebra.FiniteType ℂ N] (t:affine N⟶affine L)
def comparison : Iso (restrict (model D) t) (restrict A (t≫g)) where
  e := DeligneFiberChange.paste A.p g t
  right := DeligneFiberChange.paste_snd ..
  equal := by
    ext x
    change x∈range (along (pullMap (pr₂ A.p g) t D.j)) ↔
      along (DeligneFiberChange.paste A.p g t).hom x∈range (along (pullMap A.p (t≫g) A.i))
    erw [pull_mem,D.real,pull_mem,pull_mem]
    have e := DeligneFiberChange.paste_fst A.p g t
    have a : along (pr₁ A.p (t≫g)) (along (DeligneFiberChange.paste A.p g t).hom x)=
        along (pr₁ A.p g) (along (pr₁ (pr₂ A.p g) t) x) := by
      unfold along
      erw [Category.assoc,e,Category.assoc]
    rw [a]

end SharpPeriods.DeligneMarkedArrows


end

/-! ## Transfer of graded-polarized systems and boundary admissibility -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedArrows
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneArrows (Map)

open DeligneSubquotient (Has Both)
open DeligneMarkedReduction (Data)
variable {A:Family K} [Eligible A] {g:affine L⟶affine K} (D:Data g A)
 {N:Type} [CommRing N] [Algebra ℂ N] [Algebra.Smooth ℂ N] [Smooth (affine N).hom]
 (t:affine N⟶affine L) (u:A.supports (range (t≫g).left)) (v:(model D).supports (range t.left)) (k:ℕ)

abbrev new := DeligneProjectiveVariation.M (model D).p (model D).i k t v
abbrev old := structureOn A (t≫g) u k
theorem transfer {d l:ℕ} :
    (Has (new D t v k) d l → Has (old t u k) d l) ∧
    (Both (new D t v k) d l → Both (old t u k) d l) := by
  have a := results u v k (comparison D t) (d:=d) (l:=l)
  have e : structureOn (model D) t v k=new D t v k := by
    unfold structureOn
    rw [agrees,Family.agrees]
  rw [e] at a
  exact a
def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
 {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
 {A:Family K} [Eligible A] {g:affine L⟶affine K} (D:Data g A)
 {N:Type} [CommRing N] [Algebra ℂ N] [Algebra.Smooth ℂ N] [Smooth (affine N).hom]
 (t:affine N⟶affine L) (u:A.supports (range (t≫g).left)) (v:(model D).supports (range t.left)) (k d l:ℕ),
    (Has (new D t v k) d l → Has (old t u k) d l) ∧
    (Both (new D t v k) d l → Both (old t u k) d l)
theorem verified : Claims := @transfer

end SharpPeriods.DeligneMarkedArrows
