module

public import PeriodDeligneMarkedModel

@[expose] public section

/-! # Replacing the marking by a finite étale closed family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedReduction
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

variable {X T U:Space} (p:X⟶affine K) (g:affine L⟶affine K) (t:T⟶affine L)
def splice (R:Reduction (pr₂ (pr₂ p g) t)) : Reduction (pr₂ p (t≫g)) := by
  let e := DeligneFiberChange.paste p g t
  let j := R.i≫e.hom
  have : IsIso e.hom.left := inferInstance
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (R.i.left≫e.hom.left))
  have h : j≫pr₂ p (t≫g)=R.i≫pr₂ (pr₂ p g) t := by rw [show j=R.i≫e.hom from rfl,Category.assoc,DeligneFiberChange.paste_snd]
  have : IsFinite (j≫pr₂ p (t≫g)).left := by rw [h];infer_instance
  have : Etale (j≫pr₂ p (t≫g)).left := by rw [h];infer_instance
  refine ⟨_,j,fun x => ?_⟩
  obtain ⟨y,hy⟩ := R.onto (e.inv.left x)
  refine ⟨y,?_⟩
  change e.hom.left (R.i.left y)=x
  rw [hy]
  exact congrArg (fun v => v.left x) e.inv_hom_id

variable (A:Family K)
structure Data where
  X : Space
  j : X⟶pull A.p g
  [closed : IsClosedImmersion j.left]
  [finite : IsFinite (j≫pr₂ A.p g).left]
  [etale : Etale (j≫pr₂ A.p g).left]
  real : range (along j)=range (along (pullMap A.p g A.i))
attribute [instance] Data.closed Data.finite Data.etale

def provide (R:Reduction (pr₂ (A.i≫A.p) g)) : Data g A := by
  let V := restrict A g
  let j := R.i≫V.i
  have a : j≫V.p=R.i≫pr₂ (A.i≫A.p) g := by
    rw [show j=R.i≫V.i from rfl,Category.assoc,show V.i≫V.p=pr₂ (A.i≫A.p) g from pullMap_snd ..]
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (R.i.left≫V.i.left))
  have : IsFinite (j≫pr₂ A.p g).left := by change IsFinite (j≫V.p).left;rw [a];infer_instance
  have : Etale (j≫pr₂ A.p g).left := by change Etale (j≫V.p).left;rw [a];infer_instance
  have : LocallyOfFiniteType (pull (A.i≫A.p) g).hom := RelativeBetti.IntegralChains.of_closed V.i
  have : LocallyOfFiniteType R.T.hom := RelativeBetti.IntegralChains.of_closed R.i
  have b : Function.Surjective (along R.i) := fun z => (GeometricStrata.lifts R.i z).mpr (R.onto _)
  refine ⟨_,j,?_⟩
  rw [show j=R.i≫V.i from rfl,along_comp,Set.range_comp,b.range_eq,Set.image_univ]

end SharpPeriods.DeligneMarkedReduction


end

/-! ## Existence on a dense open of every integral affine subvariety of the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedReduction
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

variable (A:Family K) [Eligible A] [IsSeparated A.p.left]
  (Q:Site (affine K))
theorem generic : ∃(r:Q.R) (hr:r≠0), Nonempty (Data (Q.shrink r hr).enter A) := by
  let B := restrict A Q.enter
  let p := pr₂ (A.i≫A.p) Q.enter
  have e : B.i≫B.p=p := pullMap_snd ..
  have : LocallyOfFiniteType B.Y.hom := RelativeBetti.IntegralChains.of_closed B.i
  have : CompactSpace B.Y.left := RelativeBetti.IntegralChains.compact B.i
  have : IsSeparated B.p.left := inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left Q.enter.left))
  have : IsSeparated (B.i≫B.p).left := inferInstanceAs (IsSeparated (B.i.left≫B.p.left))
  obtain ⟨r,hr,h⟩ := DeligneMarkedSum.verified (B.i≫B.p) (finite B)
  have v : Nonempty (Reduction (pr₂ p (principal r))) := by rw [←e];exact h r dvd_rfl hr
  have : Algebra.FiniteType ℂ (Away r) := (Q.shrink r hr).finite
  exact ⟨r,hr,⟨provide _ A (splice (A.i≫A.p) Q.enter (principal r) v.some)⟩⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (A:Family K)
  [Eligible A] [IsSeparated A.p.left] (Q:Site (affine K)),
  ∃(r:Q.R) (hr:r≠0),Nonempty (Data (Q.shrink r hr).enter A)
theorem verified : Claims := @generic

end SharpPeriods.DeligneMarkedReduction
