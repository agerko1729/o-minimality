module

public import PeriodDeligneFiberChange

@[expose] public section

/-! # Curve and projective-space fibers under arbitrary changes of base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedModel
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

variable {X Y:Space}
theorem isomorphic (e:Y≅X) (u:Standard X) : Standard Y := by
  cases u with
  | linear f => exact .linear (f≪≫e.symm)
  | curve a b c =>
    obtain ⟨m,f,h⟩ := a.presentation
    have : IsIso e.hom.left := inferInstance
    have : IsIso e.inv.left := inferInstance
    refine .curve ⟨m,e.hom≫f,inferInstanceAs (IsClosedImmersion (e.hom.left≫f.left))⟩
      (AlgebraicGeometry.IsIntegral.of_isIso e.inv.left) ?_
    rw [←e.hom.w]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (e.hom.left≫X.hom))

variable (A:Family K)
class Eligible : Prop where
  standard : ClassicalFibers A.p
  finite : ∀x,(A.mark x).Finite
variable [Eligible A]
instance pure (x:Character K) : Pure (A.top x) :=
  (DeligneProjectiveCurves.profile (Eligible.standard (A:=A) x)).pure
def mixed (k:ℕ) : A.MixedAt k := fun x => DeligneMarked.mixed (Eligible.finite (A:=A) x) k

omit [Algebra.FiniteType ℂ K] in
theorem agrees (k:ℕ) [DeligneFamilies.PureAt A.p A.i] : mixed A k=A.fibered k :=
  funext fun x => DelignePureAbsolute.identifies _ (Eligible.finite (A:=A) x) k
omit [Algebra.FiniteType ℂ K] in
theorem finite : FiniteFibers (A.i≫A.p) := by
  intro x
  rw [←spec_recover x]
  let z := algebraMapOf x
  have t := (Eligible.finite (A:=A) z).image (along (inclusion A.p (specMap z)))
  refine (t.preimage (along_inj A.i).injOn).subset ?_
  intro y hy
  have e : along A.p (along A.i y)=specMap z := by
    change along (A.i≫A.p) y=specMap z at hy
    rw [along_comp] at hy
    exact hy
  obtain ⟨b,hb⟩ := (fiber_range _ _).superset e
  refine ⟨b,(fiber_mem ..).mpr ?_,hb⟩
  rw [hb]
  exact mem_range_self y

end SharpPeriods.DeligneMarkedModel


end

/-! ## The reduced-point structure on restricted scheme pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedModel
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

variable (A:Family K) {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
  (g:affine L⟶affine K)
abbrev restrict : Family L :=
  let R := Hypercover.FiniteSpace.fiber (X:=⟨A.X⟩) (Y:=⟨affine L⟩) (Z:=⟨affine K⟩) A.p g
  {X:=pull A.p g,Y:=pull (A.i≫A.p) g,finite:=R.finite,compact:=R.compact,p:=pr₂ A.p g,i:=pullMap A.p g A.i}

open DeligneRealizations (original)
abbrev fiber (x:Point (affine L)) : Schemes.fiber (pr₂ A.p g) x ≅ A.top (original g x) :=
  DeligneFiberChange.iso _ _ _ _ (DeligneImages.same (DeligneRealizations.equality g) x)
abbrev marking (x:Point (affine L)) := DeligneFiberChange.mark A.p g A.i x
omit [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L]
variable [Eligible A]
theorem marked (x:Point (affine L)) : (marking A g x).Finite := by
  let q := fiber A g x
  have : IsIso q.hom.left := inferInstance
  exact ((Eligible.finite (A:=A) (original g x)).preimage (along_inj q.hom).injOn).subset
    (DeligneFiberChange.maps _ _ _ _ _ _)
theorem standard (x:Point (affine L)) : Standard (Schemes.fiber (pr₂ A.p g) x) :=
  isomorphic (fiber A g x) (Eligible.standard (A:=A) (original g x))
instance : Eligible (restrict A g) where
  standard x := standard A g (specMap x)
  finite x := marked A g (specMap x)

variable (x:Point (affine L))
instance actualPure : Pure (Schemes.fiber (pr₂ A.p g) x) := (DeligneProjectiveCurves.profile (standard A g x)).pure
abbrev actualMixed (k:ℕ) := DeligneMarked.mixed (marked A g x) k

end SharpPeriods.DeligneMarkedModel


end

/-! ## Comparison with the mixed structure of the original marked complex fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedModel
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

variable (A:Family K) [Eligible A] {L:Type} [CommRing L] [Algebra ℂ L]
  [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:A.supports (range g.left)) (k:ℕ) (x:Point (affine L))

abbrev structureOn := A.mixed g h k (mixed A k)
theorem computes : structureOn A g h k x=actualMixed A g x k := by
  let B := DeligneFiberChange.maps A.p g A.i x _ (DeligneImages.same (DeligneRealizations.equality g) x)
  have a : (mixed A k (DeligneRealizations.original g x)).Maps (actualMixed A g x k) (A.transfer g k x).toLinearMap := by
    rw [Family.transfer,←DeligneStrata.compares]
    change Mixed.Maps _ _ (RelativeBetti.pull k (DeligneStrata.comparison _ _ _ _).hom)
    rw [show (DeligneStrata.comparison A.p A.i g x).hom=DeligneMarked.arrow (fiber A g x).hom B from
      DeligneFiberChange.computes ..]
    exact DeligneMarked.natural _ _ _ _ _
  have b := DeligneTransport.comp _ (A.backwards g h k (mixed A k) x) a
  apply Mixed.independent
  · intro j y hy
    have t := b.weight j hy
    change A.transfer g k x ((A.transfer g k x).symm y) ∈ (actualMixed A g x k).W j at t
    exact (A.transfer g k x).apply_symm_apply y ▸ t
  intro j y hy
  have t := b.hodge j hy
  change A.transfer g k x ((A.transfer g k x).symm y) ∈ (actualMixed A g x k).F j at t
  exact (A.transfer g k x).apply_symm_apply y ▸ t

def Claims : Prop := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  (A:Family K) [Eligible A] {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:A.supports (range g.left)) (k:ℕ) (x:Point (affine L)),
  structureOn A g h k x=actualMixed A g x k
theorem verified : Claims := @computes

end SharpPeriods.DeligneMarkedModel
