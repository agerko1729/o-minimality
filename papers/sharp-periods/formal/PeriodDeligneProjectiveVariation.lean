module

public import PeriodDeligneMarkedFiber

@[expose] public section

/-! # Unconditional fiber properties from the absolute projective geometry -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveVariation
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

def Fibers := ∀x:K→ₐ[ℂ]ℂ,Profile (XAt p x)
variable [IsFinite (i≫p).left] [Etale (i≫p).left] (a:Fibers p)
include a in
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [Algebra.FiniteType ℂ K] [IsClosedImmersion i.left] in
theorem pure : PureAt p i :=
  {ambient:=fun x => (a x).pure,marked:=fun x => (DeligneClassical.finite (i≫p) x).pure}
variable [PureAt p i] (x:K→ₐ[ℂ]ℂ)
abbrev marking := DelignePairs.mark (DeligneFiberModels.mark p i x)
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [Algebra.FiniteType ℂ K] [PureAt p i]
    [Etale (i≫p).left] [IsClosedImmersion i.left] in
theorem finite : (marking p i x).Finite := by
  have : IsFinite (YAt p i x).hom := inferInstanceAs (IsFinite (Limits.pullback.snd (i≫p).left (specMap x).left))
  change (range (along (DeligneFiberModels.mark p i x))).Finite
  rw [←image_univ]
  exact (DeligneClassical.points _).image _
abbrev intrinsic (k:ℕ) := DelignePairs.mixed (DeligneFiberModels.mark p i x) k
include a in
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [Algebra.FiniteType ℂ K] [Etale (i≫p).left] in
theorem original : First (X:=DeligneProfiles.Top (XAt p x)) (U:=marking p i x) (intrinsic p i x 1) ∧
    ∀k≠1,Other (X:=DeligneProfiles.Top (XAt p x)) (U:=marking p i x) (intrinsic p i x k) := by
  have s (k:ℕ) := DelignePureAbsolute.identifies (DeligneFiberModels.mark p i x) (finite p i x) k
  simp only [intrinsic,←s]
  exact DeligneMarkedFiber.verified.fiber _ (finite p i x) (a x)

end SharpPeriods.DeligneProjectiveVariation


end

/-! ## Polarizations on the actual base-changed stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveVariation
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

variable [PureAt p i] (k:ℕ)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:Supports p i (range g.left))

abbrev P := change p i k g h
abbrev M : Structure (P p i k g h) := mixed p i k g h
variable (x:Point (affine L))
theorem identifies : (oldM p i k g x).Maps (M p i k g h x)
    ((DeligneStrata.induced (comparison p i g x) k).dualMap.toLinearMap) := by
  rw [compares]
  exact forward p i k g h x

variable [IsFinite (i≫p).left] (s:Fibers p)
include s in
theorem first : First (U:=DeligneRelativeCup.marks (P p i 1 g h) x) (M p i 1 g h x) := by
  let f := comparison p i g x
  have a := (original p i s (DeligneRealizations.original g x)).1
  exact First.push (X:=DeligneProfiles.Top (XAt p (DeligneRealizations.original g x)))
    (U:=marking p i (DeligneRealizations.original g x)) (Y:=DeligneRelativeCup.ambient (P p i 1 g h) x)
    (T:=DeligneRelativeCup.marks (P p i 1 g h) x) (M:=oldM p i 1 g x) (N:=M p i 1 g h x) f (identifies p i 1 g h x) a
include s in
theorem other (v:k≠1) : Other (k:=k) (U:=DeligneRelativeCup.marks (P p i k g h) x) (M p i k g h x) := by
  let f := comparison p i g x
  have a := (original p i s (DeligneRealizations.original g x)).2 k v
  exact Other.push (X:=DeligneProfiles.Top (XAt p (DeligneRealizations.original g x)))
    (U:=marking p i (DeligneRealizations.original g x)) (Y:=DeligneRelativeCup.ambient (P p i k g h) x)
    (T:=DeligneRelativeCup.marks (P p i k g h) x) (M:=oldM p i k g x) (N:=M p i k g h x) f (identifies p i k g h x) a

variable [Etale (i≫p).left]
omit [PureAt p i] [Algebra.Smooth ℂ L] in
theorem covered : IsCoveringMap (DeligneMarkedMotion.toBase (P p i k g h)) := by
  let b := pr₂ (i≫p) g
  have : IsFinite b.left := inferInstanceAs (IsFinite (Limits.pullback.snd (i≫p).left g.left))
  have : Etale b.left := inferInstanceAs (Etale (Limits.pullback.snd (i≫p).left g.left))
  have : IsSeparated (affine L).hom := inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℂ L))))
  have : Smooth (pull (i≫p) g).hom := by rw [←b.w];infer_instance
  have : IsSeparated (pull (i≫p) g).hom := by rw [←b.w];infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace b.left
  change IsCoveringMap (along (pullMap p g i≫pr₂ p g))
  rw [pullMap_snd]
  exact (BoundaryCover.finiteCover b).covering
end SharpPeriods.DeligneProjectiveVariation


end

/-! ## One stratification for all prescribed degrees and all regular realizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveVariation
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

variable [PureAt p i] (k:ℕ)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:Supports p i (range g.left))

structure Systems : Prop where
  variation : ∀n≤k,Variation (M p i n g h)
  first : 1≤k → DeligneSystems.Realized (M p i 1 g h) 0 2
  other : ∀n≤k,n≠1 → DeligneSystems.Admissible (M p i n g h) n 1

def Pieces (T:Piece (affine K)) : Prop :=
  ∃(A:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ A.R)
    (hs:Smooth A.space.hom) (u:Supports p i A.support),
    @Site.piece _ A hs=T ∧ Systems p i k A.enter u
def Result : Prop := ∃D:Partition (affine K) univ,∀T∈D.pieces,Pieces p i k T

variable [IsFinite (i≫p).left] [Etale (i≫p).left] (s:Fibers p)
include s in
theorem systems (v:∀n≤k,Variation (M p i n g h)) : Systems p i k g h where
  variation := v
  first b := DeligneMarkedFiber.marked (P p i 1 g h) _ (v 1 b)
    (fun x => first p i g h x s) (covered p i 1 g h)
  other n b e := DeligneMarkedFiber.single (P p i n g h) _ (v n b) (fun x => other p i n g h x s e)

variable [Smooth p.left] [IsSeparated p.left]
include s in
theorem stratify : Result p i k := by
  obtain ⟨D,w⟩ := DeligneStrata.stratify p i k
  refine ⟨D,fun T hT => ?_⟩
  obtain ⟨A,a,b,c,t,v⟩ := w T hT
  have : Smooth (affine A.R).hom := b
  have : Algebra.IsStandardSmooth ℂ A.R := a
  exact ⟨A,a,b,c,t,systems p i k A.enter c s v⟩

end SharpPeriods.DeligneProjectiveVariation


end

/-! ## Fiberwise inputs without any assumed Hodge data on the marked locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveVariation
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

def Conclusion (k:ℕ) := ∃a:PureAt p i, @Result _ _ _ _ _ _ _ _ p i _ a k
variable [IsFinite (i≫p).left] [Etale (i≫p).left] [Smooth p.left] [IsSeparated p.left]
theorem result (s:Fibers p) (k:ℕ) : Conclusion p i k := by
  have a := pure p i s
  exact ⟨a,stratify p i k s⟩

structure Claims : Prop where
  stratify : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]
    [IsFinite (i≫p).left] [Etale (i≫p).left] [Smooth p.left] [IsSeparated p.left],
    Fibers p → ∀k,Conclusion p i k
theorem verified : Claims := ⟨@result⟩

end SharpPeriods.DeligneProjectiveVariation
