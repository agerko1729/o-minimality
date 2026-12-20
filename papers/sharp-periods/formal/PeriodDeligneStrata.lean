module

public import PeriodDeligneSteps
public import PeriodDeligneClassical

@[expose] public section

/-! # Integral comparison on actual scheme fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneStrata
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open DeligneFamilies DeligneImages GeometricDiagram GeometricStrata RelativeBetti.Geometric
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
   {m:ℕ} {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
open DeligneRealizations
open HodgeWeights (Flag)
open RationalHodge (Agrees)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:Supports p i (range g.left))

open Cycles.Transport (singular)
abbrev induced {P Q:TopPair.{0}} (e:P≅Q) (k:ℕ) := ((singular k).mapIso e).toLinearEquiv
theorem induced_comp {P Q R:TopPair.{0}} (e:P≅Q) (f:Q≅R) (k:ℕ) :
    induced (e≪≫f) k=(induced e k).trans (induced f k) := by
  ext u
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ((singular k).map_comp e.hom f.hom)) u

theorem agrees {P Q:TopPair.{0}} (e:P≅Q) (k:ℕ) :
    Agrees (induced e k).dualMap (RelativeBetti.lattice Q k) (RelativeBetti.lattice P k) :=
  DeligneExcision.exact_lattice e.hom k inferInstance

omit [PureAt p i] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  [Algebra.FiniteType ℂ K] in
theorem moved {s t:Schemes.Point (affine K)} (a:s=t) :
    induced (eqToIso (congrArg (actual p i) a.symm)) k=(move p i k a).symm := by
  subst t
  ext b
  change ((singular k).map (𝟙 _)).hom b=b
  rw [(singular k).map_id]
  rfl

variable (s:Schemes.Point (affine L))
abbrev source := actual p i (specMap (original g s))
def comparison : actual (pr₂ p g) (pullMap p g i) s≅source p i g s :=
  ((pointIso (pr₂ p g) (pullMap p g i) s ≪≫ (geometric p i g).iso s) ≪≫
     (pointIso p i (along g s)).symm) ≪≫ eqToIso (congrArg (actual p i) (same (equality g) s).symm)

omit [PureAt p i] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  [Smooth (affine L).hom] in
theorem compares : (induced (comparison p i g s) k).dualMap=DeligneRealizations.pull p i k g s := by
  unfold comparison
  rw [induced_comp,induced_comp,induced_comp,moved]
  rfl

omit [PureAt p i] in
theorem integral : Agrees (DeligneRealizations.pull p i k g s) (RelativeBetti.lattice (source p i g s) k)
    ((change p i k g h).lattice.carrier s) := by
  rw [←compares]
  exact agrees _ _

end SharpPeriods.DeligneStrata


end

/-! ## Canonical mixed structures on the base change of a pure pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneStrata
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open DeligneFamilies DeligneImages GeometricDiagram GeometricStrata RelativeBetti.Geometric
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
   {m:ℕ} {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
open DeligneRealizations
open HodgeWeights (Flag)
open RationalHodge (Agrees)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:Supports p i (range g.left))

open DeligneGeometry (Mixed)
abbrev oldM (s:Schemes.Point (affine L)) :=
  DelignePairs.mixed (DeligneFiberModels.mark p i (original g s)) k
def mixed (s:Schemes.Point (affine L)) : Mixed ((change p i k g h).lattice.carrier s) :=
  DeligneTransport.identify (DeligneRealizations.pull p i k g s).symm (oldM p i k g s)
     (DeligneTransport.back _ (integral p i k g h s))

theorem forward (s:Schemes.Point (affine L)) :
    (oldM p i k g s).Maps (mixed p i k g h s) (DeligneRealizations.pull p i k g s).toLinearMap :=
  DeligneTransport.inverse (DeligneRealizations.pull p i k g s).symm _
    (RationalHodge.agrees_fractions _ (DeligneTransport.back _ (integral p i k g h s))) _

theorem flags (s:Schemes.Point (affine L)) (j:ℤ) :
    ((oldM p i k g s).W j).map (DeligneRealizations.pull p i k g s).toLinearMap=(mixed p i k g h s).W j ∧
    ((oldM p i k g s).F j).map (DeligneRealizations.pull p i k g s).toLinearMap=(mixed p i k g h s).F j := by
  have a := (forward p i k g h s).strict j
  erw [LinearEquiv.range,inf_top_eq,inf_top_eq] at a
  exact a.symm

abbrev weight (j:ℤ) : Flag (change p i k g h) := fun s => (mixed p i k g h s).W j
abbrev hodge (t:ℤ) : Flag (change p i k g h) := fun s => (mixed p i k g h s).F t

variable [IsDomain L] (P:Frame (data p i R k) (algebraMapOf g))
theorem adapted :
    DeligneSteps.weight P (DeligneRealizations.link p i R E k) (equality g) h=weight p i k g h ∧
    DeligneSteps.hodge P (DeligneRealizations.link p i R E k) (equality g) h=hodge p i k g h := by
  constructor
  · funext j s
    erw [DeligneSteps.weight,DeligneRealizations.identifies]
    exact (flags p i k g h s j).1
  funext t s
  erw [DeligneSteps.hodge,DeligneRealizations.identifies]
  exact (flags p i k g h s t).2

omit [IsDomain L] in
include R in
theorem bounds (s:Schemes.Point (affine L)) :
    DeligneEffective.Effective (mixed p i k g h s) ∧ (mixed p i k g h s).W k=⊤ := by
  let T := data p i R k (original g s)
  have a : (oldM p i k g s).W (-1)=⊥ := T.effective.negative
  have b : (oldM p i k g s).F 0=⊤ := T.effective.zero
  have c : (oldM p i k g s).W k=⊤ := T.top
  refine ⟨⟨?_,?_⟩,?_⟩
  · erw [←(flags p i k g h s _).1,a,Submodule.map_bot]
    rfl
  · erw [←(flags p i k g h s _).2,b,Submodule.map_top,LinearEquiv.range]
    rfl
  erw [←(flags p i k g h s _).1,c,Submodule.map_top,LinearEquiv.range]
  rfl

end SharpPeriods.DeligneStrata


end

/-! ## Stratification with intrinsic mixed variation on all fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneStrata
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open DeligneFamilies DeligneImages GeometricDiagram GeometricStrata RelativeBetti.Geometric
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
   {m:ℕ} {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
open DeligneRealizations
open HodgeWeights (Flag)
open RationalHodge (Agrees)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:Supports p i (range g.left))

section
variable {S':Space} [Smooth S'.hom] {A:GeometricPeriods.Pair S'}
abbrev Structure (A:GeometricPeriods.Pair S') := ∀x,Mixed (A.lattice.carrier x)
abbrev W (M:Structure A) (j:ℤ) : Flag A := fun x => (M x).W j
abbrev F (M:Structure A) (j:ℤ) : Flag A := fun x => (M x).F j
structure Variation (M:Structure A) : Prop where
  effective : ∀x,DeligneEffective.Effective (M x)
  top : ∀x,(M x).W A.degree=⊤
  joint : ∀ d (N:PerversePeriods.Realization A d) j t,
    HodgeFlags.Step N.image (W M j⊓F M t) ∧
    HodgeFlags.Transverse N.image (W M j⊓F M t) (W M j⊓F M (t-1))
  accepted : ∀ d (N:PerversePeriods.Realization A d) l (w:Fin (l+1)→ℤ),Monotone w →
    MixedFlags.Conditions (W M ∘ w) (F M) N
end

variable [IsDomain L] (P:Frame (data p i R k) (algebraMapOf g))
include P E in
theorem variation : Variation (A:=change p i k g h) (mixed p i k g h) := by
  let Q := DeligneRealizations.link p i R E k
  have a := adapted p i R E k g h P
  have b := bounds p i R k g h
  refine ⟨fun x => (b x).1,fun x => (b x).2,?_,?_⟩
  · intro d N j t
    have c := DeligneSteps.realizes P Q (equality g) h N j t
    simp only [DeligneSteps.joint,Q,a.1,a.2] at c
    exact c
  intro d N l w u
  have c := DeligneSteps.conditions P Q (equality g) h N w u
  simp only [Q,a.1,a.2] at c
  exact c

def Pieces (T:Piece (affine K)) : Prop :=
  ∃(A:GeometricStrata.Site (affine K)) (_:Algebra.IsStandardSmooth ℂ A.R)
    (hs:Smooth A.space.hom) (u:Supports p i A.support),
    @GeometricStrata.Site.piece _ A hs=T ∧
    ∀n≤k,Variation (A:=change p i n A.enter u) (mixed p i n A.enter u)
def Result : Prop := ∃ D:Partition (affine K) univ,∀ T∈D.pieces,Pieces p i k T

theorem stratify [Smooth p.left] [Smooth (i≫p).left] [IsSeparated p.left] : Result p i k := by
  obtain ⟨m,C,R,E,D,r⟩ := DeligneRealizations.realize p i k
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨A,a,b,u,y,f⟩ := r t ht
  have : Smooth (affine A.R).hom := b
  have : Algebra.IsStandardSmooth ℂ A.R := a
  refine ⟨A,a,b,u,y,fun n hn => ?_⟩
  obtain ⟨B,_⟩ := f n hn
  exact variation p i R E n A.enter u B

structure Claims : Prop where
  strata : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i] (k:ℕ)
    [Smooth p.left] [Smooth (i≫p).left] [IsSeparated p.left],Result p i k
theorem verified : Claims := ⟨@stratify⟩

end SharpPeriods.DeligneStrata
