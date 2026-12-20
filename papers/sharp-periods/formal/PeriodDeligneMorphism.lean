module

public import PeriodDeligneSystems
public import PeriodBoundaryProjection.Algebra

@[expose] public section

/-! # Local lifting through a projected algebraic flag -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMorphism
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

variable (D:Image P) (E:Image Q) (m:D.M⟶E.M) (s:f.Reads D E m)
  (W:Flag P)
abbrev sub (U:S.left.Opens) := (sections D W U).map (Map.app m U)
include s in
theorem inside (U:S.left.Opens) : sub D E m W U≤sections E (f.sub W) U := by
  rintro _ ⟨a,ha,rfl⟩
  exact (MixedFlags.mem E _).mpr fun y hy =>
    ⟨_,(MixedFlags.mem D _).mp ha y hy,(s U y hy a).symm⟩
theorem restrict {U V':S.left.Opens} (e:V'≤U) {v:Γ(E.M,U)} (t:v∈sub D E m W U) :
    Stalk.cut E.M e v∈sub D E m W V' := by
  obtain ⟨a,ha,rfl⟩ := t
  exact ⟨_,MixedFlags.restrict D W e ha,(Map.cut m e a).symm⟩
include s in
theorem lifts (r:MixedFlags.Generated D W) (u:MixedFlags.Constant (f.sub W)) (U:Op S)
    (x:Schemes.Point S) (hx:Schemes.origin x∈U.val) :
    ∃(C:Op S) (_:C≤U),Schemes.origin x∈C.val ∧ sections E (f.sub W) C.val=sub D E m W C.val := by
  obtain ⟨J,hy,j,he⟩ := MixedFlags.constant_chart E _ u hx
  have ht : ∀v∈f.sub W x,∃a∈sub D E m W J.U.val,read E x hy a=v := by
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,ha,rfl⟩ := r x J.U hy b hb
    exact ⟨_,⟨a,ha,rfl⟩,s J.U.val x hy a⟩
  obtain ⟨B,ha,hb,hc⟩ := MixedFlags.choose E _ J hy _ (inside f D E m s W _) ht
  have full:B.Full := fun y h => ((he y (B.k h)).trans ha.symm).le
  refine ⟨B.O,le_trans B.k j,hb,le_antisymm ?_ (inside f D E m s W _)⟩
  intro v hv
  obtain ⟨a,rfl⟩ := B.expansion full v hv
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (restrict D E m W B.k (hc i))

end SharpPeriods.DeligneMorphism


end

/-! ## Griffiths transversality on images of constant rank -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMorphism
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

variable {a b:ℤ} (D:PerversePeriods.Realization P a) (E:PerversePeriods.Realization Q b)
  (W T:Flag P)
theorem transverse (w:HodgeFlags.Step D.image W) (t:HodgeFlags.Step D.image T)
    (j:W≤T) (r:HodgeFlags.Transverse D.image W T)
    (u:MixedFlags.Constant (f.sub W)) (v:MixedFlags.Constant (f.sub T)) :
    HodgeFlags.Transverse E.image (f.sub W) (f.sub T) := by
  obtain ⟨m,⟨s,p⟩,_⟩ := f.algebraic D E
  have α := HodgeFlags.realizes D.image W w
  have β := HodgeFlags.realizes D.image T t
  have q := HodgeFlags.lowers D.image W T _ _ r α β
  have l := HodgeFlags.realizes E.image _ (f.step D E w u)
  have k := HodgeFlags.realizes E.image _ (f.step D E t v)
  apply HodgeFlags.transverse E.image _ _ _ _ l k (fun x => Submodule.map_mono (j x))
  intro U δ z
  let c := Map.app (HodgeFlags.part E.image _ (f.step D E w u)).i U.val z
  change (E.image.F.affine U).apply δ c∈_
  rw [HodgeWeights.sections E.image _ k]
  apply (MixedFlags.mem E.image _).mpr
  intro x hx
  obtain ⟨C,h,hx',e⟩ := lifts f D.image E.image m s W (MixedFlags.generated D.image W w) u U x hx
  have a : c∈sections E.image (f.sub W) U.val := by
    rw [sections,←HodgeWeights.sections E.image _ l]
    exact ⟨_,rfl⟩
  have a' := MixedFlags.restrict E.image _ h a
  rw [e] at a'
  obtain ⟨y,hy,hy'⟩ := a'
  let d := Op.prolong U C h δ
  have m' : (D.image.F.affine C).apply d y∈sections D.image T C.val := by
    rw [sections,←HodgeWeights.sections D.image _ α] at hy
    rw [sections,←HodgeWeights.sections D.image _ β]
    obtain ⟨y,rfl⟩ := hy
    exact q C d y
  have s' := (MixedFlags.mem E.image _).mp (inside f D.image E.image m s T _
    ⟨_,m',rfl⟩) _ hx'
  erw [←p,hy',←E.image.F.res h (Op.related U C h δ),MixedFlags.cut] at s'
  exact s'

end SharpPeriods.DeligneMorphism


end

/-! ## Parallel images of rational weight steps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMorphism
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

abbrev Parallel (W:Flag P) := Hodge.Parallel P.germs (fun x v => v∈W x)
theorem parallel {W:Flag P} (h:Parallel W) : Parallel (f.sub W) := by
  apply BettiModel.parallel _ _ Q.stable (RelativeBetti.contracts_scheme S).joins
  intro x y γ v
  let u := RelativeBetti.Monodromy.forms P γ
  let t := RelativeBetti.Monodromy.forms Q γ
  have e : RationalHodge.Agrees u (W x) (W y) :=
    RationalHodge.transport P.space P.degree P.stable γ 1 γ.target (RelativeBetti.contracts_scheme S).joins _ h
  change t v∈f.sub W y ↔ v∈f.sub W x
  constructor
  · rintro ⟨b,hb,hb'⟩
    obtain ⟨a,rfl⟩ := u.surjective b
    exact ⟨a,(e a).mp hb,t.injective ((f.move γ a).symm.trans hb')⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨u a,(e a).mpr ha,f.move γ a⟩

structure Claims : Prop where
  parallel : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S} (f:BoundaryProjection.Map P Q)
    {W:Flag P},Parallel W → Parallel (f.sub W)
  transverse : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S} (f:BoundaryProjection.Map P Q)
    {a b:ℤ} (D:PerversePeriods.Realization P a) (E:PerversePeriods.Realization Q b) (W T:Flag P),
    HodgeFlags.Step D.image W → HodgeFlags.Step D.image T → W≤T → HodgeFlags.Transverse D.image W T →
    MixedFlags.Constant (f.sub W) → MixedFlags.Constant (f.sub T) → HodgeFlags.Transverse E.image (f.sub W) (f.sub T)
theorem verified : Claims := ⟨@parallel,@transverse⟩

end SharpPeriods.DeligneMorphism
