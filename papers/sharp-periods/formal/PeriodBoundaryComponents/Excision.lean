module

public import PeriodBoundaryComponents.Products

@[expose] public section

/-!
# Transport through the enlarged pair and its normalization
-/

namespace SharpPeriods.BoundaryComponents

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## An enlarged pair accounting for all the component identifications
-/

section d51extra

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι]

variable {B:Family S X}

namespace Labeled
variable {F}(q:Labeled F B)

abbrev small (x:S):={z:B.bundle.space x|z.val∈B.bundle.boundary x}
abbrev big (x:S):=q.f x '' marked F x

theorem hits (x:S)(z:domain F x):q.f x z∈q.big x ↔ z∈marked F x:=by
  constructor
  · rintro ⟨w,hw,he⟩
    rcases (q.same _ _ _).mp he with rfl|⟨_,j,_,hj,_⟩
    · exact hw
    rw [marks_eq]
    exact ⟨j,hj.symm⟩
  exact fun hz=>⟨z,hz,rfl⟩

theorem inside (x:S) : small (B:=B) x⊆q.big x:=by
  intro z hz
  obtain ⟨v,rfl⟩:=q.onto x z
  obtain ⟨i,hi,_⟩:=(q.picks _ _).mp hz
  exact (q.hits _ _).mpr (by rw [marks_eq];exact ⟨i,hi.symm⟩)

def enlarged : Bundle S X where
  locus := B.bundle.locus
  boundary x := Subtype.val '' q.big x
theorem extra (x:S)(z:B.bundle.space x) : z.val∈q.enlarged.boundary x ↔ z∈q.big x :=
  ⟨fun ⟨_,ha,h⟩=>Subtype.ext h ▸ ha,fun h=>⟨z,h,rfl⟩⟩
def markedPair : Family S X where
  bundle := q.enlarged
  pair x := Cycles.Transport.pair (q.big x)
  iso x := ofHomeomorph (Homeomorph.refl _) (fun z=>(q.extra x z).symm)
def augment : Labeled F q.markedPair where
  f := q.f
  proper := q.proper
  onto := q.onto
  collision := q.collision
  retained _ _ := True
  constant x := (q.constant x).mono fun _ h=>⟨h.1,rfl⟩
  same := q.same
  picks x z := by
    change (q.f x z).val∈q.enlarged.boundary x ↔ _
    rw [q.extra,q.hits]
    simp only [and_true,marks_eq,mem_range,eq_comm]

def normalize : Arrow (union F) q.markedPair where
  f := q.f
  continuous_total := q.proper.continuous
  maps x z h := (q.extra x _).mpr ((q.hits x z).mpr h)
def addMarks : Arrow B q.markedPair where
  f _ z := z
  continuous_total := continuous_id
  maps x z h := (q.extra x z).mpr (q.inside x h)
def normal (x:S) : C((bundle F).space x,B.bundle.space x) := ⟨q.f x,(q.toCover.fiber x).continuous⟩

theorem normal_eq (x:S) : q.normalize.pair x=ofMap (q.normal x) (fun z h=>(q.hits x z).mpr h) := by
  ext <;> rfl
theorem add_eq (x:S) : q.addMarks.pair x=(B.iso x).hom ≫ ofMap (ContinuousMap.id _) (q.inside x) := by
  ext <;> rfl
theorem outside (x:S)(y:B.bundle.space x)(hy:y∉q.big x) : ∃!z,q.normal x z=y := by
  obtain ⟨v,rfl⟩:=q.onto x y
  refine ⟨v,rfl,fun z h=>((q.same x z v).mp h).resolve_right ?_⟩
  rintro ⟨i,j,_,hj,_⟩
  exact hy ((q.hits _ _).mpr (by rw [marks_eq];exact ⟨j,hj.symm⟩))
end Labeled

end d51extra

/-!
## Integral normalization isomorphism for the enlarged pair
-/

section d51ex

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable {B:Family S X}

namespace Labeled
variable {F}(q:Labeled F B)

open BoundaryPinching (closed_singletons deformation fiber_proper)
open Hyperdescent (Deforms)
variable (x:S)
omit [DiscreteTopology ι] in
theorem finite [Finite ι]: (q.big x).Finite:= by rw [big,marks_eq];exact (finite_range _).image _
include q in
theorem separated : T1Space (B.bundle.space x):=closed_singletons (fiber_proper _ q.proper x).isClosedMap (q.onto x)

variable [Finite ι]

theorem integral (k:ℕ) : IsIso ((RelativeBetti.integral k).map (q.normalize.pair x)):=by
  let f:=q.normal x
  let a:=marked F x
  let b:=q.big x
  have he:a=f ⁻¹' b:=Set.ext fun z=>(q.hits x z).symm
  have hfin:a.Finite:=by unfold a;rw [marks_eq];exact finite_range _
  let _:=q.separated x
  let _ : Finite ↥(f ⁻¹' b) := (he ▸ hfin).to_subtype
  have hf:IsProperMap f:=fiber_proper _ q.proper x
  have ha:Deforms a:=deforms F x
  have hb:=deformation f hf (q.onto x) (q.outside x) (he ▸ ha)
  rw [q.normal_eq]
  exact DeligneExcision.closed f hf.isClosedMap (q.outside x) (q.finite x).isClosed hb ha he (fun z h=>(q.hits x z).mpr h) k

theorem onto_pull : Surjective (RelativeBetti.pull 1 (q.addMarks.pair x)):=by
  let _:=q.separated x
  let _:= (q.finite x).to_subtype
  let _:= ((q.finite x).subset (q.inside x)).to_subtype
  rw [q.add_eq]
  intro v
  obtain ⟨u,rfl⟩:=(backward 1 (B.iso x)).surjective v
  obtain ⟨a,ha⟩:=DeligneFiniteMarks.surjective (q.inside x) u
  refine ⟨a,?_⟩
  exact (BettiModel.compound (B.iso x).hom (DeligneFiniteMarks.arrow (q.inside x)) 1 a).trans
    (congrArg (backward 1 (B.iso x)) ha)
end Labeled

end d51ex

/-!
## Transport through the enlarged pair and its normalization
-/

section d51iso

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable {B:Family S X}

namespace Labeled
variable {F}(q:Labeled F B)
variable [Finite ι]

variable (k:ℕ)
def homology (x:S) : (union F).hom k x≃ₗ[ℂ]q.markedPair.hom k x :=
  LinearEquiv.ofBijective (q.normalize.push k x)
    ((ConcreteCategory.isIso_iff_bijective _).mp (DeligneExcision.complex_iso _ k (q.integral x k)))
def cycle (x:S) := (q.homology k x).symm.toLinearMap.comp (q.addMarks.push k x)
abbrev field (x:S) : (union F).V k x→ₗ[ℂ]B.V k x := (q.cycle k x).dualMap
abbrev compare (x:S) := DeligneExcision.dual (q.normalize.pair x) k (q.integral x k)
theorem factor (x:S)(a:(union F).V k x) :
    q.field k x a=RelativeBetti.pull k (q.addMarks.pair x) ((q.compare k x).symm a) := rfl
theorem projects (x:S)(a:q.markedPair.V k x) :
    q.field k x (q.compare k x a)=RelativeBetti.pull k (q.addMarks.pair x) a := by
  rw [factor,LinearEquiv.symm_apply_apply]
theorem maps (x:S) : MapsTo (q.field k x) (lattice ((union F).pair x) k) (lattice (B.pair x) k) := by
  intro v hv
  obtain ⟨a,rfl⟩:=(q.compare k x).surjective v
  rw [q.projects]
  exact integral_pull k _ ((DeligneExcision.exact_lattice _ _ (q.integral x k) a).mp hv)
theorem movement {s t:S}(γ:Path s t){v:B.hom k s}{w:B.hom k t}(h:B.Travels k γ v w) :
    (union F).Travels k γ (q.cycle k s v) (q.cycle k t w) := by
  obtain ⟨b,hb,_⟩:=Local.travels (union F) k γ (original F).stable (q.cycle k s v)
  have a:=q.addMarks.travels γ k h
  have c:=q.normalize.travels γ k hb
  change q.markedPair.Travels k γ ((q.homology k s) ((q.homology k s).symm _)) (q.homology k t b) at c
  rw [LinearEquiv.apply_symm_apply] at c
  have e:= (Local.travels q.markedPair k γ q.augment.stable _).unique c a
  have hy:b=q.cycle k t w := (q.homology k t).eq_symm_apply.mpr e
  exact hy ▸ hb

theorem surjective (x:S) : Surjective (q.field 1 x) := by
  intro v
  obtain ⟨a,ha⟩:=q.onto_pull x v
  exact ⟨q.compare 1 x a,(q.projects 1 x a).trans ha⟩

end Labeled

end d51iso

end
end SharpPeriods.BoundaryComponents
