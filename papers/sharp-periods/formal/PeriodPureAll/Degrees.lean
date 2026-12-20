module

public import PeriodPureHigher
public import PeriodPurePunctured
public import PeriodDeligneCurveDegrees

@[expose] public section

/-! # Strict functoriality and graded polarizations on all degrees of an open marked curve -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneRelativeCup (strip)
open PureCup (P)
open DeligneCurveDegrees (trivialStructure)
open PureIntrinsic (map mark)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth

abbrev absolute (k:ℕ):=PureCup.V (SpaceOf D.X) k
abbrev betti (M:Mark U)(k:ℕ):=DeligneRelativeCup.V M k

theorem ranks:∃g,∀k,Module.finrank ℂ (D.absolute k)=PureTwoRows.bettiNumber g k:=by
  obtain ⟨g,_,r⟩:=PureIntrinsic.curve D.X
  exact ⟨g,fun k=>(DeligneCech.backward (map D.X) (DeligneCech.empty (mark D.X)) k).finrank_eq.trans (r.numbers.rank k)⟩

theorem finite_absolute (k:ℕ):Module.Finite ℂ (D.absolute k):=by
  have:Module.Finite ℤ (RelativeBetti.HZ (P (SpaceOf D.X)) k):=
    DeligneCech.finite (map D.X) (DeligneCech.empty (mark D.X)) k
  exact RationalHodge.finite (RelativeBetti.full (P (SpaceOf D.X)) k)

abbrev transfer (k:ℕ):=PureComplement.bettiEquiv (U:=SpaceOf U) (T:=D.openSpace) D.points k

def higher (k:ℕ):betti M (k+2) ≃ₗ[ℂ] PureCup.V D.openSpace (k+2):=by
  have:=D.discrete m
  let v:Function.Bijective (strip M (k+2)):=RelativeBetti.Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset M) k)
  exact (LinearEquiv.ofBijective _ v).trans (D.transfer (k+2)).symm

include m in
theorem two (d:D.Z.Nonempty):Subsingleton (betti M 2):=by
  have:=D.finite_absolute 2
  obtain ⟨n,h⟩:=D.ranks
  have:=PureHigher.vanishing D.atlas D.Z (h 2) d
  exact (D.higher m 0).injective.subsingleton

include D m in
theorem above (k:ℕ):Subsingleton (betti M (k+3)):=by
  have:=D.finite_absolute (k+3)
  obtain ⟨n,h⟩:=D.ranks
  have t:Module.finrank ℂ (D.absolute (k+3))=0:=by
    rw [h,PureTwoRows.bettiNumber,ite_eq_right (by omega),ite_eq_right (by omega)]
  have:=Module.finrank_zero_iff.mp t
  have:= (PureHigher.surj D.atlas D.Z (k+1)).subsingleton
  exact (D.higher m (k+1)).injective.subsingleton

end Compactification
end SharpPeriods.PurePunctured
end

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureAll
open Deligne DeligneGeometry RationalHodge
open PureOpen (one down)
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {N:Set U} (l:Hodge.Full L) (D:Mixed N) (q:V→ₗ[ℂ]U) (A:Submodule ℂ V)

open DeligneGradedPolarization

def tate:Mixed L:=DeligneTate.mixed ⊥ ⊤ l DeligneTate.rational_bot isCompl_bot_top

theorem step (i:ℤ):(tate l).F i=(if i≤1 then ⊤ else ⊥)∧(tate l).W i=(if i<2 then ⊥ else ⊤):=by
  change DeligneTate.flag (⊤:Submodule ℂ V) i=_ ∧DeligneTate.weight (⊥:Submodule ℂ V) i=_
  constructor
  · unfold DeligneTate.flag;split_ifs <;> first | rfl | omega
  unfold DeligneTate.weight;split_ifs <;> first | rfl | omega

theorem maps (n:Hodge.Full N)(r:MapsTo q L N):(tate l).Maps (tate n) q:=
  DeligneTate.maps l _ _ n _ _ q (fun _ hx=>integral _ (r hx)) bot_le (fun _ _=>trivial)

theorem polarization:All (tate l):=by
  intro k
  by_cases a:k=2
  · subst k
    apply PureDegeneration.diagonal_polarized _ _ 1
    intro j
    rw [Mixed.grF,(step l j).1,Nat.cast_one]
    split
    · rw [Submodule.comap_top,Submodule.map_top,LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
    rw [Submodule.comap_bot,Submodule.ker_subtype,Submodule.map_bot]
  apply unchanged
  unfold Mixed.prev
  rw [(step l _).2,(step l _).2]
  split_ifs <;> first | rfl | omega

end SharpPeriods.PureAll
end

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneRelativeCup (strip)
open PureCup (P)
open DeligneCurveDegrees (trivialStructure)
open PureIntrinsic (map mark)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth

def mixed:(k:ℕ)→DeligneCanonical.Mixed M k
  | 0 => trivialStructure (D.full m 0)
  | 1 => D.degreeOne m
  | k+2 => PureAll.tate (D.full m (k+2))

theorem effective (k:ℕ):DeligneEffective.Effective (D.mixed m k):=by
  rcases k with _ | _ | k
  · exact ⟨rfl,rfl⟩
  · exact D.ready m
  exact ⟨rfl,rfl⟩

theorem graded (k:ℕ):DeligneGradedPolarization.All (D.mixed m k):=by
  rcases k with _ | _ | k
  · exact DeligneGradedPolarization.immediate _ (D.effective m 0) rfl
  · exact D.polarized m
  exact PureAll.polarization _

theorem even (k:ℕ)(h:k≠1)(j:ℤ):
    (D.mixed m k).W j=(if j<k then ⊥ else ⊤) ∧ (D.mixed m k).F j=(if 2*j≤k then ⊤ else ⊥):=by
  rcases k with _ | _ | _ | k
  · obtain ⟨a,b⟩:=DeligneCurveDegrees.step (D.full m 0) j
    refine ⟨b,a.trans ?_⟩;split_ifs <;> first | rfl | omega
  · exact (h rfl).elim
  · obtain ⟨a,b⟩:=PureAll.step (D.full m 2) j
    refine ⟨b,a.trans ?_⟩;split_ifs <;> first | rfl | omega
  have:=D.above m k
  exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩

variable {V:Space} (E:Compactification V) {N:Mark V} (n:N.Finite)
    (f:U⟶V)(s:MapsTo (along f) M N) (g:D.X⟶E.X)(u:D.i ≫ g = f ≫ E.i)
include u in
theorem natural (k:ℕ):
    (E.mixed n k).Maps (D.mixed m k) (RelativeBetti.pull k (DeligneMarked.arrow f s)):=by
  rcases k with _ | _ | k
  · exact DeligneCurveDegrees.simple _ _ _ (fun _ p=>RelativeBetti.integral_pull _ _ p)
  · exact D.maps m E n f s g u
  exact PureAll.maps _ _ _ (fun _ p=>RelativeBetti.integral_pull _ _ p)

end Compactification
end SharpPeriods.PurePunctured
