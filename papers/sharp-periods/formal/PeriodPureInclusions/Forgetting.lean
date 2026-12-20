module

public import PeriodPurePointed

@[expose] public section

/-! # Pullback to the unmarked family on an arbitrary smooth base -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureInclusions
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
variable [Smooth S.hom](P:Pair S)(a:(family P.p (PureAtlas.mark P.X)).Trivializes)
local notation "Q" => PureUnordered.pair P.p (PureAtlas.mark P.X) a P.degree

def forget:BoundaryPinching.Arrow (family P.p (PureAtlas.mark P.X)) P.space where
  f _ x:=x
  continuous_total:=continuous_id
  maps _ _ h:=by
    obtain ⟨y,_⟩:=h
    exact isEmptyElim (Schemes.origin y)

def flat:BoundaryProjection.Map P Q where
  cycle x:=(forget P).push P.degree x
  along γ _ _ h:=(forget P).travels γ _ h

theorem empty (s:Point S):marks Q s=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  obtain ⟨y,_⟩:=(Schemes.fiber_mem P.p s (PureAtlas.mark P.X) x).mp h
  exact isEmptyElim (Schemes.origin y)

theorem inside (s:Point S):marks Q s⊆marks P s:=by rw [empty];exact empty_subset _
theorem computes (s:Point S):(flat P a).field s=
    RelativeBetti.pull P.degree (DeligneExceptional.enlarge (inside P a s)):=by
  have e:(forget P).pair s=DeligneExceptional.enlarge (inside P a s):=by
    apply pair_ext
    ext y
    exact (Schemes.fiberHomeo P.p s).symm_apply_apply y
  rw [←e];rfl

end SharpPeriods.PureInclusions
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureInclusions
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
variable [Smooth S.hom](P:Pair S)(a:(family P.p (PureAtlas.mark P.X)).Trivializes)
local notation "Q" => PureUnordered.pair P.p (PureAtlas.mark P.X) a P.degree

theorem maps (D:Models P)(E:Models Q):DeligneDescentFlags.Maps (flat P a) D.M E.M:=by
  intro s
  let j:=𝟙 (Schemes.fiber P.p s)
  have m:MapsTo (along j) (marks Q s) (marks P s):=by rw [empty];exact mapsTo_empty _ _
  have l:DeligneExceptional.enlarge (inside P a s)=arrow j m:=by
    apply pair_ext
    ext y
    exact (Category.comp_id y).symm
  rw [computes,l]
  exact (E.model s).functorial (E.finite s) (D.model s) (D.finite s) j m P.degree

def Allowed:=∀s,(marks P s).Finite ∧ (P.degree=1 → (marks P s).Subsingleton)

theorem ready (q:Ready P.p)(w:Allowed P):Absolute P:=by
  have u:IsEmpty (Point (PureAtlas.void P.X)):=⟨fun y=>isEmptyElim (Schemes.origin y)⟩
  obtain ⟨a,c⟩:=q (PureAtlas.mark P.X) u
  obtain ⟨E,b⟩:=c P.degree
  let D:Models P:=⟨E.model,fun s=>(w s).1⟩
  refine ⟨D,?_⟩
  by_cases t:P.degree=1
  · have f:DeligneInjection.Into (flat P a):=by
      intro s
      rw [computes]
      have k:=PurePointed.injects (inside P a s) (empty P a s) (Or.inl ((w s).2 t)) 0
      have r (d:ℕ)(h:d=1):Injective (RelativeBetti.pull d (DeligneExceptional.enlarge (inside P a s))):=by subst d;exact k
      exact r _ t
    exact PurePointed.admissible ⟨f,maps P a D E⟩ b
  rw [PureGraphDescent.width,ite_eq_right t]
  exact PureGraphCurves.single P D.model D.finite t

end SharpPeriods.PureInclusions
