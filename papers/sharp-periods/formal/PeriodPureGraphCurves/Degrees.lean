module

public import PeriodPureGraphCurves.Family

@[expose] public section

/-! # The canonical structures outside degree one -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphCurves
open Schemes (Space Point along)
open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (strip)
open RelativeBetti (pull)
open PureMarks (res)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
variable {U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)

open Cycles.Chains (Simp representative extend_atom Delta IsCycle atom)
open PureDisk (atV delta)
open DeligneMarkedFiber (spot)

theorem scalar {Y:TopCat.{0}}[PathConnectedSpace Y](T:Set Y):
    Module.finrank ℂ (DeligneRelativeCup.V T 0)≤1:=by
  let x:Y:=Classical.choice inferInstance
  let l:DeligneRelativeCup.V T 0→ₗ[ℂ]ℂ:=(LinearMap.applyₗ (spot x)).comp (strip T 0)
  have k:Injective l:=LinearMap.ker_eq_bot.mp (bot_unique (by
    intro v h
    obtain ⟨f,r⟩:=DeligneRelativeCup.exists_rep v
    let g:=fun y:Y=>f (.const (Delta 0) y)
    have j:(fun σ:Simp Y 0=>g (atV σ 0))=f:=funext fun σ=>congrArg f (PureDisk.point σ)
    have a:delta g=0:=by rw [PureDisk.change_diff,j,r.closed]
    have p:g x=0:=by
      have i:=(IsCycle.represents (A:=∅) (c:=atom (.const (Delta 0) x)) True.intro).choose_spec
      change strip T 0 v (spot x)=0 at h
      erw [←r.absolute _ _ i,extend_atom] at h
      exact h
    have q:f=0:=by
      rw [←j]
      funext σ
      obtain ⟨b,_,s,t⟩:=PureDisk.path (joinedIn_univ.mpr (PathConnectedSpace.joined x (atV σ 0)))
      have w:=congrFun a b
      rwa [delta,s,t,p,sub_zero] at w
    change v=0
    ext y
    obtain ⟨b,j'⟩:=representative T 0 y
    rw [←r _ _ j',q,PureCup.extend_zero]
    rfl))
  exact (LinearMap.finrank_le_finrank_of_injective k).trans_eq (Module.finrank_self ℂ)

include D m in
theorem size (k:ℕ)(h:k≠1):Module.finrank ℂ (Compactification.betti M k)≤1:=by
  rcases k with _ | _ | k
  · have:=PurePairLattice.pathConnected D
    exact scalar (Y:=SpaceOf U) M
  · exact (h rfl).elim
  have:=D.finite_absolute (k+2)
  obtain ⟨g,p⟩:=D.ranks
  have q:=LinearMap.finrank_le_finrank_of_surjective (PureHigher.surj D.atlas D.Z k)
  change Module.finrank ℂ (PureCup.V D.openSpace (k+2))≤Module.finrank ℂ (D.absolute (k+2)) at q
  rw [(D.higher m k).finrank_eq]
  refine q.trans ?_
  rw [p,PureTwoRows.bettiNumber]
  split_ifs <;> omega

theorem other (k:ℕ)(h:k≠1):DeligneMarkedFiber.Other (X:=SpaceOf U) (D.mixed m k):=by
  refine ⟨?_,DeligneLayers.construct _ (D.effective m k) _ (D.graded m k k),size D m k h⟩
  rw [DeligneGeometry.Mixed.prev,(D.even m k h _).1,ite_eq_left (by omega)]

end SharpPeriods.PureGraphCurves
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphCurves
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open ProjectiveMotion (ambient base target product graph closedSet Distinct)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
open scoped Schemes
variable {S X:Space}{n:ℕ}{b:Fin n→(S⟶X)}
variable {Y:Space}

open DeligneStrata (Structure)
open DeligneSystems (Span Admissible)
open PurePunctured (Compactification)
open DeligneRelativeCup (marks)

variable [Smooth S.hom](Q:Pair S)(D:∀s,Compactification (Schemes.fiber Q.p s))(m:∀s,(marks Q s).Finite)
abbrev system:Structure Q:=fun s=>(D s).mixed (m s) Q.degree
def Canonical (Q:Pair S)(M:Structure Q):=
    ∀s (E:Compactification (Schemes.fiber Q.p s))(r:(marks Q s).Finite),M s=E.mixed r Q.degree
theorem canonical:Canonical Q (system Q D m):=fun s E r=>E.agrees_mixed r (D s) Q.degree

theorem single (p:Q.degree≠1):Admissible (system Q D m) Q.degree 1:=by
  have h (s):DeligneMarkedFiber.Other (X:=SpaceOf (Schemes.fiber Q.p s)) (U:=marks Q s)
      (k:=Q.degree) (system Q D m s):=other (D s) (m s) _ p
  have g:ProjectiveMotion.Line (system Q D m):=by
    refine ⟨fun s=>(h s).kernel,fun s=>?_,fun s=>(h s).rank⟩
    rw [system,((D s).even (m s) _ p _).1,ite_eq_right (lt_irrefl _)]
    rfl
  exact DeligneMarkedFiber.single _ _ g.variation h

structure Result (Q:Pair S)(M:Structure Q):Prop where
  canonical:Canonical Q M
  ordinary:SaitoPolarizations.Ordinary M
  admissible:Admissible M Q.degree (if Q.degree=1 then 2 else 1)
  intervals:∀a l,Admissible M a l ↔Span M a l

theorem result (p:Q.degree=1→Admissible (system Q D m) 1 2):Result Q (system Q D m):=by
  have h:Admissible (system Q D m) Q.degree (if Q.degree=1 then 2 else 1):=by
    split_ifs with k
    · rw [k];exact p k
    exact single Q D m k
  exact ⟨canonical Q D m,(SaitoPolarizations.reads (DeligneSubquotient.realizes h)).1,h,
    fun _ _=>SaitoPolarizations.verified.boundary h⟩

end SharpPeriods.PureGraphCurves
