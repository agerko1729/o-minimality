module

public import PeriodPureTravel.Correction

@[expose] public section

/-! # From short paths to arbitrary paths via singular transport -/

noncomputable section
open Set Function Filter CategoryTheory unitInterval
open scoped Classical Topology
namespace SharpPeriods.PureTravel
open PureMoving PureLink PureGerms PureCup
open Cycles.Chains Cycles.Transport
open RelativeBetti (Family pull)
open DeligneExcision (move)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S]{D:S→Set X}{x y:S}{γ:Path x y}

variable {A B:Type} [TopologicalSpace A][TopologicalSpace B]{G:Family S A}{F:Family S B}
open RelativeBetti.Monodromy (entry pathwise)
open CompactMotion.Marking (space markedPath clock)
open RationalHodge (along)
open RelativeBetti.Local (Stable)

open RationalHodge (chain enters evaluate original)
variable (k:Stable G)(m:ℕ)(γ:Path x y){i j:I}(δ:Path i j)
local notation "T" => δ.map γ.continuous

theorem compose_chain (b:G.hom m x):
    chain G m k (T) 1 (T).target (chain G m k γ i rfl b)=chain G m k γ j rfl b:=by
  apply RelativeBetti.Local.faithful G m (T) k 1 (T).target
  have t : G.Travels m (T) (chain G m k γ i rfl b) (chain G m k γ j rfl b):=
    (RelativeBetti.Local.segment G m γ k δ _ _).mpr ((enters G m k γ i rfl b).trans (enters G m k γ j rfl b).symm)
  exact (enters G m k (T) 1 (T).target _).trans t

theorem compose_path (v:G.V m x):
    along G m k (T) 1 (T).target (along G m k γ i rfl v)=along G m k γ j rfl v:=by
  refine LinearMap.ext fun a=>?_
  obtain ⟨b,rfl⟩:=(chain G m k γ j rfl).surjective a
  rw [evaluate,←compose_chain k m γ δ b,evaluate,evaluate]

variable {W:Type}(l:Stable F)(n:ℕ)(a:∀s,G.V m s→F.V n s→W)
def Parallel :=∀ u v,a y (along G m k γ 1 γ.target u) (along F n l γ 1 γ.target v)=a x u v

theorem parallel (e:∀p,∃U∈𝓝 p,∀q (δ:Path p q),range δ⊆U→Parallel k m δ l n a):
    Parallel k m γ l n a:=by
  intro u v
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  let f (t:I):=a (γ t) (along G m k γ t rfl u) (along F n l γ t rfl v)
  have h (t:I){w:S}(b:γ t=w):f t=a w (along G m k γ t b u) (along F n l γ t b v):=by subst w;rfl
  have c:IsLocallyConstant f:=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro i
    obtain ⟨U,r,b⟩:=e (γ i)
    filter_upwards [RelativeBetti.joins I i _ (γ.continuous.continuousAt r)] with j k'
    obtain ⟨d,w⟩:=k'
    have b':range (d.map γ.continuous)⊆U:=fun _ ⟨t,eq⟩=>eq ▸ w t
    have q:=b _ (d.map γ.continuous) b' (along G m k γ i rfl u) (along F n l γ i rfl v)
    rwa [compose_path,compose_path] at q
  have t:=c.apply_eq_of_preconnectedSpace 1 0
  rwa [h 1 γ.target,h 0 γ.source,original,original] at t

end SharpPeriods.PureTravel
