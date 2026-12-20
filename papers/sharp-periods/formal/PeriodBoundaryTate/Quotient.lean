module

public import PeriodBoundaryTate.Variation

@[expose] public section

/-!
# Algebraic Hodge steps, graded polarizations and both disc tests on the quotient
-/

namespace SharpPeriods.BoundaryTate

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Mixed Tate quotients with kernel of lowest weight
-/

section d31cut

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)
open AdmissibleBetti (Filtration Weights)
open TateVariation (Cuts Bounded)
variable (f:BoundaryProjection.Map P Q) {l:ℕ}{k:Fin l→ℤ}{W:Filtration P l}
  (w:Weights W k)(b:Bounded w){F:ℤ→Flag P}{a:ℕ→ℤ}(t:Cuts W F a)

def Lowest (W:Filtration P l) := ∀x (i:Fin l),(f.field x).ker≤W x i.succ
variable (hi:f.Integral)(ho:f.Onto)(hk:Lowest f W)
include t hk in
theorem cuts : Cuts (f.weight W) (f.sub ∘ F) a := by
  refine ⟨t.increasing,fun _ _ h x=>Submodule.map_mono (t.decreasing h x),?_,?_⟩
  · intro x i
    apply le_antisymm
    · have ht:W x i.castSucc≤W x i.succ:= (le_sup_left.trans_eq (t.fills x i))
      exact sup_le (Submodule.map_mono ht) inf_le_left
    change (W x i.succ).map _≤_
    nth_rw 1 [←t.fills x i]
    rw [Submodule.map_sup]
    exact sup_le_sup_left (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)) _
  rintro x i _ ⟨⟨v,hv,rfl⟩,u,hu,e⟩
  have hm:u-v∈W x i.succ := hk x i (by change f.field x (u-v)=0;rw [map_sub,e,sub_self])
  exact ⟨u,t.drops x i ⟨(sub_add_cancel u v) ▸ (W x i.succ).add_mem hm hv,hu⟩,e⟩

abbrev source := TateVariation.system w b F a t
def target : MixedFlags.System Q l (TateVariation.weight a) :=
  TateVariation.system (f.weights w hi ho) (f.bounded w _ b) (f.sub ∘ F) a (cuts f t hk)
theorem projects : f.Projects (source w b t) (target f w b t hi ho hk) where
  F _ := rfl
  W _ := rfl
  kernel j p x:=by
    refine Fin.cases ?_ (fun i=>?_) j
    · right;left
      change (W x 0).map (f.field x)=⊥
      rw [w.first,Submodule.map_bot]
    exact Or.inr (Or.inr ((hk x i).trans le_sup_right))

include hk w t in
theorem disjoint (x:Point S)(p:ℤ)(h:¬∀i:Fin l,p≤a i.val) :
    Disjoint (f.field x).ker (F p x) := by
  push Not at h
  obtain ⟨j,hj⟩:=h
  let i:Fin l:=⟨0,j.pos⟩
  have e:a i.val+1≤p:=by have u:=t.increasing.monotone (show i≤j from Nat.zero_le _);omega
  have u:W x i.succ ⊓ F (a i.val+1) x ≤ ⊥ := (t.drops x i).trans_eq (w.first x)
  exact disjoint_iff_inf_le.mpr ((inf_le_inf (hk x i) (t.decreasing e x)).trans u)

end d31cut

/-!
## Algebraic Hodge steps, graded polarizations and both disc tests on the quotient
-/

section d31derive

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)
open AdmissibleBetti (Filtration Weights)
open TateVariation (Cuts Bounded)
variable (f:BoundaryProjection.Map P Q) {l:ℕ}{k:Fin l→ℤ}{W:Filtration P l}
  (w:Weights W k)(b:Bounded w){F:ℤ→Flag P}{a:ℕ→ℤ}(t:Cuts W F a)
variable (hi:f.Integral)(ho:f.Onto)(hk:Lowest f W)
  {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
  (h:MixedFlags.Accepted (source w b t) D)

include h hi ho hk
theorem step (p:ℤ) : HodgeFlags.Step E.image (f.sub (F p)) := by
  by_cases hp:∀i:Fin l,p≤a i.val
  · have he:F p=(fun x=>W x (Fin.last l)):=by
      funext x
      exact (BoundaryMixed.top _ h x hp).trans (w.last x).symm
    let u:=f.weights w hi ho
    obtain ⟨Y,hy,_⟩:=(HodgeWeights.correspondence E _ (fun x=>u.defined x (Fin.last l))).mp (u.parallel _)
    rw [he]
    exact (HodgeFlags.criterion E.image _).mpr ⟨Y,hy⟩
  exact f.independent D E (h.filtered.step p) (fun x=>disjoint f w t hk x p hp)

theorem accepted : MixedFlags.Accepted (target f w b t hi ho hk) E :=
  (TateVariation.accepted _ _ _ _ _ E).mpr (variation f D E F h.filtered
    (fun p=>MixedFlags.locally_constant _ _ (step f w b t hi ho hk D E h p)))

theorem both (hb:BoundaryMixed.MeromorphicTest (source w b t) D) :
    BoundaryMixed.Both (target f w b t hi ho hk) E := by
  have v:=accepted f w b t hi ho hk D E h
  exact fun r g hg=>⟨f.C1 _ _ h v (projects f w b t hi ho hk) g (hb r g hg),
    TateVariation.all (f.weights w hi ho) (f.bounded w _ b) _ a (cuts f t hk) g hg⟩

omit h in
theorem positive (i:Fin l)(x:Point S) :
    FiniteHodge.Positive (TateVariation.full (f.weights w hi ho) i x)
      (((target f w b t hi ho hk).graded.H x i).B) :=
  TateVariation.good (f.weights w hi ho) i (f.bounded w _ b) x

end d31derive

end
end SharpPeriods.BoundaryTate
