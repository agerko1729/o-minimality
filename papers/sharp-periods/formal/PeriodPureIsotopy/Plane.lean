module

public import PeriodPureMoving

@[expose] public section

/-! # Inverting a compactly supported displacement by contraction -/

noncomputable section
open Set Function Filter CategoryTheory Metric
open scoped Classical Topology
namespace SharpPeriods.PureIsotopy
open PureMoving (Labels uniform freeze)
open PureDisk (Atlas)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S] {p:S}

def cut (a:ℂ)(r:ℝ)(x:ℂ):=max (r-dist x a) 0
def slide (a:ℂ)(r:ℝ)(v x:ℂ):=x+cut a r x • v

theorem lipschitz (a:ℂ)(r:ℝ)(x y:ℂ):|cut a r x-cut a r y|≤dist x y:=by
  have h:=abs_max_sub_max_le_abs (r-dist x a) (r-dist y a) 0
  rw [show (r-dist x a)-(r-dist y a)=dist y a-dist x a by ring,abs_sub_comm (dist y a)] at h
  exact h.trans (abs_dist_sub_le _ _ _)

theorem contract (a:ℂ)(r:ℝ){v:ℂ}(g:‖v‖≤1/2)(w:ℂ):
    ContractingWith (1/2) (fun x=>w-cut a r x • v):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
  rw [dist_sub_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ dist x y * (1/2) :=mul_le_mul (lipschitz a r x y) g (norm_nonneg _) dist_nonneg
    _ = _ :=by norm_num;ring

theorem bijective (a:ℂ)(r:ℝ){v:ℂ}(g:‖v‖≤1/2):Bijective (slide a r v):=by
  let f:=fun w x=>w-cut a r x • v
  have t (w x:ℂ):IsFixedPt (f w) x ↔slide a r v x=w:=by
    change w-cut a r x • v=x ↔x+cut a r x • v=w
    rw [sub_eq_iff_eq_add,eq_comm]
  have q (w:ℂ):ContractingWith (1/2) (f w):=contract a r g w
  constructor
  · exact fun x y h=>((q _).fixedPoint_unique ((t _ _).mpr h)).trans ((q _).fixedPoint_unique ((t _ _).mpr rfl)).symm
  exact fun w=>⟨_,(t _ _).mp (q w).fixedPoint_isFixedPt⟩

theorem outside {a v x:ℂ}{r:ℝ}(g:x∉closedBall a r):slide a r v x=x:=by
  have l:r≤dist x a:=le_of_lt (lt_of_not_ge g)
  rw [slide,cut,max_eq_right (sub_nonpos.mpr l),zero_smul,add_zero]

theorem keeps {a v:ℂ}{r:ℝ}(g:‖v‖≤1/2){W:Set ℂ}(p:closedBall a r⊆W)(x:ℂ):
    slide a r v x∈W ↔x∈W:=by
  by_cases m:x∈W
  · refine iff_of_true ?_ m
    by_contra! l
    have k:slide a r v x=x:=(bijective a r g).1 (outside (v:=v) fun j=>l (p j))
    rw [k] at l;exact l m
  rw [outside (fun j=>m (p j))]

end SharpPeriods.PureIsotopy
