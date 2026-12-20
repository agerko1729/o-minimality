module

public import PeriodPureSpan.Indices
public import PeriodPureDegeneration.Rows

@[expose] public section

/-! # Horizontal form rows for the two-chart pair -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSpan
open Cech AlgebraicPairs AlgebraicBundleCech AlgebraicBundleDiagram DeRham

variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]

abbrev S := rings A
abbrev u := A.restrict west joint wj_le
abbrev v := A.restrict east joint ej_le

theorem level_zero (x : (S A).rel.E) (j : I) (h : level j = 0) : (S A).block.h x j = 0 := by
  rw [Block.horiz]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ => ?_
  have g := (adj e).order; omega

theorem horizontal (x : (S A).rel.E) (n : ℕ) :
    (S A).block.h x joint n = pull (v A) n (x east n) - pull (u A) n (x west n) := by
  let φ : ((S A).block.X joint).E →ₗ[ℂ] Omega K (A.ring joint) n := LinearMap.proj n
  change φ ((S A).block.h x joint) = _
  rw [Block.horiz,map_sum]
  let f (i : I) := φ (∑ e,(shape 2).weight i joint e • ((S A).block.map i joint e).f (x i))
  change ∑ i,f i = _
  have eq : ∑ i ∈ ({east,west} : Finset I),f i = ∑ i,f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ h
    unfold f
    rw [map_sum]
    exact Finset.sum_eq_zero fun e _ =>
      (h (by rcases source (adj e) with rfl|rfl <;> simp)).elim
  have term {i : I} (h : Le i joint) : f i = coefficient i joint • pull (A.restrict i joint h) n (x i n) := by
    unfold f
    rw [map_sum]
    simp only [map_smul]
    change ∑e,(shape 2).weight i joint e • pull (A.restrict i joint h) n (x i n) = _
    rw [←Finset.sum_smul,weight_sum]
  rw [←eq,Finset.sum_pair we.symm,term ej_le,term wj_le,sign_e,sign_w,one_smul,neg_smul,one_smul,sub_eq_add_neg]

def Absolute := ∀ i : I,Schemes.relative i → Subsingleton (A.ring i)
def Curve := ∀ i : I,∀ n,1<n → Subsingleton (Omega K (A.ring i) n)

omit [Algebra ℂ K] [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] in
theorem empty (h : Absolute A) {i : I} (e : Schemes.relative i) (n) : Subsingleton (Omega K (A.ring i) n) := by
  have := h i e
  exact Module.subsingleton (A.ring i) _

theorem coords (h : Absolute A) {x y : (S A).rel.E} {n : ℕ} (w : x west n = y west n)
    (t : x east n = y east n) (j : x joint n = y joint n) :
    PureDegeneration.row (S A) n x = PureDegeneration.row (S A) n y := by
  funext i; rcases indices i with rfl|rfl|rfl|e
  · exact w
  · exact t
  · exact j
  exact (empty A h e n).elim _ _

end SharpPeriods.PureSpan
