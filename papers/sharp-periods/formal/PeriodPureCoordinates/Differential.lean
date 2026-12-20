module

public import PeriodPureCoordinates.Indices
public import PeriodPureGraded
public import PeriodAlgebraicBundleCech.Class

@[expose] public section

/-! # The ordinary incidence differential inside the scheme-pair diagram. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}

open AlgebraicBundleDiagram AlgebraicBundleCech PureGraded
variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

abbrev system := rings A
def Absolute := ∀i,Schemes.relative i → Subsingleton (A.ring i)
abbrev E (i : Index m) := DeRham.Omega K (A.ring i) n
abbrev toChart {S T : Face m} (h : S ≤ T) := A.restrict (chart S) (chart T) ((order S T).mpr h)

theorem expression (v : Row (system A) n) (T : Face m) :
    drow (system A) n v (chart T) = ∑S,if h : S≤T then
      (Koszul.index (Fin m)).sign T S • DeRham.pull (toChart A h) n (v (chart S)) else 0 := by
  let j := chart T
  let x := place (system A) n v
  let f : ((system A).block.X j).E →ₗ[ℂ] E A n j := LinearMap.proj n
  change f ((system A).block.h x j) = _
  rw [Block.horiz,map_sum]
  let g (i : Index m) := f (∑e,(shape m).weight i j e • ((system A).block.map i j e).f (x i))
  have absent (i) (h : ¬Le i j) : g i = 0 := by
    unfold g
    rw [map_sum]
    exact Finset.sum_eq_zero fun e _ => (h (adj e).subset).elim
  change ∑i,g i = _
  rw [sum g (fun i hi => absent i fun e => unmarked T (e hi))]
  refine Finset.sum_congr rfl fun S _ => ?_
  split
  · rename_i h
    unfold g
    rw [map_sum]
    simp only [map_smul]
    change ∑e,(shape m).weight (chart S) (chart T) e •
      DeRham.pull (toChart A h) n (x (chart S) n) = _
    rw [←Finset.sum_smul,weight_sum,signs,Int.cast_smul_eq_zsmul,
      show x (chart S) n = v (chart S) from congrFun (read_place (system A) n v) _]
  rename_i h
  exact absent _ (mt (order S T).mp h)
end SharpPeriods.PureCoordinates
