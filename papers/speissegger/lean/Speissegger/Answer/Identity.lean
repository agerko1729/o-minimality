module

public import Speissegger.Question
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # A direct test of the source's image and expansion conditions -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Question

def identitySeries : DulacSeries where
  exponent j := j+1
  positive := by simp
  increasing := by
    intro a b h
    change (a:ℝ)+1 < (b:ℝ)+1
    exact_mod_cast Nat.add_lt_add_right h 1
  divergent := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  polynomial j := if j=0 then 1 else 0
  leading := ⟨1,zero_lt_one,by simp⟩

lemma sum_identity (n : ℕ) (z : ℂ) : identitySeries.partialSum n z = Complex.exp (-z) := by
  unfold DulacSeries.partialSum
  rw [Finset.sum_eq_single 0]
  · simp [identitySeries]
  · intro b _ hb
    simp [identitySeries,hb]
  simp

theorem almost_regular_id : AlmostRegular id := by
  refine ⟨1,zero_lt_one,1,zero_lt_one,fun _ _ => analyticAt_id,fun _ h => h,nhdsWithin_le_nhds,
    1,fun z => Complex.exp (-z),identitySeries,?_,?_⟩
  · refine ⟨zero_lt_one,(by fun_prop),?_,fun n ε hε => ?_⟩
    · exact .of_forall fun t => by simp
    refine ⟨0,fun z _ _ => ?_⟩
    rw [sum_identity,sub_self,norm_zero]
    positivity
  refine ⟨id,differentiableOn_id,fun _ _ => rfl,1,zero_lt_one,?_,?_⟩
  · exact fun x h => ⟨x,h,rfl⟩
  exact fun E hE h => ⟨E,hE,fun _ h' => ⟨h h',h'⟩⟩

end Speissegger.Question
