module

public import PeriodMarkedMotion.Configuration

@[expose] public section

/-!
# A continuous family of homeomorphisms matching every named point
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

namespace Family
variable (F : Family S n m)
open Motion

theorem scale (x : S) : ∃ r : ℝ,0<r ∧ ∀ᶠ y in 𝓝 x,Apart (F.points y) r := by
  have a : ∀ᶠ r in 𝓝 (0:ℝ),∀ i j,i≠j → 16*r < dist (F.label x i) (F.label x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases p : i=j
    · exact .of_forall fun _ h => (h p).elim
    have c : Continuous (fun r : ℝ => 16*r) := continuous_const.mul continuous_id
    exact (c.continuousAt.eventually_lt continuousAt_const
      (by simpa using dist_pos.mpr ((F.injective x).ne p))).mono fun _ e _ => e
  obtain ⟨r,hr,t⟩ := (eventually_mem_nhdsWithin.and (a.filter_mono
    (show 𝓝[>] (0:ℝ) ≤ _ from nhdsWithin_le_nhds))).exists
  have d : ∀ᶠ y in 𝓝 x,∀ i j,i≠j → 16*r < dist (F.label y i) (F.label y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i=j
    · exact .of_forall fun _ h => (h e).elim
    exact (continuousAt_const.eventually_lt ((F.continuous i).dist (F.continuous j)).continuousAt
      (t i j e)).mono fun _ h _ => h
  refine ⟨r,hr,?_⟩
  filter_upwards [d] with y hy a ha b hb q
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact hy i j (fun p => q (congrArg _ p))

def Matches (x y : S) (g : ℂ ≃ ℂ) := ∀ i,g (F.label x i)=F.label y i

theorem action (x : S) : ∃ A : Action S ℂ, ∀ᶠ y in 𝓝 x,F.Matches x y (A.e y) := by
  obtain ⟨r,hr,d⟩ := F.scale x
  have s : ∀ᶠ y in 𝓝 x,∀ i,dist (F.label x i) (F.label y i)<r/2 := by
    apply eventually_all.mpr
    intro i
    exact (continuous_const.dist (F.continuous i)).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self];exact half_pos hr)
  let A := updates (F.tracks.comp (g:=fun _ : S => x) continuous_const) F.tracks
    (R:=fun _ => r) continuous_const
  refine ⟨A,?_⟩
  filter_upwards [d,s] with y p z i
  exact matched d.self_of_nhds p (F.mem x i) (F.mem y i) (z i)

end Family


end SharpPeriods.MarkedMotion
