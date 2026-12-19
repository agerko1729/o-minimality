module

public import PeriodCriterion.Jets
public import SharpLN.MorseCounts

@[expose] public section

/-!
# Counting components of an equation and a strict inequality on a graph product
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Function Set Morse MvPolynomial FiberDescent

variable {n m b d e D : ℕ} {P : Param n m}

theorem Trace.cont {f : RealSpace n → ℝ} (hf : Trace P d f) (A : Dynamics P b) :
    ContinuousOn f P.box :=
  fun _ hx => (hf.smooth A hx).continuousAt.continuousWithinAt

theorem level_count {f g : RealSpace n → ℝ} (A : Dynamics P b) (hrb : SquareBound P e)
    (hf : Trace P d f) (hg : Trace P d g) (hn : ∀ x ∈ P.box, 0 ≤ f x) :
    ENat.card (ConnectedComponents {x : P.box | f x.val = 0 ∧ 0 < g x.val}) ≤
      (↑((d+2*n+b+2)^e) : ℕ∞) := by
  classical
  let U := P.box
  have hU := box_open P.lo P.hi
  let S := {x : U | f x.val = 0 ∧ 0 < g x.val}
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  change (k : ℕ∞) ≤ ENat.card (ConnectedComponents S) at hk
  rw [← encard_univ] at hk
  obtain ⟨u, _, hu⟩ := (le_encard_iff_exists_fin_injective _ k).mp hk
  choose x hx using fun i => ConnectedComponents.surjective_coe (u i)
  have hi : Injective (fun i => ConnectedComponents.mk (x i)) :=
    fun i j he => hu ((hx i).symm.trans (he.trans (hx j)))
  obtain ⟨K, p, hc, hd, hr, hy⟩ := barrier (fun i => (x i).val)
  let g' := fun y => g y * eval y p
  have hg' : Trace P (d + 2*n) g' := hg.mul (Trace.base p hd)
  have ht (t : ℝ) : Trace P (d + 2*n) (tilt f g' t) :=
    (hf.mono (Nat.le_add_right _ _)).tilt hg' t
  apply Nat.cast_le.mpr
  refine Morse.level_sample hU hc x hi f g' (hf.cont A)
    (hg'.cont A) hn ?_ ?_ ?_ ?_
  · exact fun i => ⟨(hr i).1, (x i).prop.1, mul_pos (x i).prop.2 (hr i).2⟩
  · intro y hmem hf₀ hp
    have h := pos_of_mul_pos_left hp (hy y hmem).1
    exact ⟨⟨hf₀, h⟩, (hy y hmem).2 (pos_of_mul_pos_right hp h.le)⟩
  · intro t _ y hy'
    have hh := (ht t).smooth A hy'
    exact ⟨hh.differentiableAt (by simp),jet_diff hh⟩
  · exact fun t _ c => (ht t).jet_bound A hrb c

theorem sign_count (A : Dynamics P b) (hrb : SquareBound P e)
    {S T : Set (RealSpace m)} (hs : Signs T D) (he : S = T ∩ P.graph) :
    ENat.card (ConnectedComponents S) ≤ (↑((D+1)*(2*D^2+2*n+b+2)^e : ℕ) : ℕ∞) := by
  let w : P.box → RealSpace m := fun x => P.map x
  have hw : Continuous w := (show ContinuousOn P.map P.box from
    fun _ hx => (A.smooth _ hx).continuousAt.continuousWithinAt).domRestrict
  have hS : S ⊆ range w := by
    rw [he]
    rintro _ ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hp : w ⁻¹' S = w ⁻¹' T := by
    rw [he]
    exact Set.ext fun x => and_iff_left ⟨x.val,x.prop,rfl⟩
  have h : SignBudget w (w ⁻¹' S) D := by
    rw [hp]
    obtain ⟨p,h₁,h₂,h₃⟩ := hs
    exact ⟨p,h₁,h₂,fun x y hxy => h₃ (w x) (w y) hxy⟩
  apply SignBudget.of_levels hw hS h hw
  intro p Q hp hQ hpos
  exact level_count A hrb (Trace.test p hp) (Trace.test Q hQ) (fun y _ => hpos (P.map y))

end SharpPeriods.Criterion
