module

public import Speissegger.Prepare.Pi

@[expose] public section

/-! # Choosing a scale for finitely many base coefficients -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α ι : Type} [Fintype ι] {U : Generic α}

theorem maximal_index [Nonempty ι] {X : Type} (l : Ultrafilter X) (g : X → ι → ℝ) :
    ∃ i, ∀ᶠ z in l, ∀ j, g z j ≤ g z i := by
  have h : ∀ᶠ z in l, ∃ i, ∀ j, g z j ≤ g z i := by
    refine .of_forall fun z => ?_
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (g z) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  exact Ultrafilter.eventually_exists_iff.mp h

theorem Factor.lift_zero {f : RealAt α} (h : Factor U f) (he : f =ᶠ[U.line] 0) :
    f =ᶠ[U.base] 0 := by
  rcases h.either with hn | hn
  · exact hn
  obtain ⟨x,hx,hx'⟩ := (he.and (hn.filter_mono U.line_le)).exists
  exact (hx' hx).elim

theorem Factor.normalize {g : Line α → ι → ℝ} (hg : ∀ i, Factor U (fun t => g t i)) :
    g =ᶠ[U.base] 0 ∨ ∃ (d : RealAt α) (v : Line α → ι → ℝ) (u : ι → ℝ),
      Factor U d ∧ (∀ᶠ t in U.base, d t ≠ 0) ∧ Bounded U v u ∧ u ≠ 0 ∧
      ∀ᶠ t in U.base, g t = d t • v t := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact .inl (.of_forall fun _ => Subsingleton.elim _ _)
  obtain ⟨j,hj⟩ := maximal_index U.line (fun z i => |g z i|)
  let d := fun t => g t j
  rcases (hg j).either with hd | hd
  · left
    have hh (i) : (fun t => g t i) =ᶠ[U.base] 0 := by
      apply (hg i).lift_zero
      filter_upwards [hj,hd.filter_mono U.line_le] with t h e
      specialize h i
      simpa [e] using h
    exact (eventually_all.mpr hh).mono fun _ h => funext h
  right
  let v := fun t i => g t i / d t
  have h (i : ι) : ∃ l, Bounded U (fun t => v t i) l :=
    (hg j).divided (hg i) (hj.mono fun _ h => h i)
  choose u hu using h
  have he : (fun t => v t j) =ᶠ[U.line] (fun _ => 1) :=
    (hd.filter_mono U.line_le).mono fun _ h => div_self h
  have hh : u j = 1 := tendsto_nhds_unique ((hu j).tendsto.mono_left U.line_le)
    (tendsto_const_nhds.congr' he.symm)
  refine ⟨d,v,u,hg j,hd,Bounded.pi hu,?_,?_⟩
  · intro h0
    simp [h0] at hh
  filter_upwards [hd] with t ht
  funext i
  exact (mul_div_cancel₀ _ ht).symm

end Speissegger.Prepare
