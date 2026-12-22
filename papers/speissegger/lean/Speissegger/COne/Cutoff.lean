module

public import Speissegger.COne.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# Extending a regular field off a compact arc

On a closed subset of its regular locus the field agrees with
a globally C¹ field. No definability of this auxiliary cutoff
is asserted or required.
-/

noncomputable section
open Set Filter Topology Dulac

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane}

theorem Regular.open_nonzero (hV : Regular V) : IsOpen {x | V x ≠ 0} :=
  isOpen_iff_mem_nhds.mpr fun x hx => (hV x hx).continuousAt.eventually_ne hx

theorem Regular.extend (hV : Regular V) {C : Set Plane} (hc : IsClosed C)
    (hsub : C ⊆ {x | V x ≠ 0}) : ∃ W, ContDiff ℝ 1 W ∧ EqOn W V C := by
  obtain ⟨U,hu,hCU,hU⟩ := normal_exists_closure_subset hc hV.open_nonzero hsub
  obtain ⟨f,hf,hdf,hpf⟩ := hu.exists_contDiff_support_eq (n := 1)
  obtain ⟨g,hg,hdg,hpg⟩ := hc.isOpen_compl.exists_contDiff_support_eq (n := 1)
  have hfn (x) : f x ≠ 0 ↔ x ∈ U := by rw [← hf]; rfl
  have hgn (x) : g x ≠ 0 ↔ x ∉ C := by rw [← mem_compl_iff,← hg]; rfl
  have hsum (x) : f x + g x ≠ 0 := by
    have hf' := (hpf (mem_range_self x)).1
    have hg' := (hpg (mem_range_self x)).1
    by_cases hx : x ∈ C
    · exact (add_pos_of_pos_of_nonneg (hf'.lt_of_ne' ((hfn x).mpr (hCU hx))) hg').ne'
    exact (add_pos_of_nonneg_of_pos hf' (hg'.lt_of_ne' ((hgn x).mpr hx))).ne'
  let F := fun x => f x / (f x + g x)
  have hF : ContDiff ℝ 1 F := hdf.div (hdf.add hdg) hsum
  let W := fun x => F x • V x
  refine ⟨W,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ closure U
    · exact hF.contDiffAt.smul (hV _ (hU hx))
    have he : W =ᶠ[𝓝 x] fun _ => (0 : Plane) := by
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with z hz
      have h : f z = 0 := not_ne_iff.mp (fun hn => hz (subset_closure ((hfn z).mp hn)))
      simp [W,F,h]
    exact contDiffAt_const.congr_of_eventuallyEq he
  intro x hx
  have hz : g x = 0 := not_ne_iff.mp (fun hn => (hgn x).mp hn hx)
  simp [W,F,hz,(hfn x).mpr (hCU hx)]

end Speissegger.COne
