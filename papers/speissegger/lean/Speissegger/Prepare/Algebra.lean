module

public import Speissegger.Prepare.TwoVariable
public import Speissegger.Profiles
public import Speissegger.Prepare.Pi
public import Speissegger.Prepare.Powers

@[expose] public section

/-! # The algebra of prepared base functions -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type} {U : Generic α}

theorem Bounded.factor {f : RealAt α} {l : ℝ} (h : Bounded U f l) : Factor U f := by
  obtain ⟨A⟩ := h
  obtain ⟨P⟩ := Speissegger.Profiles.present U A.controlled (A.limit.mono_left U.line_le)
  refine (two_variable P.b_limit P.hz P.hw P.z_limit P.w_limit P.product
    (A.analytic.comp_of_eq P.analytic P.origin)).congr ?_
  filter_upwards [P.equal,A.equal] with t h k
  exact (congrArg A.read h.symm).trans k.symm

end Speissegger.Prepare

namespace Speissegger.Prepare.Factor

variable {α : Type} {U : Generic α} {f g : RealAt α}

theorem add_of_le (h : Factor U f) (k : Factor U g)
    (hle : ∀ᶠ t in U.line, |g t| ≤ |f t|) : Factor U (f+g) := by
  rcases h.either with he | he
  · exact k.congr (he.mono fun z hz => by simp [hz])
  obtain ⟨l,hl⟩ := h.divided k hle
  refine (h.mul ((Bounded.const U 1).add hl).factor).congr ?_
  filter_upwards [he] with z hz
  change f z*(1+g z/f z) = f z+g z
  field_simp

theorem add (h : Factor U f) (k : Factor U g) : Factor U (f+g) := by
  by_cases hh : ∀ᶠ t in U.line, |g t| ≤ |f t|
  · exact h.add_of_le k hh
  rw [add_comm]
  exact k.add_of_le h ((Ultrafilter.eventually_not.mpr hh).mono fun _ h => le_of_not_ge h)

theorem sub (h : Factor U f) (k : Factor U g) : Factor U (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type} (s : Finset ι) {v : ι → RealAt α}
    (hv : ∀ i ∈ s, Factor U (v i)) : Factor U (fun p => ∑ i ∈ s, v i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const U 0
  | @insert i t hi ih =>
    have ht := (hv i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))
    exact ht.congr (.of_forall fun x => (Finset.sum_insert (f := fun j => v j x) hi).symm)

theorem inv (h : Factor U f) : Factor U (fun z => (f z)⁻¹) :=
  ((const U 1).div h).congr (.of_forall fun _ => one_div _)

theorem of_bounded (h : Factor U f) {r : ℝ} (hr : ∀ᶠ z in U.line, |f z| ≤ r) :
    ∃ l, Bounded U f l := by
  have hm : Icc (-r) r ∈ U.line.map f := hr.mono fun _ h => abs_le.mp h
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨l,h.bounded hl⟩

end Speissegger.Prepare.Factor

