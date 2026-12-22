module

public import Speissegger.InitialValue.Unique

/-!
# Maximal existence interval

Take all reachable abscissas. Uniqueness makes the ordinates a
function. A local solution through each reachable point agrees with
this function near the point, by composition and uniqueness.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.InitialValue
open Question

set_option autoImplicit false

variable {D : Set Plane} {f : Plane → ℝ} {x : Plane}

theorem local_solution (ho : IsOpen D) (hf : ContDiffOn ℝ 1 f D) (hx : x ∈ D) :
    ∃ u : ℝ → ℝ, u x.1 = x.2 ∧ ∀ᶠ s in 𝓝 x.1, Solves D f u s := by
  obtain ⟨γ, he, ε, hε, hd⟩ :=
    (smooth_velocity ho hf hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x.1
  have hm : x.1 ∈ Ioo (x.1 - ε) (x.1 + ε) := ⟨by linarith, by linarith⟩
  have hg : ∀ᶠ s in 𝓝 x.1, γ s ∈ D :=
    (hd _ hm).continuousAt.eventually (ho.eventually_mem (he.symm ▸ hx))
  refine ⟨fun s => (γ s).2, congrArg Prod.snd he, ?_⟩
  filter_upwards [isOpen_Ioo.eventually_mem hm, hg] with s hs hD
  have h₁ : (γ s).1 = s := by simpa [he] using clock ordConnected_Ioo hm hd s hs
  have hp : (s, (γ s).2) = γ s := Prod.ext h₁.symm rfl
  change (s, (γ s).2) ∈ D ∧ HasDerivAt _ (f (s, (γ s).2)) s
  rw [hp]
  exact ⟨hD, (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs)⟩

theorem maximal (ho : IsOpen D) (hf : ContDiffOn ℝ 1 f D) (hx : x ∈ D) : Maximal D f x := by
  classical
  let S := {s | ∃ t, Reaches D f x (s,t)}
  let u := fun s : ℝ => if h : s ∈ S then Classical.choose h else 0
  have hu {s} (hs : s ∈ S) : Reaches D f x (s, u s) := by
    simp only [u, dite_eq_left hs]
    exact Classical.choose_spec hs
  have he (s t : ℝ) : Reaches D f x (s,t) ↔ s ∈ S ∧ u s = t := by
    constructor
    · intro h
      have hs : s ∈ S := ⟨t, h⟩
      exact ⟨hs, congrArg Prod.snd ((hu hs).unique h ho hf rfl)⟩
    rintro ⟨hs, rfl⟩
    exact hu hs
  have hs : S.OrdConnected := by
    constructor
    intro s hs t ht r hr
    have h := (hu hs).symm.trans (hu ht) ho hf
    obtain ⟨v,hv,_⟩ := h.between (t := r) (mem_uIcc_of_le hr.1 hr.2)
    exact ⟨v, (hu hs).trans hv ho hf⟩
  have hn (s : ℝ) (hs : s ∈ S) : S ∈ 𝓝 s ∧ Solves D f u s := by
    have hx' : (s,u s) ∈ D := (hu hs).symm.start
    obtain ⟨v, hv, hw⟩ := local_solution ho hf hx'
    obtain ⟨l,r,hm,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hw
    have H (t : ℝ) (ht : t ∈ Ioo l r) : t ∈ S ∧ u t = v t := by
      have h : Reaches D f (s,u s) (t,v t) :=
        ⟨v, hv, rfl, fun _ hj => hsub (ordConnected_Ioo.uIcc_subset hm ht hj)⟩
      exact (he t (v t)).mp ((hu hs).trans h ho hf)
    have h' := (isOpen_Ioo.eventually_mem hm).mono H
    have hu' : u =ᶠ[𝓝 s] v := h'.mono fun _ h => h.2
    have hd : HasDerivAt v (f (s,v s)) s := (hsub hm).2
    change v s = u s at hv
    rw [hv] at hd
    exact ⟨h'.mono (fun _ h => h.1), hx', hd.congr_of_eventuallyEq hu'⟩
  obtain ⟨hmem, hval⟩ := (he x.1 x.2).mp (Reaches.self hx)
  refine ⟨S,u,isOpen_iff_mem_nhds.mpr (fun s h => (hn s h).1),hs,hmem,hval,
    fun s h => (hn s h).2, he, ?_⟩
  intro J v hJ hj hv hw
  have H (s) (h : s ∈ J) : s ∈ S ∧ u s = v s :=
    (he s (v s)).mp ⟨v, hv, rfl, fun _ ht => hw _ (hJ.uIcc_subset hj h ht)⟩
  exact ⟨fun s h => (H s h).1, fun s h => (H s h).2.symm⟩

end Speissegger.InitialValue
