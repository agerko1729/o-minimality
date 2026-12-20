module

public import Mathlib.Topology.Homotopy.Lifting
public import PeriodCurveComparison.Unique
public import PeriodEtale.Covering

@[expose] public section

/-!
# The covering of horizontal germs
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}
variable (ho : IsOpen U) (h : Hol A U)

structure Patch (A : ℂ → Mat r) (U : Set ℂ) (p : U) where
  V : Set ℂ
  openV : IsOpen V
  sub : V ⊆ U
  center : p.val ∈ V
  frame : Frame A V

def patch (p : U) : Patch A U p := Classical.choice (by
  obtain ⟨V,hv,hs,hp,⟨F⟩⟩ := local_frame ho h p.property
  exact ⟨⟨V,hv,hs,hp,F⟩⟩)

def Patch.at {p : U} (P : Patch A U p) (x : U) : Vector r ≃ Vector r :=
  if hx : x.val ∈ P.V then P.frame.basis x.val hx else Equiv.refl _

theorem Patch.eqn {p : U} (P : Patch A U p) {x : U} (hx : x.val ∈ P.V) (a : Vector r) :
    P.at x a = P.frame.forward x.val *ᵥ a := by rw [Patch.at,dite_eq_left hx]; rfl

def atlas : Etale.Atlas U (Vector r) where
  U i := Subtype.val ⁻¹' (patch ho h i).V
  isOpen i := (patch ho h i).openV.preimage continuous_subtype_val
  center i := (patch ho h i).center
  frame i := (patch ho h i).at
  uniq i j x hi hj c d he := by
    let C := patch ho h i
    let G := patch ho h j
    rw [C.eqn hi,G.eqn hj] at he
    have hv := C.openV.mem_nhds hi
    have hw := G.openV.mem_nhds hj
    have he' := C.frame.unique hv hv hw (C.frame.solves c) (G.frame.solves d) he
    have ht : Tendsto (Subtype.val : U → ℂ) (𝓝 x) (𝓝 x.val) := continuous_subtype_val.tendsto x
    filter_upwards [ht hv,ht hw,ht.eventually he'] with t hv hw e
    rw [C.eqn hv,G.eqn hw,e]

include ho h in
/-- A solution on a simply connected open is determined by one value. -/
theorem column [SimplyConnectedSpace U] (hz : z ∈ U) (v : Vector r) :
    ∃ y, Column A U y ∧ y z = v := by
  have := ho.locallyPathConnectedSpace
  let S := atlas ho h
  let x : U := ⟨z,hz⟩
  obtain ⟨g,⟨hg,hs⟩,_⟩ := S.covering.existsUnique_continuousMap_lifts
    (ContinuousMap.id U) x (⟨x,v⟩ : S.Total) rfl
  have ep (t : U) : (g t).point = t := congrFun hs t
  let y := fun w => if hw : w ∈ U then (g ⟨w,hw⟩).value else 0
  have ey (t : U) : y t.val = (g t).value := by simp [y,t.property]
  refine ⟨y,?_,(ey x).trans (congrArg (fun a : S.Total => a.value) hg)⟩
  intro w hw
  let t : U := ⟨w,hw⟩
  let P := patch ho h t
  let b := (P.at t).symm (g t).value
  have he : g t ∈ S.sheet t b := by
    change (g t).point.val ∈ P.V ∧ (g t).value = P.at (g t).point b
    rw [ep]
    exact ⟨P.center,((P.at t).apply_symm_apply _).symm⟩
  have heq : y =ᶠ[𝓝 w] fun x => P.frame.forward x *ᵥ b := by
    rw [← ho.nhdsWithin_eq hw]
    apply (eventually_nhds_subtype_iff U t _).mp
    filter_upwards [g.continuous.continuousAt ((S.open_sheet t b).mem_nhds he)] with p hp
    change (g p).point.val ∈ P.V ∧ (g p).value = P.at (g p).point b at hp
    rw [ep] at hp
    exact (ey p).trans (hp.2.trans (P.eqn hp.1 b))
  rw [heq.self_of_nhds]
  exact (P.frame.solves b w P.center).congr_of_eventuallyEq heq

end SharpPeriods.CurveComparison
