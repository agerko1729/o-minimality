module

public import PeriodSchmidFrames.Cover

@[expose] public section

/-!
# An arbitrary lifted basis of a weight quotient in a horizontal frame
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)

variable [TopologicalSpace X] {A : Hodge.Germs V} {test : (ℂ → X) → ℂ → Prop} {l r : ℕ}
  (F : Hodge.Variation A test l) (i : Fin l) {L U : Submodule ℂ (Vec R)} (B : SchmidCoordinates.Frame L U r)

def lift (z : ℂ) := (Y.b z).toLinearMap.comp B.s

structure Moving : Prop where
  flat : Y.Flat A
  test : ∀ z∈upper,test Y.p z
  cont : ∀ z∈upper,ContinuousAt Y.p z
  low : ∀ z∈upper,∀ x,x∈L ↔ Y.b z x∈(F.fibre _).W i.castSucc
  high : ∀ z∈upper,∀ x,x∈U ↔ Y.b z x∈(F.fibre _).W i.succ

namespace Moving
variable {Y F i} (h : Moving Y F i (L := L) (U := U)) {z : ℂ} (hz : z∈upper)
include h hz

theorem basis : (F.fibre _).BasisMod i (lift Y B z) := by
  refine ⟨fun v => (h.high z hz _).mp (B.mem v),
    fun _ t => B.adapted.independent _ ((h.low z hz _).mpr t),?_⟩
  intro x t
  obtain ⟨v,rfl⟩ := (Y.b z).surjective x
  have p := (h.low z hz _).mp (B.residue ((h.high z hz v).mpr t))
  rw [map_sub] at p
  exact ⟨B.q v,p⟩

theorem horizontal (j : ℕ) (p : j≤F.depth i) :
    Hodge.HolomorphicStep (fun k w v => lift Y B w v∈(F.fibre _).step i k) j z := by
  obtain ⟨E,b,e⟩ := h.flat.lifts hz B.s
  have a : (LinearMap.proj (Y.p z)).comp E=lift Y B z := LinearMap.ext (fun v => e.self_of_nhds v)
  apply (F.griffiths _ _ (h.test z hz) _ _ E b (a.symm ▸ h.basis B hz) j p).congr
  filter_upwards [e] with w hw k v
  rw [hw v]
  rfl

theorem stable (v : Vec R) (t : v∈U) : M *ᵥ v∈U := by
  rw [h.high _ (Hodge.shift_upper hz),Y.shift_apply (fun x v => v∈(F.fibre x).W i.succ) hz]
  exact (h.high _ hz _).mp t

theorem difference (v : Vec r) :
    Y.b (z+1) (M *ᵥ B.s v)-lift Y B (z+1) (B.matrix M.mulVecLin *ᵥ v)∈(F.fibre _).W i.castSucc := by
  rw [B.matrix_apply]
  have a := (h.low _ (Hodge.shift_upper hz) _).mp (B.residue (h.stable hz _ (B.mem v)))
  rwa [map_sub] at a
end Moving


end SharpPeriods.SchmidFrames
