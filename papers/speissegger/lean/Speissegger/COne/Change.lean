module

public import Speissegger.COne.Written
public import Speissegger.COne.Maps
public import DulacOmin.FamiliesScale

@[expose] public section

/-!
# Compatibility and phase regularity under polynomial changes

The scale and inverse scale are independent parameters
until the final projection. This keeps the change of
variables polynomial on the entire parameter space.
-/

noncomputable section
open Set Dulac Hilbert16 DulacOmin
open Speissegger.Subanalytic

namespace Speissegger.COne

set_option autoImplicit false

variable {A B E : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {V : A × Plane → Plane}

theorem respects_scale (hv : Respects V) : Respects (scaleField V) := by
  let P := (A × ℝ × ℝ) × Plane
  have h₁ : Respects (fun z : P => z.1.1) := respects_fst.comp respects_fst
  have h₂ : Respects (fun z : P => z.1.2) := respects_snd.comp respects_fst
  intro X p K g hg
  exact respects_smul (respects_snd.comp h₂)
    (hv.comp (respects_pair h₁ (respects_smul (respects_fst.comp h₂) respects_snd))) K hg

theorem respects_swap (hv : Respects V) : Respects (swapField V) := by
  have h : Respects (Prod.swap : Plane → Plane) := respects_pair respects_snd respects_fst
  intro X p K g hg
  exact h.comp (hv.comp (respects_pair respects_fst (h.comp respects_snd))) K hg

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem regular_scale (hv : ∀ a, Regular (fun z => V (a,z))) (p : A × ℝ × ℝ) :
    Regular (fun z => scaleField V (p,z)) := by
  intro z hz
  have h : V (p.1,p.2.1 • z) ≠ 0 := fun he => hz (by simp [scaleField,he])
  have hsc : ContDiffAt ℝ 1 (fun w : Plane => p.2.1 • w) z :=
    ContDiffAt.const_smul p.2.1 (show ContDiffAt ℝ 1 id z from contDiffAt_id)
  exact ContDiffAt.const_smul p.2.2 ((hv p.1 _ h).comp z hsc)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem regular_swap (hv : ∀ a, Regular (fun z => V (a,z))) (a : A) :
    Regular (fun z => swapField V (a,z)) := by
  intro z hz
  have h : V (a,z.swap) ≠ 0 := fun he => hz (by simp [swapField,he])
  have hs (p : Plane) : ContDiffAt ℝ 1 (Prod.swap : Plane → Plane) p :=
    contDiffAt_snd.prodMk contDiffAt_fst
  exact (hs _).comp z ((hv a _ h).comp z (hs z))

end Speissegger.COne
