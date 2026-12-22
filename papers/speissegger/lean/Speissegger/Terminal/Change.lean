module

public import Speissegger.Terminal.State
public import Speissegger.Prepare.Algebra

@[expose] public section

/-! # Shifts and dilations of a moving affine state -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal.State
open Prepare

variable {α : Type} {U : Generic α} (D : State U) {f : RealAt α}
    (hf : Factor U f) (hn : ∀ᶠ t in U.base, f t ≠ 0)

def shift : State U :=
  ⟨D.b+D.R*f,D.R,D.hb.add (D.hR.mul hf),D.hR,D.nz⟩

def scale : State U :=
  ⟨D.b,D.R*f,D.hb,D.hR.mul hf,(D.nz.and hn).mono fun _ h => mul_ne_zero h.1 h.2⟩

theorem shift_z : ∀ᶠ x in U.tested, (D.shift hf).z x = D.z x - f (project x) := by
  filter_upwards [U.from_base.eventually D.nz] with x h
  simp only [z,shift,Pi.add_apply,Pi.mul_apply]
  field_simp
  ring

theorem scale_z : ∀ᶠ x in U.tested, (D.scale hf hn).z x = D.z x / f (project x) :=
  .of_forall fun _ => (div_div ..).symm

theorem shift_speed : ∀ᶠ x in U.tested, ∀ W,
    speed (D.shift hf).z x W = speed D.z x W - dx f (project x) * W.1 := by
  have hd : ∀ᶠ t in U.base, dx (D.shift hf).b t =
      dx D.b t + (dx D.R t*f t + D.R t*dx f t) := by
    filter_upwards [D.hb.hasDeriv,D.hR.hasDeriv,hf.hasDeriv] with t hb hR h
    exact (hb.add (hR.mul h)).deriv
  filter_upwards [U.from_base.eventually hd, D.differential, (D.shift hf).differential,
    D.shift_z hf,U.from_base.eventually D.nz] with x hd ho hs hz hp W
  rw [hs.2,ho.2,hd,hz,show (D.shift hf).R = D.R from rfl]
  field_simp
  ring

theorem scale_speed : ∀ᶠ x in U.tested, ∀ W,
    speed (D.scale hf hn).z x W =
      (speed D.z x W - dx f (project x) * W.1 * (D.scale hf hn).z x) / f (project x) := by
  have hd : ∀ᶠ t in U.base, dx (D.scale hf hn).R t = dx D.R t*f t + D.R t*dx f t := by
    filter_upwards [D.hR.hasDeriv,hf.hasDeriv] with t hR h
    exact (hR.mul h).deriv
  filter_upwards [U.from_base.eventually hd, D.differential, (D.scale hf hn).differential,
    D.scale_z hf hn,U.from_base.eventually D.nz,U.from_base.eventually hn] with x hd ho hs hz hp h W
  rw [hs.2,ho.2,hd,hz,show (D.scale hf hn).b = D.b from rfl,
    show (D.scale hf hn).R = D.R * f from rfl,Pi.mul_apply]
  field_simp
  ring

end Speissegger.Terminal.State
