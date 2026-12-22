module

public import Speissegger.COne.Maps
public import Speissegger.Recovery.SphereStereo

@[expose] public section

/-! # Algebraic compatibility of stereographic charts -/

noncomputable section
open Set Filter Dulac Speissegger.Subanalytic

namespace Speissegger.Subanalytic.Respects

set_option autoImplicit false

variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ident : Respects (id : A → A) := linear (ContinuousLinearMap.id ℝ A)

theorem first {f : A → E × F} (hf : Respects f) : Respects (fun w => (f w).1) :=
  COne.respects_fst.comp hf

theorem second {f : A → E × F} (hf : Respects f) : Respects (fun w => (f w).2) :=
  COne.respects_snd.comp hf

theorem plus {f g : A → E} (hf : Respects f) (hg : Respects g) : Respects (fun x => f x + g x) :=
  Respects.comp (linear (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) (COne.respects_pair hf hg)

theorem minus {f g : A → E} (hf : Respects f) (hg : Respects g) : Respects (fun x => f x - g x) :=
  Respects.comp (linear (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)) (COne.respects_pair hf hg)

theorem times {f g : A → ℝ} (hf : Respects f) (hg : Respects g) : Respects (fun x => f x * g x) :=
  COne.respects_smul hf hg

theorem quotient {f g : A → ℝ} (hf : Respects f) (hg : Respects g) : Respects (fun x => f x / g x) := by
  intro X p K h hh
  exact K.maps_real (K.div (K.of_maps (hf K hh)) (K.of_maps (hg K hh)))

theorem cut {f : A → E} {D : Set A} (hf : Respects f) (hd : Compatible D) :
    Respects (D.indicator f) := by
  intro X p K g hg L
  by_cases h : ∀ᶠ x in p.u, g x ∈ D
  · refine K.congr (hf K hg L) ?_
    filter_upwards [hd K hg h] with x hx
    exact congrArg L (indicator_of_mem hx f).symm
  refine K.congr (K.const 0) ?_
  filter_upwards [hd.compl K hg (Ultrafilter.eventually_not.mpr h)] with x hx
  change 0 = L (D.indicator f (g x))
  rw [indicator_of_notMem hx f,map_zero]

end Speissegger.Subanalytic.Respects

namespace Speissegger.COne.Spherical

open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {f g : A → Space} {z : A → Plane}

theorem respects_dot (hf : Respects f) (hg : Respects g) :
    Respects (fun w => dot (f w) (g w)) := by
  intro X p K v hv
  exact Respects.plus (Respects.plus
    (Respects.times (Respects.first (Respects.first hf)) (Respects.first (Respects.first hg)))
    (Respects.times (Respects.second (Respects.first hf)) (Respects.second (Respects.first hg))))
    (Respects.times (Respects.second hf) (Respects.second hg)) K hv

theorem respects_reflect (hf : Respects f) (hg : Respects g) :
    Respects (fun w => reflect (f w) (g w)) := by
  intro X p K v hv
  exact Respects.minus hg (respects_smul (Respects.times (Respects.const (2:ℝ)) (respects_dot hf hg)) hf) K hv

theorem globe_compatible : Compatible globe := by
  intro X p K v hv ht
  exact Respects.equal (respects_dot Respects.ident Respects.ident) (Respects.const (1:ℝ)) K hv ht

theorem respects_size (hz : Respects z) : Respects (fun w => size (z w)) := by
  intro X p K v hv
  exact Respects.plus (Respects.plus (Respects.const (1:ℝ)) (Respects.times hz.first hz.first))
    (Respects.times hz.second hz.second) K hv

theorem respects_embed (hz : Respects z) : Respects (fun w => embed (z w)) := by
  have hs : Respects (fun w => size (z w)) := respects_size hz
  have c : Respects (fun _ : A => (2:ℝ)) := Respects.const _
  intro X p K v hv
  exact respects_pair (respects_pair (Respects.quotient (Respects.times c hz.first) hs)
    (Respects.quotient (Respects.times c hz.second) hs))
    (Respects.minus (Respects.const (1:ℝ)) (Respects.quotient c hs)) K hv

theorem respects_velocity (hz : Respects z) (hg : Respects g) :
    Respects (fun w => velocity (z w) (g w)) := by
  have h : Respects (fun w => size (z w)/2) := Respects.quotient (respects_size hz) (Respects.const (2:ℝ))
  intro X p K v hv
  exact respects_pair (Respects.times h (Respects.plus (Respects.first hg.first) (Respects.times hz.first hg.second)))
    (Respects.times h (Respects.plus (Respects.second hg.first) (Respects.times hz.second hg.second))) K hv

theorem respects_paint (hf : Respects f) (hz : Respects z) :
    Respects (fun w => paint (f w) (z w)) := respects_reflect hf (respects_embed hz)

end Speissegger.COne.Spherical
