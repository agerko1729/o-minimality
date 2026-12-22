/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneSheet)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Frame
public import Hilbert16.Interior.SceneLogTrack
public import Hilbert16.Interior.SceneAnnular
public import Hilbert16.Interior.SceneAction

@[expose] public section

/-! # Logarithmic dynamics on a prepared annulus -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Diagonal Dulac

variable (𝒱 : System) (U : Generic 𝒱.Index)

abbrev Reading (𝒱 : System) := Point 𝒱.Index → ℝ

structure Sheet where
  t : Reading 𝒱
  v : Reading 𝒱
  dir : Bool
  frame : LocalFrame 𝒱 U t v dir
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x
  Q : FiniteSpace
  n : ℕ
  point : Q.X
  a : 𝒱.Index → Space Q.X n
  r : Fin n → ℚ
  β : Fin n → ℚ
  powers : ∀ i, r i ≠ 0 ∨ β i ≠ 0
  limit : Tendsto (fun x => joint r β (a x.1) (t x) (v x)) U.tested (𝓝 (point,0))
  f : Space Q.X n → ℝ
  analytic : AnalyticAt ℝ f (point,0)
  active : f (point,0) ≠ 0
  B : 𝒱.Index → ℝ
  positive : ∀ᶠ x in U.tested, 0 < B x.1
  l : ℚ
  k : ℚ
  tracked : Track U (fun x => B x.1*Real.exp ((l:ℝ)*t x+(k:ℝ)*v x))
  motion : ∀ᶠ x in U.tested, speed v x ((𝒱.V x.1) x.2) =
    B x.1*Real.exp ((l:ℝ)*t x+(k:ℝ)*v x)*f (joint r β (a x.1) (t x) (v x))*speed t x ((𝒱.V x.1) x.2)

structure SimpleChart where
  t : Reading 𝒱
  z : Reading 𝒱
  dir : Bool
  frame : LocalFrame 𝒱 U t z dir
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x
  Q : FiniteSpace
  n : ℕ
  point : Q.X
  y : ℝ
  a : 𝒱.Index → Space Q.X n
  r : Fin n → ℚ
  powers : ∀ i, r i ≠ 0
  limit : Tendsto (Damping.arg r a t) U.tested (𝓝 (point,0))
  state_limit : Tendsto z U.tested (𝓝 y)
  f : Space Q.X n × ℝ → ℝ
  analytic : AnalyticAt ℝ f ((point,0),y)
  B : 𝒱.Index → ℝ
  positive : ∀ᶠ x in U.tested, 0 < B x.1
  l : ℚ
  tracked : Track U (Action.gain l B t)
  motion : ∀ᶠ x in U.tested, speed z x (𝒱.V x.1 x.2) =
    Action.gain l B t x * f (Damping.arg r a t x,z x) * speed t x (𝒱.V x.1 x.2)

variable {𝒱 U}

namespace Sheet
variable (A : Sheet 𝒱 U)

def price (x : Point 𝒱.Index) := A.B x.1*Real.exp ((A.l:ℝ)*A.t x+(A.k:ℝ)*A.v x)
def current (x : Point 𝒱.Index) := joint A.r A.β (A.a x.1) (A.t x) (A.v x)
def ratio (x : Point 𝒱.Index) := A.price x*A.f (A.current x)

theorem price_pos : ∀ᶠ x in U.tested, 0 < A.price x :=
  A.positive.mono fun _ h => mul_pos h (Real.exp_pos _)

theorem unit_limit : Tendsto (A.f ∘ A.current) U.tested (𝓝 (A.f (A.point,0))) :=
  A.analytic.continuousAt.tendsto.comp A.limit

theorem sign : ∃ e : Bool, ∀ᶠ x in U.tested, 0 < Scene.sign e*A.ratio x := by
  rcases lt_or_gt_of_ne A.active with h|h
  · refine ⟨false,?_⟩
    filter_upwards [A.price_pos,A.unit_limit.eventually_lt_const h] with x hp hv
    simpa [Scene.sign,ratio] using mul_neg_of_pos_of_neg hp hv
  refine ⟨true,?_⟩
  filter_upwards [A.price_pos,A.unit_limit.eventually_const_lt h] with x hp hv
  simpa [Scene.sign,ratio] using mul_pos hp hv

theorem slope (b : Bool) : ∀ᶠ x in U.tested, speed A.v x (oriented b (𝒱.V x.1) x.2) =
    A.ratio x*speed A.t x (oriented b (𝒱.V x.1) x.2) := A.motion.mono fun _ h => orient_speed h b

end Sheet
end Speissegger.Scalar
