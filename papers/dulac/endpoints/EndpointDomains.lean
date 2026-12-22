import EndpointValues

/-!
# Input domains and right sides of the five written equations

Arguments are independent. Slots in the box model are ordered L, b,
B, c, W. The last slot is unused and can always be set to 1.
One positive width bounds the ordinary parameters, gains, amplitudes,
initial state and additive detuning. Clock lengths remain unrestricted
in the prescribed intervals or cone.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.EndpointExpansion

set_option autoImplicit false
open EndpointRules

variable {k m n : ℕ}

abbrev Vec (k : ℕ) := Fin k → ℝ

def small (n : ℕ) (c : ℝ) : Set (Amplitudes n) := {a | ‖a‖ < c}
def state (c : ℝ) : Set ℝ := {z | |z| < c}
def clocks (b : Bool) (c : ℝ) (i : Fin 5) : Set ℝ :=
  if i = 0 then (if b then Ioi 1 else Ioo 0 2) else
  if i = 4 then Ioi 0 else state c

def boxDomain (p : Vec k) (n : ℕ) (b : Bool) (c _l : ℝ) : Set (Args (Vec k) n × ℝ) :=
  (Metric.ball p c ×ˢ (small n c ×ˢ {v | ∀ i, v i ∈ clocks b c i})) ×ˢ state c

def rootDomain (p : Vec k) (n : ℕ) (c _l : ℝ) : Set (Damped.Independent (Vec k) n × ℝ) :=
  (Metric.ball p c ×ˢ (small n c ×ˢ (Ioi 0 ×ˢ Ioi 0))) ×ˢ state c

def twoDomain (p : Vec k) (C : TwoClock.Cone m n) (c _l : ℝ) :
    Set (TwoClock.Input (Vec k) m n × ℝ) :=
  ((Metric.ball p c ×ˢ small m c) ×ˢ (small n c ×ˢ C.region.U)) ×ˢ state c

def largeDomain (p : Vec k) (n : ℕ) (c l : ℝ) : Set (Additive.Input (Vec k) n × ℝ) :=
  (Metric.ball p c ×ˢ (small n c ×ˢ (Additive.domain l c).U)) ×ˢ state c

def annDomain (p : Vec k) (m n : ℕ) (c l : ℝ) :
    Set (Additive.Annulus.Arg (Vec k) m n × ℝ) :=
  ((Metric.ball p c ×ˢ small m c) ×ˢ (small n c ×ˢ (Additive.domain l c).U)) ×ˢ state c

def boxField (B : Box (Vec k) n) (long : Bool) (w : Args (Vec k) n × Dulac.Plane) :=
  let L := w.1.2.2 0
  let b := w.1.2.2 1
  let a := w.1.2.2 2
  let c := w.1.2.2 3
  let F := B.f (w.1.1, profiles B.layers w.1.2.1 L w.2.1, w.2.2)
  let F₀ := B.f (w.1.1, 0, w.2.2)
  let E := exponential B.start (B.lam*L) w.2.1
  if B.weighted then (if long then L*a*E*F else b*E*F)
  else if long then b*F₀ + L*c*(F-F₀) else b*F

def rootField (E : Profile n) (f : KernelArg (Vec k) n → ℝ)
    (w : Damped.Independent (Vec k) n × Dulac.Plane) :=
  let L := w.1.2.2.1
  let W := w.1.2.2.2
  (-W)*w.2.2 + L*(f (w.1.1, profiles E w.1.2.1 L w.2.1, w.2.2) - f (w.1.1, 0, w.2.2))

def twoField (C : TwoClock.Cone m n) (f : KernelArg (Vec k × Amplitudes m) n → ℝ)
    (w : TwoClock.Input (Vec k) m n × Dulac.Plane) :=
  let L := w.1.2.2.1
  let W := w.1.2.2.2
  let p := (w.1.1.1, slow C w.1.1.2 W w.2.1)
  L*(f (p, mixed C w.1.2.1 L W w.2.1, w.2.2) - f (p, 0, w.2.2))

open Hilbert16.Interior.Additive (lower upper delta)

def largeField (E : Profile n) (up : Bool) (f : KernelArg (Vec k) n → ℝ)
    (w : Additive.Input (Vec k) n × Dulac.Plane) :=
  let v := w.1.2.2
  let U := Real.log (upper v / lower v)
  let x := lower v * Real.exp (U * (if up then w.2.1 else 1-w.2.1))
  (-U)*(x+delta v*lower v)*w.2.2 + (if up then 1 else -1)*U*
    (f (w.1.1, powers E w.1.2.1 v x, w.2.2) - f (w.1.1, 0, w.2.2))

def annField (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Vec k × Amplitudes m) n → ℝ)
    (w : Additive.Annulus.Arg (Vec k) m n × Dulac.Plane) :=
  let v := w.1.2.2
  let x := lower v + (upper v-lower v)*w.2.1
  let p := (w.1.1.1, powers S w.1.1.2 v x)
  (upper v-lower v)*(f (p, fast E β w.1.2.1 v x, w.2.2) - f (p, 0, w.2.2))

/-- The indices of the expansion are arbitrary kernel germs and fixed
profiles. A cone with empty interior supplies no generator. -/
inductive Allowed : (P : FiniteSpace) → (ℝ → ℝ → Set (P.X × ℝ)) →
    (P.X × Dulac.Plane → ℝ) → Prop
  | box {k n : ℕ} (p : Vec k) (B : Box (Vec k) n) (long : Bool) (rates : ordinary B)
      (ha : AnalyticAt ℝ B.f (p,0,0)) :
      Allowed (space (Args (Vec k) n)) (boxDomain p n long) (boxField B long)
  | root {k n : ℕ} (p : Vec k) (E : Profile n) (f : KernelArg (Vec k) n → ℝ)
      (rates : listed E) (ha : AnalyticAt ℝ f (p,0,0)) :
      Allowed (space (Damped.Independent (Vec k) n)) (rootDomain p n) (rootField E f)
  | two {k m n : ℕ} (p : Vec k) (C : TwoClock.Cone m n) (f : KernelArg (Vec k × Amplitudes m) n → ℝ)
      (hp : Bridge.pure C) (rates : lattice C) (ha : AnalyticAt ℝ f ((p,0),0,0))
      (hn : C.region.U.Nonempty) :
      Allowed (space (TwoClock.Input (Vec k) m n)) (twoDomain p C) (twoField C f)
  | large {k n : ℕ} (p : Vec k) (E : Profile n) (up : Bool) (f : KernelArg (Vec k) n → ℝ)
      (rates : listed E) (ha : AnalyticAt ℝ f (p,0,0)) :
      Allowed (space (Additive.Input (Vec k) n)) (largeDomain p n) (largeField E up f)
  | annulus {k m n : ℕ} (p : Vec k) (S : Profile m) (E : Profile n) (β : Amplitudes n)
      (f : KernelArg (Vec k × Amplitudes m) n → ℝ)
      (hS : listed S) (hE : listed E) (hβ : ∀ i, rational (β i))
      (ha : AnalyticAt ℝ f ((p,0),0,0)) :
      Allowed (space (Additive.Annulus.Arg (Vec k) m n)) (annDomain p m n) (annField S E β f)

end DulacOmin.EndpointExpansion
