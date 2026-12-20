module

public import PeriodAnalyticDR.Forms

@[expose] public section

/-!
# Analytic forms with coefficients in a flat algebraic bundle
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {k : ℕ} {x : Points X} {s t : Forms F k}

/-- A horizontal coefficient times a pullback of an ordinary form.
The maps to Euclidean space include the coordinates of every
smooth étale chart. -/
structure Term (F : Connection M) (k : ℕ) where
  m : ℕ
  u : Points X → Vec m
  b : Field M
  w : Vec m → Form m k

def Term.valid (e : Term F k) (x : Points X) : Prop :=
  e.b ∈ HodgeComparison.kernel F x ∧ AnalyticAt ℂ e.w (e.u x) ∧
    ∀ a : TangentProbe F x, AnalyticAt ℂ (e.u ∘ a.p) a.z

def Term.eval (e : Term F k) : Forms F k := fun x a =>
  e.b x (a.g x) • (e.w (e.u x)).compContinuousLinearMap (fderiv ℂ (e.u ∘ a.p) a.z)

/-- Local finite sums of holomorphic forms in flat coordinates. -/
inductive LocalForm (F : Connection M) (k : ℕ) (x : Points X) : Forms F k → Prop
  | zero : LocalForm F k x 0
  | add {s t : Forms F k} : LocalForm F k x s → LocalForm F k x t → LocalForm F k x (s+t)
  | smul (c : ℂ) {s : Forms F k} : LocalForm F k x s → LocalForm F k x (c • s)
  | congr {s t : Forms F k} : LocalForm F k x s → (∀ᶠ y in 𝓝 x, s y = t y) → LocalForm F k x t
  | term (e : Term F k) : (∀ᶠ y in 𝓝 x, e.valid y) → LocalForm F k x e.eval

def omega (F : Connection M) (k : ℕ) : Rule (Value F k) where
  atPoint x := {
    carrier := {s | LocalForm F k x s}
    zero_mem' := .zero
    add_mem' := .add
    smul_mem' c _ h := .smul c h }
  congr := .congr

theorem LocalForm.near (h : LocalForm F k x s) : ∀ᶠ y in 𝓝 x, LocalForm F k y s := by
  induction h with
  | zero => exact .of_forall fun _ => .zero
  | add _ _ a b => exact (a.and b).mono fun _ h => .add h.1 h.2
  | smul c _ a => exact a.mono fun _ h => .smul c h
  | congr _ e a => exact (a.and (eventually_eventually_nhds.mpr e)).mono fun _ h => .congr h.1 h.2
  | term e h => exact (eventually_eventually_nhds.mpr h).mono fun _ g => .term e g

end SharpPeriods.AnalyticDR
