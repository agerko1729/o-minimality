module

public import Speissegger.Prepare.Pi
public import Hilbert16.Interior.SceneLocal

@[expose] public section

/-!
# Analytic functions of the state and bounded base features

A kernel has a well-defined frozen analytic germ in the state
variable, even when the base features are singular at the limit.
-/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type}

structure Kernel (U : Generic α) (y : ℝ) where
  E : FiniteSpace
  β : Line α → E.X
  p : E.X
  bounded : Bounded U β p
  F : E.X × ℝ → ℝ
  analytic : AnalyticAt ℝ F (p,y)

namespace Kernel

variable {U : Generic α} {y : ℝ} (A B : Kernel U y)

def eval (z : Point α → ℝ) (x : Point α) := A.F (A.β (project x),z x)

def frozen (t : ℝ) := A.F (A.p,t)
def value := A.frozen y
def active := ¬ A.frozen =ᶠ[𝓝 y] 0

theorem analytic_frozen : AnalyticAt ℝ A.frozen y :=
  A.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem inputs {z : Point α → ℝ} (hz : Tendsto z U.tested (𝓝 y)) :
    Tendsto (fun x => (A.β (project x),z x)) U.tested (𝓝 (A.p,y)) :=
  (A.bounded.tendsto.comp U.from_base).prodMk_nhds hz

theorem limit {z : Point α → ℝ} (hz : Tendsto z U.tested (𝓝 y)) :
    Tendsto (A.eval z) U.tested (𝓝 A.value) :=
  A.analytic.continuousAt.tendsto.comp (A.inputs hz)

def base {s : RealAt α} {p : ℝ} (h : Bounded U s p) (y : ℝ) : Kernel U y :=
  ⟨pack ℝ,s,p,h,Prod.fst,analyticAt_fst⟩

def coordinate (U : Generic α) (y : ℝ) : Kernel U y :=
  ⟨pack ℝ,fun _ => 0,0,Bounded.const _ _,Prod.snd,analyticAt_snd⟩

def apply₂ (f : ℝ × ℝ → ℝ) (hf : AnalyticAt ℝ f (A.value,B.value)) : Kernel U y where
  E := pack (A.E.X × B.E.X)
  β := fun t => (A.β t,B.β t)
  p := (A.p,B.p)
  bounded := A.bounded.pair B.bounded
  F := fun w => f (A.F (w.1.1,w.2),B.F (w.1.2,w.2))
  analytic := by
    have h : AnalyticAt ℝ (fun w : (A.E.X × B.E.X) × ℝ => (w.1.1,w.2))
        ((A.p,B.p),y) := (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have k : AnalyticAt ℝ (fun w : (A.E.X × B.E.X) × ℝ => (w.1.2,w.2))
        ((A.p,B.p),y) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact hf.comp_of_eq ((A.analytic.comp_of_eq h rfl).prod (B.analytic.comp_of_eq k rfl)) rfl

def mul := A.apply₂ B (fun p => p.1*p.2) (analyticAt_fst.mul analyticAt_snd)
def div (hn : B.value ≠ 0) := A.apply₂ B (fun p => p.1/p.2) (analyticAt_fst.div analyticAt_snd hn)
def add := A.apply₂ B (fun p => p.1+p.2) (analyticAt_fst.add analyticAt_snd)
def sub := A.apply₂ B (fun p => p.1-p.2) (analyticAt_fst.sub analyticAt_snd)

def compose {u : ℝ} (D : Kernel U u) (h : D.value = y) : Kernel U u where
  E := pack (A.E.X × D.E.X)
  β := fun t => (A.β t,D.β t)
  p := (A.p,D.p)
  bounded := A.bounded.pair D.bounded
  F := fun w => A.F (w.1.1,D.F (w.1.2,w.2))
  analytic := by
    have k : AnalyticAt ℝ (fun w : (A.E.X × D.E.X) × ℝ => (w.1.2,w.2))
        ((A.p,D.p),u) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact A.analytic.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
      (D.analytic.comp_of_eq k rfl)) (congrArg (Prod.mk A.p) h)

end Kernel
end Speissegger.Prepare
