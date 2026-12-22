module

public import Speissegger.Subanalytic.Approx.Coordinate

/-! # Analytic factors in an affine coordinate -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior

structure Kernel (K : Algebra p) (y : ℝ) where
  E : FiniteSpace
  β : X → E.X
  q : E.X
  bounded : K.Maps β
  limit : Tendsto β p.l (𝓝 q)
  F : E.X × ℝ → ℝ
  analytic : AnalyticAt ℝ F (q,y)

namespace Kernel

variable {y : ℝ} (A B : Kernel K y)

def eval (z : X → ℝ) (x : X) := A.F (A.β x,z x)
def frozen (u : ℝ) := A.F (A.q,u)
def value := A.frozen y
def active := ¬ A.frozen =ᶠ[𝓝 y] 0

theorem tendsto {z : X → ℝ} (hz : Tendsto z p.l (𝓝 y)) :
    Tendsto (A.eval z) p.l (𝓝 A.value) :=
  A.analytic.continuousAt.tendsto.comp (A.limit.prodMk_nhds hz)

def base (K : Algebra p) (y : ℝ) {g : X → ℝ} {a : ℝ} (hg : K.mem g) (h : Tendsto g p.l (𝓝 a)) :
    Kernel K y := ⟨pack ℝ,g,a,K.maps_real hg,h,Prod.fst,analyticAt_fst⟩

def one (K : Algebra p) (y : ℝ) := base K y (K.const 1) tendsto_const_nhds

def coordinate (K : Algebra p) (y : ℝ) : Kernel K y :=
  ⟨pack ℝ,fun _ => 0,0,K.maps_const 0,tendsto_const_nhds,Prod.snd,analyticAt_snd⟩

def map (F : ℝ → ℝ) (h : AnalyticAt ℝ F A.value) : Kernel K y :=
  ⟨A.E,A.β,A.q,A.bounded,A.limit,F ∘ A.F,h.comp_of_eq A.analytic rfl⟩

def apply₂ (F : ℝ × ℝ → ℝ) (hF : AnalyticAt ℝ F (A.value,B.value)) : Kernel K y where
  E := pack (A.E.X × B.E.X)
  β := fun x => (A.β x,B.β x)
  q := (A.q,B.q)
  bounded := K.maps_pair A.bounded B.bounded
  limit := A.limit.prodMk_nhds B.limit
  F := fun w => F (A.F (w.1.1,w.2),B.F (w.1.2,w.2))
  analytic := by
    have h : AnalyticAt ℝ (fun w : (A.E.X × B.E.X) × ℝ => (w.1.1,w.2))
        ((A.q,B.q),y) := (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have k : AnalyticAt ℝ (fun w : (A.E.X × B.E.X) × ℝ => (w.1.2,w.2))
        ((A.q,B.q),y) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact hF.comp_of_eq ((A.analytic.comp_of_eq h rfl).prod (B.analytic.comp_of_eq k rfl)) rfl

def mul := A.apply₂ B (fun p => p.1*p.2) (analyticAt_fst.mul analyticAt_snd)
def div (hn : B.value ≠ 0) := A.apply₂ B (fun p => p.1/p.2) (analyticAt_fst.div analyticAt_snd hn)
def add := A.apply₂ B (fun p => p.1+p.2) (analyticAt_fst.add analyticAt_snd)

def compose {u : ℝ} (C : Kernel K u) (h : C.value = y) : Kernel K u where
  E := pack (A.E.X × C.E.X)
  β := fun x => (A.β x,C.β x)
  q := (A.q,C.q)
  bounded := K.maps_pair A.bounded C.bounded
  limit := A.limit.prodMk_nhds C.limit
  F := fun w => A.F (w.1.1,C.F (w.1.2,w.2))
  analytic := by
    have k : AnalyticAt ℝ (fun w : (A.E.X × C.E.X) × ℝ => (w.1.2,w.2))
        ((A.q,C.q),u) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact A.analytic.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
      (C.analytic.comp_of_eq k rfl)) (congrArg (Prod.mk A.q) h)

end Kernel

structure Data (K : Algebra p) (v f : X → ℝ) where
  D : Coordinate K v
  A : Kernel K D.y
  G : X → ℝ
  gain : K.mem G
  unit : A.value ≠ 0
  identity : ∀ᶠ x in p.l, f x = G x * A.eval D.z x

def Represented (K : Algebra p) (v f : X → ℝ) := Nonempty (Data K v f)

namespace Represented

theorem base (h : Approximable K v) (hf : K.mem f) : Represented K v f := by
  obtain ⟨D,_⟩ := Coordinate.origin h
  exact ⟨⟨D,Kernel.one K D.y,f,hf,one_ne_zero,.of_forall fun x => (mul_one (f x)).symm⟩⟩

theorem variable_of (h : Approximable K v) : Represented K v v := by
  obtain ⟨D,hb,hn⟩ := Coordinate.origin h
  refine ⟨⟨D,Kernel.coordinate K D.y,D.r,D.hr,hn,?_⟩⟩
  filter_upwards [D.identity] with x hx
  change v x = D.r x * D.z x
  simpa only [hb,Pi.zero_apply,zero_add] using hx

theorem congr (h : Represented K v f) (he : f =ᶠ[p.l] g) : Represented K v g := by
  let T := h.some
  exact ⟨⟨T.D,T.A,T.G,T.gain,T.unit,he.symm.trans T.identity⟩⟩

theorem gain (h : Represented K v f) (hg : K.mem g) : Represented K v (g*f) := by
  let T := h.some
  refine ⟨⟨T.D,T.A,g*T.G,K.mul hg T.gain,T.unit,?_⟩⟩
  filter_upwards [T.identity] with x he
  simp only [Pi.mul_apply,he,mul_assoc]

end Represented
end Approx
end Speissegger.Subanalytic
