module

public import Speissegger.Prepare.Kernel
public import Speissegger.Prepare.Algebra

@[expose] public section

/-! # Analytic dependence on finitely many small Laurent monomials -/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type}

structure Mixed (U : Generic α) (w : Point α → ℝ) where
  E : FiniteSpace
  β : Line α → E.X
  p : E.X
  bounded : Bounded U β p
  I : Type
  [count : Fintype I]
  c : I → RealAt α
  hc : ∀ i, Factor U (c i)
  n : I → ℤ
  small : ∀ i, Tendsto (fun x => c i (project x) * w x ^ n i) U.tested (𝓝 0)
  F : E.X × (I → ℝ) → ℝ
  analytic : AnalyticAt ℝ F (p,0)

attribute [instance] Mixed.count

theorem Factor.zpow {U : Generic α} {f : RealAt α} (h : Factor U f) (n : ℤ) :
    Factor U (fun x => f x ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa using (h.pow (n+1)).inv

namespace Mixed
variable {U : Generic α} {w : Point α → ℝ} (A B : Mixed U w)

def profile (x : Point α) (i : A.I) := A.c i (project x) * w x ^ A.n i

def eval (x : Point α) := A.F (A.β (project x), A.profile x)

def value := A.F (A.p,0)

theorem limit : Tendsto A.eval U.tested (𝓝 A.value) :=
  A.analytic.continuousAt.tendsto.comp ((A.bounded.tendsto.comp U.from_base).prodMk_nhds
    (tendsto_pi_nhds.mpr A.small))

def scale {z : Point α → ℝ} {g : RealAt α} (hg : Factor U g)
    (he : ∀ᶠ x in U.tested, w x = g (project x) * z x) : Mixed U z where
  E := A.E
  β := A.β
  p := A.p
  bounded := A.bounded
  I := A.I
  c i t := A.c i t * g t ^ A.n i
  hc i := (A.hc i).mul (hg.zpow _)
  n := A.n
  small i := (A.small i).congr' (he.mono fun x h => by rw [h,mul_zpow,← mul_assoc])
  F := A.F
  analytic := A.analytic

theorem scale_eval {z : Point α → ℝ} {g : RealAt α} (hg : Factor U g)
    (he : ∀ᶠ x in U.tested, w x = g (project x) * z x) :
    A.eval =ᶠ[U.tested] (A.scale hg he).eval := by
  filter_upwards [he] with x h
  apply congrArg (fun v => A.F (A.β (project x),v))
  funext i
  dsimp [profile,scale]
  rw [h,mul_zpow,mul_assoc]

def div (hn : B.value ≠ 0) : Mixed U w where
  E := pack (A.E.X × B.E.X)
  β := fun t => (A.β t,B.β t)
  p := (A.p,B.p)
  bounded := A.bounded.pair B.bounded
  I := A.I ⊕ B.I
  c := Sum.elim A.c B.c
  hc := by rintro (i | i); exact A.hc i; exact B.hc i
  n := Sum.elim A.n B.n
  small := by rintro (i | i); exact A.small i; exact B.small i
  F := fun x => A.F (x.1.1,x.2 ∘ Sum.inl) / B.F (x.1.2,x.2 ∘ Sum.inr)
  analytic := by
    let X := (A.E.X × B.E.X) × ((A.I ⊕ B.I) → ℝ)
    let p : X := ((A.p,B.p),0)
    have hh : AnalyticAt ℝ (fun x : X => x.2) p := analyticAt_snd
    have ha : AnalyticAt ℝ (fun x : X => x.2 ∘ Sum.inl) p :=
      AnalyticAt.pi fun i => analyticAt_pi_iff.mp hh (.inl i)
    have hb : AnalyticAt ℝ (fun x : X => x.2 ∘ Sum.inr) p :=
      AnalyticAt.pi fun i => analyticAt_pi_iff.mp hh (.inr i)
    exact (A.analytic.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod ha) rfl).div
      (B.analytic.comp_of_eq ((analyticAt_snd.comp analyticAt_fst).prod hb) rfl) hn

theorem div_eval (hn : B.value ≠ 0) (x : Point α) :
    (A.div B hn).eval x = A.eval x / B.eval x := rfl

end Mixed
end Speissegger.Prepare
