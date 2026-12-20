module

public import PeriodHodgeComparison.Primal

@[expose] public section

/-!
# The analytic covariant derivative in horizontal frames
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

variable (F : Connection M)

/-- A probe tangent and a local horizontal dual. In flat coordinates
the scalar differential of the contraction is the contraction of
the covariant derivative. -/
structure TangentProbe (x : Schemes.Point X) where
  n : ℕ
  p : Vec n → Schemes.Point X
  z : Vec n
  center : p z = x
  test : Probe p z
  O : Set (Schemes.Point X)
  neighborhood : O ∈ 𝓝 x
  g : DualSection M
  flat : Horizontal F O g

namespace TangentProbe

variable {F} {x : Schemes.Point X} (a : TangentProbe F x)

def read (s : Field M) (v : Vec a.n) := s (a.p v) (a.g (a.p v))

def covariant (s : Field M) := fderiv ℂ (a.read s) a.z

theorem germ {s t : Field M} (h : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.read s =ᶠ[𝓝 a.z] a.read t := by
  have he : Tendsto a.p (𝓝 a.z) (𝓝 x) := by
    simpa only [ContinuousAt, a.center] using a.test.continuous
  filter_upwards [he.eventually h] with w hw
  exact congrArg (fun b : Fibre M (a.p w) => b (a.g _)) hw

theorem constant {s : Field M} (h : s ∈ kernel F x) :
    a.read s =ᶠ[𝓝 a.z] fun _ => s x (a.g x) := by
  have he : Tendsto a.p (𝓝 a.z) (𝓝 x) := by
    simpa only [ContinuousAt, a.center] using a.test.continuous
  exact he.eventually (h _ a.neighborhood a.g a.flat)

/-- On an algebraic section this differential agrees with the
connection on sections of the sheaf, for every tangent lift. -/
theorem algebraic (U : Op X) (hx : x ∈ Op.locus U) (ω : Op.sections U M) {v δ}
    (ht : Tangent U a.p a.z v δ) :
    a.covariant (sectionValue ω) v = sectionValue ((F.affine U).apply δ ω) x (a.g x) := by
  have h := a.flat.rule _ _ a.test (a.center.symm ▸ mem_of_mem_nhds a.neighborhood)
    U (a.center.symm ▸ hx) _ _ ht ω
  change a.covariant (sectionValue ω) v = sectionValue ((F.affine U).apply δ ω) (a.p a.z) (a.g (a.p a.z)) at h
  rwa [a.center] at h

end TangentProbe

def Holomorphic (x : Schemes.Point X) (s : Field M) : Prop :=
  ∀ a : TangentProbe F x, AnalyticAt ℂ (a.read s) a.z

def Closed (x : Schemes.Point X) (s : Field M) : Prop :=
  Holomorphic F x s ∧ ∀ a : TangentProbe F x, a.covariant s = 0

theorem closed_of_kernel {x : Schemes.Point X} {s : Field M} (h : s ∈ kernel F x) : Closed F x s :=
  ⟨fun a => analyticAt_const.congr (a.constant h).symm, fun a => by
    rw [TangentProbe.covariant, (a.constant h).fderiv_eq, fderiv_const_apply]⟩

theorem holomorphic_algebraic {O : X.left.Opens} (ω : Γ(M,O)) {x : Schemes.Point X}
    (hx : Schemes.origin x ∈ O) : Holomorphic F x (sectionValue ω) := by
  obtain ⟨U, hu, he⟩ := Op.neighborhood O _ hx
  intro a
  have h := a.flat.analytic _ _ a.test (a.center.symm ▸ mem_of_mem_nhds a.neighborhood)
    U (a.center.symm ▸ hu) (Stalk.cut M he ω)
  apply h.congr
  filter_upwards [a.test.continuous.eventually ((Op.open_locus U).mem_nhds (a.center.symm ▸ hu))] with w hw
  exact (a.g _).restrict he hw ω

end SharpPeriods.HodgeComparison
