module

public import PeriodAnalyticDR.Terms

@[expose] public section

/-!
# Local smooth coordinates with a horizontal frame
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

variable {y : Points X}

/-- Local coordinates, inverse parametrization and a horizontal
dual frame, all on the same smooth stratum. -/
structure Patch (F : Connection M) where
  n : ℕ
  u : Points X → Vec n
  p : Vec n → Points X
  D : AlgebraicBundle.Local F

namespace Patch

variable (B : Patch F)

structure Good (x : Points X) : Prop where
  mem : x ∈ B.D.O
  chart : Probe B.p (B.u x)
  inverse : B.p (B.u x) = x
  continuous : ContinuousAt B.u x
  coord : ∀ a : TangentProbe F x, AnalyticAt ℂ (B.u ∘ a.p) a.z

def vector (i : Fin B.D.r) := B.D.family (Pi.basisFun ℂ (Fin B.D.r) i)

def dual (i : Fin B.D.r) := constantSection B.D (LinearMap.proj i)

abbrev probe (h : B.Good x) (i : Fin B.D.r) : TangentProbe F x :=
  ⟨B.n, B.p, B.u x, h.inverse, h.chart, B.D.O, B.D.opened.mem_nhds h.mem,
    B.vector i, B.D.flat _⟩

def lift (i : Fin B.D.r) (ω : Vec B.n → Form B.n k) : Term F k :=
  ⟨B.n, B.u, B.dual i, ω⟩

theorem pull_eq (hx : B.Good x) (hy : B.Good y) (i : Fin B.D.r) (s : Forms F k) :
    pull (B.probe hx i) s (B.u y) = s y (B.probe hy i) :=
  center (B.probe hy i) s

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem valid (h : B.Good x) (i : Fin B.D.r) {ω : Vec B.n → Form B.n k}
    (hw : AnalyticAt ℂ ω (B.u x)) : (B.lift i ω).valid x :=
  ⟨constant_mem B.D h.mem _, hw, h.coord⟩

theorem exists_near (F : Connection M) (x : Points X) :
    ∃ B : Patch F, ∀ᶠ y in 𝓝 x, B.Good y := by
  obtain ⟨D, hD, _⟩ := AlgebraicBundle.solutions F x Filter.univ_mem
  obtain ⟨C, hx⟩ := AlgebraicBundle.neighborhood M x
  obtain ⟨t, Z, b, _, hi, _, _, hu, _⟩ := C.near _ hx Set.univ Filter.univ_mem
  let B : Patch F := ⟨_, C.coord t Z, C.path t Z, D⟩
  refine ⟨B, ?_⟩
  filter_upwards [D.opened.mem_nhds hD, (C.open_region t Z b).mem_nhds hu] with y hy hy'
  refine ⟨hy, C.probe t Z (hi hy'.2.2.2), C.inverse t Z b hy', ?_,
    fun a => (C.coord_probe t Z a.test (a.center.symm ▸ hy'.1)).1⟩
  apply continuousAt_pi.mpr
  intro i
  have h := (Op.continuous C.U (C.t i) hy'.1).sub (continuousAt_const (y := (C.part t).u Z.center i))
  exact h.congr_of_eventuallyEq (((Op.open_locus C.U).eventually_mem hy'.1).mono
    fun _ hz => C.coord_eq t Z hz i)

end Patch

end SharpPeriods.AnalyticDR
