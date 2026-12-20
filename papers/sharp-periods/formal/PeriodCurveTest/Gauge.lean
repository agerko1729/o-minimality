module

public import PeriodCurveTest.Path
public import PeriodCurveTest.Matrix
public import PeriodCurveTest.Frame

@[expose] public section

/-!
# Transporting a genuine disc fundamental solution to a stable lattice
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter Matrix Exponential DiscGerm

namespace Arc

variable {A : Type} [CommRing A] [Algebra ℂ A] {c : ℝ} (γ : Arc A c)
  {n r : ℕ} (u : Fin n → A) (Y : Fin n → Matrix (Fin r) (Fin r) A)

theorem equation_analytic (z : ℂ) (hz : z ≠ 0) (hc : ‖z‖ < Real.exp c) (i j : Fin r) :
    AnalyticAt ℂ (fun t => γ.matrix u Y t i j) z := by
  let w (k : Fin n) (t : ℂ) := (t * deriv (fun x => γ.point x (u k)) t) * γ.point t (Y k i j)
  have hw (k) : AnalyticAt ℂ (w k) z :=
    (analyticAt_id.mul (γ.analytic _ z hz hc).deriv).mul (γ.analytic _ z hz hc)
  rw [show (fun t => γ.matrix u Y t i j) = ∑ k, w k by funext t;rw [Finset.sum_apply];rfl]
  exact Finset.univ.analyticAt_sum (fun k _ => hw k)

theorem solution : Nonempty (Disc.LogSolution (γ.matrix u Y) c) := Disc.solution_on (γ.equation_analytic u Y)

end Arc

namespace Expansion

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  {T : Trait ℂ R L} (V : Expansion T) {r : ℕ}

def hol (A : Matrix (Fin r) (Fin r) R) (z : ℂ) : Mat r := fun i j => eval (V.lift (A i j)) z

omit [IsScalarTower ℂ R L] in
theorem hol_rep (A : Matrix (Fin r) (Fin r) R) : RepMat V.field (A.map (algebraMap R L)) (V.hol A) := by
  intro i j
  rw [Matrix.map_apply,V.regular]
  exact Rep.regular _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem hol_origin (A : Matrix (Fin r) (Fin r) R) : V.hol A 0 = A.map V.residue :=
  Matrix.ext (fun _ _ => eval_origin _)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem continuous (A : Matrix (Fin r) (Fin r) R) : ContinuousAt (V.hol A) 0 :=
  continuousAt_pi.mpr (fun _ => continuousAt_pi.mpr (fun _ => (eval_analytic _).continuousAt))

variable {P : Submodule R (Row L r)} {B : Matrix (Fin r) (Fin r) L} (H : T.Frame B P)
  {D : ℂ → Mat r}

/-- The monodromy is unchanged, including the basis of solutions
and the direction of the deck transformation. -/
theorem gauge {c : ℝ} (F : Disc.LogSolution D c) (hd : RepMat V.field B D) :
    ∃ c' ≤ c, ∃ G : Disc.LogSolution (V.hol H.A) c', G.M = F.M := by
  let U := liftMat V.field H.F
  let E (z : ℂ) : Mat r := fun i j => deriv (fun t => U t i j) z
  have hU : RepMat V.field H.F U := lift_rep _ _
  have hE : RepMat V.field (H.F.map T.diff.op) (fun z => z • E z) := fun i j => V.logarithmic (hU i j)
  have he : H.F.map T.diff.op + H.F * B = H.A.map (algebraMap R L) * H.F := Matrix.ext H.equation
  have hz := (hE.add (hU.mul hd)).observe ((V.hol_rep H.A).mul hU) he
  obtain ⟨a,ha,hu,hv,hw⟩ :=
    ((eventually_le_atBot c).and ((small (hU.unit H.unit)).and ((small hU.analytic).and (small hz)))).exists
  let G := (F.restrict ha).gauge U E hu (fun z hn ht i j => (hv z hn ht i j).differentiableAt.hasDerivAt) hw
  exact ⟨a,ha,G,rfl⟩

end Expansion

end SharpPeriods.CurveTest
