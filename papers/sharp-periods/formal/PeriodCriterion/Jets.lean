module

public import PeriodCriterion.Trace

@[expose] public section

/-!
# Regular levels of the gradient give regular polynomial zeros
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Set Filter

open scoped Topology ContDiff
variable {n m b d F e : ℕ} {P : Param n m}

def SquareBound (P : Param n m) (e : ℕ) : Prop :=
  ∀ d (p : Fin n → MvPolynomial (Fin m) ℝ), (∀ i, (p i).totalDegree ≤ d) →
    (Morse.regular P.box (fun x i => MvPolynomial.eval (P.map x) (p i)) 0).encard ≤
      (↑((d+2)^e) : ℕ∞)

/-- At a zero, multiplication by a nonzero scalar function preserves regularity. -/
theorem scale_regular {U : Set (RealSpace n)} {a : RealSpace n}
    {g h : RealSpace n → RealSpace n} {u : RealSpace n → ℝ}
    (ho : IsOpen U) (hg : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hu : ∀ x ∈ U, DifferentiableAt ℝ u x) (hn : ∀ x ∈ U, u x ≠ 0)
    (he : ∀ x ∈ U, h x = u x • (g x - a)) :
    Morse.regular U g a ⊆ Morse.regular U h 0 := by
  rintro x ⟨hx,ha,hi⟩
  have ht : h =ᶠ[𝓝 x] fun z => u z • (g z - a) :=
    (ho.eventually_mem hx).mono he
  have hd := (hu x hx).hasFDerivAt.smul ((hg x hx).hasFDerivAt.sub (hasFDerivAt_const a x))
  have hh (v : RealSpace n) : fderiv ℝ h x v = u x • fderiv ℝ g x v := by
    change HasFDerivAt (fun z => u z • (g z - a)) _ x at hd
    rw [ht.fderiv_eq,hd.fderiv]
    simp [ha]
  refine ⟨hx,by rw [he x hx,ha,sub_self,smul_zero],?_⟩
  intro w v hw
  apply hi
  rw [hh,hh] at hw
  exact smul_right_injective _ (hn x hx) hw

theorem Trace.jet_bound {f : RealSpace n → ℝ} (hf : Trace P d f) (A : Dynamics P b)
    (h : SquareBound P e) (a : RealSpace n) :
    (Morse.regular P.box (Morse.jet f) a).encard ≤ (↑((d+b+2)^e) : ℕ∞) := by
  classical
  choose q hq he using fun i : Fin n => hf.cleared A (Pi.single i 1)
  have hq' (i : Fin n) : BExpr (d+b) (fun z => q i z - a i * A.den z) :=
    (hq i).sub ((BExpr.scale (a i) A.cost).mono (by omega))
  choose p hp he' using hq'
  refine (encard_mono ?_).trans (h _ p hp)
  refine scale_regular (Morse.box_open _ _) (fun _ hx => Morse.jet_diff (hf.smooth A hx))
    (u := A.den ∘ P.map) ?_ A.nonzero ?_
  · intro x hx
    exact ((polynomial_smooth A.cost).differentiable one_ne_zero _).comp x
      ((A.smooth x hx).differentiableAt (by simp))
  · intro x hx
    ext i
    change MvPolynomial.eval (P.map x) (p i) = A.den (P.map x) * (Morse.jet f x i - a i)
    simp only [he' i,← he i x hx,Morse.jet]
    ring

end SharpPeriods.Criterion
