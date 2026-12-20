module

public import PeriodGeometry.Frame
public import PeriodAlgebraicBundleLine.Rays

@[expose] public section

/-!
# Algebraic and analytic sections on a punctured affine line
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

abbrev Vector (r : ℕ) := Fin r → ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev line (s : Finset ℂ) : Set ℂ := (s : Set ℂ)ᶜ

/-- Poles are allowed only at s and at infinity. -/
def Regular (s : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, ∀ z ∉ s, q.eval z ≠ 0 ∧ f z = p.eval z / q.eval z

variable {r : ℕ}

def Rational (s : Finset ℂ) (u : ℂ → Vector r) : Prop :=
  ∀ i, Regular s (fun z => u z i)

/-- The matrix acts on a row of coefficients, with the same sign
as the connection on algebraic sections. -/
def Solves (A : ℂ → Mat r) (U : Set ℂ) (b y : ℂ → Vector r) : Prop :=
  ∀ z ∈ U, HasDerivAt y (b z - (y z ᵥ* A z)) z

variable {s : Finset ℂ} {f g : ℂ → ℂ}

theorem open_line (s : Finset ℂ) : IsOpen (line s) := s.isClosed.isOpen_compl

theorem Regular.congr (h : Regular s f) (e : EqOn f g (line s)) : Regular s g := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨p,q,fun z hz => ⟨(h z hz).1, (e hz).symm.trans (h z hz).2⟩⟩

theorem Regular.poly (s : Finset ℂ) (p : Polynomial ℂ) : Regular s p.eval :=
  ⟨p,1,fun _ _ => by simp⟩

theorem Regular.const (s : Finset ℂ) (a : ℂ) : Regular s (fun _ => a) :=
  ⟨.C a,1,fun _ _ => by simp⟩

theorem Regular.id (s : Finset ℂ) : Regular s id :=
  ⟨.X,1,fun _ _ => by simp⟩

theorem Regular.neg (h : Regular s f) : Regular s (-f) := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨-p,q,fun z hz => ⟨(h z hz).1,by simp [(h z hz).2,neg_div]⟩⟩

theorem Regular.add (h : Regular s f) (k : Regular s g) : Regular s (f+g) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨a,b,k⟩ := k
  refine ⟨p*b+q*a,q*b,fun z hz => ?_⟩
  obtain ⟨hq,he⟩ := h z hz
  obtain ⟨hb,hg⟩ := k z hz
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Pi.add_apply,he,hg]
  exact ⟨mul_ne_zero hq hb,by field_simp⟩

theorem Regular.mul (h : Regular s f) (k : Regular s g) : Regular s (f*g) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨a,b,k⟩ := k
  refine ⟨p*a,q*b,fun z hz => ?_⟩
  simp only [Polynomial.eval_mul,Pi.mul_apply,(h z hz).2,(k z hz).2]
  exact ⟨mul_ne_zero (h z hz).1 (k z hz).1,div_mul_div_comm ..⟩

theorem Regular.inv (h : Regular s f) (he : ∀ z ∉ s, f z ≠ 0) : Regular s f⁻¹ := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨q,p,fun z hz => ⟨fun hx => he z hz (by rw [(h z hz).2,hx,zero_div]),?_⟩⟩
  rw [Pi.inv_apply,(h z hz).2,inv_div]

theorem Regular.diff (h : Regular s f) {z : ℂ} (hz : z ∈ line s) : DifferentiableAt ℂ f z := by
  obtain ⟨p,q,h⟩ := h
  have e : f =ᶠ[𝓝 z] fun x => p.eval x / q.eval x :=
    Filter.mem_of_superset ((open_line s).mem_nhds hz) (fun x hx => (h x hx).2)
  exact ((p.differentiableAt.div q.differentiableAt (h z hz).1)).congr_of_eventuallyEq e

theorem Rational.diff {u : ℂ → Vector r} (h : Rational s u) {z : ℂ} (hz : z ∈ line s) :
    DifferentiableAt ℂ u z := differentiableAt_pi.mpr fun i => (h i).diff hz

end SharpPeriods.CurveComparison
