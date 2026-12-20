module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PeriodAlgebraicBundleGrowth.Weyl
public import PeriodGeometry.AlgebraicDerivative

@[expose] public section

/-!
# Integral models, relations in the p-center and conic dependence
-/

namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth Function

set_option autoImplicit false

noncomputable section

/-!
## Evaluating a polynomial at Frobenius powers of Weyl coordinates
-/

section cSyntax

variable (K ι : Type)

/-- Polynomial expressions keep track of the order of composition before reduction. -/
inductive Expr
  | C (a : K)
  | X (i : ι)
  | add (s t : Expr)
  | mul (s t : Expr)

namespace Expr
variable {K ι} {τ : Type}

def subst (s : Expr K ι) (f : ι → Expr K τ) : Expr K τ :=
  match s with
  | C a => C a
  | X i => f i
  | add a b => add (a.subst f) (b.subst f)
  | mul a b => mul (a.subst f) (b.subst f)

def rename (s : Expr K ι) (e : ι → τ) : Expr K τ := s.subst (X ∘ e)

variable [Field K]

def poly : Expr K ι → MvPolynomial ι K
  | C a => MvPolynomial.C a
  | X i => MvPolynomial.X i
  | add a b => a.poly + b.poly
  | mul a b => a.poly * b.poly

theorem surjective : Surjective (poly : Expr K ι → MvPolynomial ι K) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a,rfl⟩
  | add x y hx hy => obtain ⟨s,rfl⟩ := hx; obtain ⟨t,rfl⟩ := hy; exact ⟨add s t,rfl⟩
  | mul_X x i hx => obtain ⟨s,rfl⟩ := hx; exact ⟨mul s (X i),rfl⟩

theorem poly_subst (s : Expr K ι) (f : ι → Expr K τ) :
    (s.subst f).poly = MvPolynomial.aeval (fun i => (f i).poly) s.poly := by
  induction s <;> simp [subst,poly, *]

theorem poly_rename (s : Expr K ι) (e : ι → τ) :
    (s.rename e).poly = MvPolynomial.rename e s.poly := by
  induction s <;> simp [rename,subst,poly, *] at *

variable {M : Type} [AddCommGroup M] [Module K M]

def op (s : Expr K ι) (d : ι → Module.End K M) (p : ℕ) : Module.End K M :=
  match s with
  | C a => a^p • 1
  | X i => d i ^ p
  | add a b => a.op d p + b.op d p
  | mul a b => a.op d p * b.op d p

theorem op_rename (s : Expr K ι) (e : ι → τ) (d : τ → Module.End K M) (p : ℕ) :
    (s.rename e).op d p = s.op (d ∘ e) p := by
  induction s <;> simp [rename,subst,op, *] at *

end Expr

end cSyntax

/-!
## Integral models, relations in the p-center and conic dependence
-/

section cInput

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)

def Stable (R : Subring K) (S : Submodule R M) : Prop := ∀ i v, v ∈ S → P.action i v ∈ S

/-- A differential module of finite type over a finitely generated arithmetic ring,
contained in the characteristic-zero module. -/
structure Model where
  R : Subring K
  generated : Arithmetic.Generated R
  L : Submodule R M
  stable : Stable P R L
  finite : ∃ t : Finset M, (∀ v ∈ t, v ∈ L) ∧
    ∀ S : Submodule R M, Stable P R S → (∀ v ∈ t, v ∈ S) → L ≤ S

/-- Divisibility for each fixed vector inside one fixed integral differential model. -/
def Vanishes (s : Expr K (Symbol n)) : Prop :=
  ∀ v : M, ∃ J : Model P, ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∃ w ∈ J.L, s.op P.action p v = p • w

def weight : Symbol n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- A homogeneous dependence among any n+1 phase coordinates,
valid after Frobenius substitution for almost every prime. -/
def Criterion : Prop :=
  ∀ e : Fin (n+1) → Symbol n, ∃ (s : Expr K (Fin (n+1))) (k : ℕ),
    s.poly ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous (weight ∘ e) s.poly k ∧ Vanishes P (s.rename e)

end cInput

end
end SharpPeriods.SpecializationCenter
