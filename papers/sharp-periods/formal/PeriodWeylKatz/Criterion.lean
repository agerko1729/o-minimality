module

public import PeriodWeylKatz.Transfer
public import PeriodMixed.Origin
public import PeriodSpecializationCenter

@[expose] public section

/-!
# Global nilpotence from the integral Weyl criterion
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {n r : ℕ}
  {D : Calculus L (Fin n)} (B : Connection D M) (E : Descent.Basis L M r)
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (P : Weyl K n V)
  (ρ : K →+* L) (u : Fin n → L)

namespace Map

variable {B P ρ u} (f : Map B P ρ u)

def Generates : Prop := Submodule.span L (range f.hom) = ⊤

theorem central (h : Criterion P) (hu : Injective (MvPolynomial.eval₂Hom ρ u)) (i : Fin n) :
    ∃ k : ℕ, ∀ v, Kills B E i (fun _ => k) (f.hom v) := by
  obtain ⟨s,k,hs,he⟩ := h.single i
  have hz : MvPolynomial.eval₂Hom ρ u s.poly ≠ 0 := fun h' => hs (hu (h'.trans (map_zero _).symm))
  refine ⟨k, fun v => f.kills E s _ i (fun _ => k) hz ?_ he v⟩
  intro p _
  rw [Expr.op,Expr.op_rename,Expr.op_pow,Expr.op,pow_mul]
  rfl

variable {d : ℕ} [Algebra (FunctionField n) L]
  (F : Descent.Basis (FunctionField n) L d) (hD : Extends D ordinary)

include F hD in
theorem uniform (h : Criterion P) (hu : Injective (MvPolynomial.eval₂Hom ρ u)) (hf : f.Generates)
    (i : Fin n) : ∃ k : ℕ, ∀ v, Kills B E i (fun _ => k) v := by
  obtain ⟨k,hk⟩ := f.central E h hu i
  exact ⟨k,fun v => span F hD (U := range f.hom) (by rintro _ ⟨w,rfl⟩; exact hk w)
    (by rw [show Submodule.span L _ = ⊤ from hf]; exact Submodule.mem_top)⟩

include F hD in
theorem arithmetic (h : Criterion P) (hu : Injective (MvPolynomial.eval₂Hom ρ u))
    (hf : f.Generates) : B.Arithmetic E :=
  WeylKatz.arithmetic F hD fun i => let ⟨k,hk⟩ := f.uniform E F hD h hu hf i; ⟨fun _ => k,hk⟩

end Map

variable [Algebra (FunctionField n) L]

abbrev scalar : ℂ →+* L := (algebraMap (FunctionField n) L).comp coefficients

def position (i : Fin n) : L := algebraMap (FunctionField n) L (Nil.pos i)

/-- The differential module is a subquotient of the generic
span of the image of a Weyl module. -/
def Origin : Prop :=
  ∃ (N U : Type) (_ : AddCommGroup N) (_ : Module L N) (_ : AddCommGroup U) (_ : Module ℂ U)
    (A : Connection D N) (d : ℕ) (_ : Descent.Basis L N d) (W : Weyl ℂ n U)
    (f : Map A W (scalar (n := n)) position), Criterion W ∧ f.Generates ∧ Nonempty (Gauss.Subquotient A B)

variable {B} {d : ℕ} (F : Descent.Basis (FunctionField n) L d) (hD : Extends D ordinary)

include F hD in
theorem Origin.arithmetic (h : Origin B) : B.Arithmetic E := by
  obtain ⟨_,_,_,_,_,_,_,_,G,_,f,h,hf,⟨S⟩⟩ := h
  exact S.arithmetic G E F hD (f.arithmetic G F hD h eval_injective hf)

end SharpPeriods.WeylKatz
