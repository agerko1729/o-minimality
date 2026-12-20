module

public import PeriodWeylExtension
public import PeriodAlgebraicBundleShear.Graph
public import PeriodSpecializationPush.Cokernel

@[expose] public section

/-!
# Multiplication by a polynomial on a Weyl module
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial

def pos : Poly K n →ₐ[K] Module.End K M :=
  evaluate (Pattern.comm P (fun _ => false))

@[simp] theorem pos_X (i : Fin n) : pos P (X i) = P.x i := evaluate_X ..

theorem pos_comm (g f : Poly K n) : Commute (pos P g) (pos P f) := evaluate_commute ..

theorem deriv (i : Fin n) (f : Poly K n) :
    bracket (P.d i) (pos P f) = pos P (pderiv i f) :=
  Pattern.dual_rule P (fun _ => false) i f

theorem product (i : Fin n) (f : Poly K n) (v : M) :
    P.d i (pos P f v) = pos P (pderiv i f) v + pos P f (P.d i v) :=
  sub_eq_iff_eq_add.mp (DFunLike.congr_fun (deriv P i f) v)

theorem unique {ι A : Type} [Ring A] [Algebra K A]
    {f g : MvPolynomial ι K →ₐ[K] A} (h : ∀ i, f (X i) = g (X i)) : f = g := by
  apply AlgHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact (f.commutes a).trans (g.commutes a).symm
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,h]

theorem pos_lift (b : Bool) (f : Poly K n) :
    pos (extend P b) (rename Fin.succ f) = lift (pos P f) := by
  have he : (pos (extend P b)).comp (rename Fin.succ) = lift.comp (pos P) := by
    apply unique
    intro i
    simp only [AlgHom.comp_apply,rename_X,pos_X]
    rfl
  exact DFunLike.congr_fun he f

variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K n N} {P}

theorem intertwines {u : M →ₗ[K] N} (h : ∀ i v, u (P.x i v) = Q.x i (u v)) (g : Poly K n) (v : M) :
    u (pos P g v) = pos Q g (u v) := by
  induction g using MvPolynomial.induction_on generalizing v with
  | C a =>
    change u (pos P (algebraMap K _ a) v) = pos Q (algebraMap K _ a) (u v)
    simp [Algebra.algebraMap_eq_smul_one]
  | add f g hf hg =>
    simp only [map_add,LinearMap.add_apply,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,pos_X,pos_X,Module.End.mul_apply,Module.End.mul_apply,hf,h]

end SharpPeriods.WeylLocalization
