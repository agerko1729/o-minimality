module

public import PeriodWeylLocalization.Colimit

@[expose] public section

/-!
# The quotient rule and the canonical differential map to the localization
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
variable (f : Poly K n)

theorem stage_x (j : ℕ) (i : Fin n) (v : M) :
    (localized P f).x i (stage P f j v) = stage P f j (P.x i v) := by
  change (Quotient.output (source P f)).action (.inl i) (Quotient.π (source P f) (mon K j 0 v)) = _
  rw [Quotient.horizontal (source P f) (.inl i),Weyl.action,Sum.elim_inl,position]
  rfl

theorem stage_pos (j : ℕ) (g : Poly K n) (v : M) :
    pos (localized P f) g (stage P f j v) = stage P f j (pos P g v) :=
  (intertwines (u := stage P f j) (fun i x => (stage_x P f j i x).symm) g v).symm

theorem stage_d (j : ℕ) (i : Fin n) (v : M) :
    (localized P f).d i (stage P f j v) = stage P f j (P.d i v) -
      (j+1 : K) • stage P f (j+1) (pos P (pderiv i f) v) := by
  change (Quotient.output (source P f)).action (.inr i) (Quotient.π (source P f) (mon K j 0 v)) = _
  rw [Quotient.horizontal (source P f) (.inr i),Weyl.action,Sum.elim_inr,dx,map_sub]
  change stage P f j (P.d i v) - term P f (j+1) 1 (pos P (pderiv i f) v) = _
  rw [reduction,raising,falling,mul_one]

def canonical : M →ₗ[K] Space P f := (stage P f 0).comp (pos P f)

theorem comm (g : Poly K n) (v : M) : pos P g (pos P f v) = pos P f (pos P g v) :=
  DFunLike.congr_fun (pos_comm P g f).eq v

theorem equivariant : AlgebraicBundlePush.Linear P (localized P f) (canonical P f) := by
  rintro (i | i) v
  · change (localized P f).x i (stage P f 0 (pos P f v)) = stage P f 0 (pos P f (P.x i v))
    rw [stage_x,← pos_X P i,comm]
  · change (localized P f).d i (stage P f 0 (pos P f v)) = stage P f 0 (pos P f (P.d i v))
    rw [stage_d,product,map_add,comm P f (pderiv i f),transition,Nat.cast_zero,zero_add,
      one_smul,add_sub_cancel_left]

theorem lowers (j : ℕ) (v : M) : pos (localized P f) f (stage P f (j+1) v) = stage P f j v := by
  rw [stage_pos,transition]

theorem denominator (j : ℕ) (v : M) :
    (pos (localized P f) f ^ (j+1)) (stage P f j v) = canonical P f v := by
  induction j with
  | zero => rw [zero_add,pow_one,stage_pos]; rfl
  | succ j ih => rw [pow_succ,Module.End.mul_apply,lowers,ih]

end SharpPeriods.WeylLocalization
