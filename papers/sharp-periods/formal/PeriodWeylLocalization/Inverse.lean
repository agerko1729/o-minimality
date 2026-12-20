module

public import PeriodWeylLocalization.Graph

@[expose] public section

/-!
# The relation yf = 1 inside a graph module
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

def invert : Poly K (n+1) := X 0 * rename Fin.succ f - 1

theorem zero_deriv : pderiv 0 (invert f) = rename Fin.succ f := by
  have hz : (0 : Fin (n+1)) ∉ range Fin.succ := by rintro ⟨i,hi⟩; exact Fin.succ_ne_zero _ hi
  simp [invert,outside _ _ hz]

theorem succ_deriv (i : Fin n) :
    pderiv i.succ (invert f) = X 0 * rename Fin.succ (pderiv i f) := by
  simp [invert,pderiv_rename (Fin.succ_injective n), Fin.succ_ne_zero,eq_comm]

abbrev Two (M : Type) [Zero M] := Coeff (Coeff M)
def source : Weyl K (n+2) (Two M) := sheared (extend P false) (invert f)

theorem source_criterion (h : Criterion P) : Criterion (source P f) :=
  sheared_criterion _ _ (WeylExtension.criterion P false h)

variable (K) in
def mon (j k : ℕ) : M →ₗ[K] Two M := (Finsupp.lsingle k).comp (Finsupp.lsingle j)

theorem ext_two {N : Type} [AddCommGroup N] [Module K N] {s t : Two M →ₗ[K] N}
    (h : ∀ j k v, s (mon K j k v) = t (mon K j k v)) : s = t := by
  refine Finsupp.lhom_ext fun k w => ?_
  have e : s.comp (Finsupp.lsingle k) = t.comp (Finsupp.lsingle k) :=
    Finsupp.lhom_ext fun j v => h j k v
  exact DFunLike.congr_fun e w

variable (j k : ℕ) (v : M)

theorem z : (source P f).x 0 (mon K j k v) =
    -(k : K) • mon K j (k-1) v + (mon K (j+1) k (pos P f v) - mon K j k v) := by
  rw [source,normal_x,invert,map_sub,map_mul,pos_X,pos_lift,map_one]
  change (-down K (Coeff M) + lift (up K M * lift (pos P f) - 1) : Module.End K (Two M)) (single k (single j v)) = _
  simp [mon,Module.End.mul_apply,neg_smul]

theorem dy : (source P f).tail.d 0 (mon K j k v) =
    (j : K) • mon K (j-1) k v - mon K j (k+1) (pos P f v) := by
  change (sheared (extend P false) (invert f)).d (Fin.succ 0) (single k (single j v)) = _
  rw [tangent_d,zero_deriv,pos_lift]
  change (lift (down K M) - up K (Coeff M) * lift (lift (pos P f)) : Module.End K (Two M)) (single k (single j v)) = _
  simp [mon,Module.End.mul_apply]

theorem position (i : Fin n) :
    (source P f).tail.tail.x i (mon K j k v) = mon K j k (P.x i v) := by
  change (sheared (extend P false) (invert f)).x i.succ.succ (single k (single j v)) = _
  rw [tangent_x]
  change lift (lift (P.x i)) (single k (single j v)) = _
  rw [lift_single,lift_single]
  rfl

theorem dx (i : Fin n) : (source P f).tail.tail.d i (mon K j k v) =
    mon K j k (P.d i v) - mon K (j+1) (k+1) (pos P (pderiv i f) v) := by
  change (sheared (extend P false) (invert f)).d i.succ.succ (single k (single j v)) = _
  rw [tangent_d,succ_deriv,map_mul,pos_X,pos_lift]
  change (lift (lift (P.d i)) - up K (Coeff M) * lift (up K M * lift (pos P (pderiv i f))) : Module.End K (Two M)) (single k (single j v)) = _
  simp [mon,Module.End.mul_apply]

end SharpPeriods.WeylLocalization
