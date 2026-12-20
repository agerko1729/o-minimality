module

public import PeriodSpecializationLaurent.Derivation

@[expose] public section

/-!
# Exact differential coordinates translated by the graph equation
-/

namespace SharpPeriods.SpecializationLaurent

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode AlgebraicBundleForms AlgebraicBundleRelative

set_option autoImplicit false

noncomputable section

open LaurentPolynomial
open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))

variable (g : R)
def vars : Fin (n+1) → L R := Fin.cons (T 1 + C g) (C ∘ D.x)
def fields : Cartan.Frame (Fin (n+1)) (L R) :=
  Fin.cons (direction 0 1) (fun i => direction (D.component i) (-(D.component i) g))

theorem kill (i : Fin (n+1)) (c : ℂ) : (fields D g i).op (algebraMap ℂ (L R) c) = 0 :=
  Fin.cases (base 0 1 c) (fun j => base (D.component j) _ c) i

theorem dual (i j : Fin (n+1)) : (fields D g i).op (vars D g j) = @ite _ (i=j) (Classical.propDecidable _) 1 0 := by
  refine Fin.cases ?_ (fun t => ?_) i <;> refine Fin.cases ?_ (fun u => ?_) j
  · simp [fields,vars,variable',constant]
  · simp [fields,vars,constant,(Fin.succ_ne_zero u).symm]
  · simp [fields,vars,variable',constant]
  have hh : D.component t (D.x u) = @ite _ (t=u) (Classical.propDecidable _) 1 0 := D.dual t u
  rw [fields,vars,Fin.cons_succ,Fin.cons_succ,comp_apply,constant,hh]
  by_cases he : t=u <;> simp [he]

theorem kills {S : Type} [CommRing S] {f : L R →+* S} (U : Spread.Cross f)
    (hb : ∀ a,U.op (algebraMap ℂ (L R) a)=0) (hd : ∀ i,U.op (vars D g i)=0) (v : L R) : U.op v=0 := by
  let H : Spread.Cross (f.comp C) :=
    ⟨U.op.comp C.toAddMonoidHom,fun a b => by
      change U.op (C (a*b)) = _
      rw [map_mul,U.product]; rfl⟩
  have hh (a : R) : U.op (C a) = 0 := by
    change H.op a = 0
    rw [D.chain H (fun c => hb c)]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hd i.succ) _
  have ht : U.op (T 1) = 0 := by simpa [vars,hh] using hd 0
  have step (k : ℤ) : U.op (T (k+1)) = U.op (T k) * f (T 1) := by
    rw [T_add,U.product,ht,mul_zero,add_zero]
  have hT (k : ℤ) : U.op (T k)=0 := by
    induction k using Int.induction_on with
    | zero => simpa only [T_zero,map_one] using hh 1
    | succ k ih => rw [step,ih,zero_mul]
    | pred k ih =>
      apply ((isUnit_T 1).map f).mul_right_cancel
      rw [← step,sub_add_cancel,ih,zero_mul]
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add _ _ h h' => rw [map_add,h,h',add_zero]
  | single j a => rw [single_eq_C_mul_T,U.product,hh,hT,zero_mul,mul_zero,add_zero]

def frame : Coframe.Coordinates ℂ (L R) (Fin (n+1)) :=
  AlgebraicBundleResidue.Coordinates.construct (fields D g) (vars D g) (kill D g) (dual D g) (kills D g)

theorem punctured [Algebra.Smooth ℂ R] : Regular (ordinary (frame D g)) := by
  have := smooth (R := R)
  exact regular _

end
end SharpPeriods.SpecializationLaurent
