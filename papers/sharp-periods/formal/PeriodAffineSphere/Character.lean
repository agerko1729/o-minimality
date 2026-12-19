module

public import PeriodAffineSphere.Frame
public import PeriodSphere.Points
public import PeriodSchemes.Ground

@[expose] public section

/-!
# The coordinate character of a point on the simultaneous cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere SharpLN.LN MvPolynomial
open scoped AffineRings
variable {a n q : ℕ} (P : System a n q)

def character (s : CSpace a) (x : Point n q) (hx : P.system s x = 1) : Schemes.Character P.CoverRing :=
  { toRingHom := (P.exists_point hx).choose
    commutes' c := DFunLike.congr_fun (P.exists_point hx).choose_spec.1.coefficient c }

variable {s : CSpace a} {x : Point n q} (hx : P.system s x = 1)

theorem above : Over s (character P s x hx).toRingHom := (P.exists_point hx).choose_spec.1

theorem values : P.values (character P s x hx).toRingHom = x := (P.exists_point hx).choose_spec.2

theorem apply_poly (p : MvPolynomial (Variable a n q) ℂ) :
    character P s x hx (aeval (coordinates P) p) = eval (assign s x) p := by
  rw [agrees]
  exact (P.eval_asElement (above P hx) p).trans (by rw [values])

theorem apply_coord (i) : character P s x hx (coordinates P i) = assign s x i := by
  simpa only [aeval_X,eval_X] using apply_poly P hx (X i)

theorem apply_y (i) : character P s x hx (y P i) = Y x i := apply_coord P hx (.inl (.inr i))

theorem apply_weight : character P s x hx (weight P) = P.weight s x := apply_poly P hx _

theorem apply_base : (character P s x hx).comp (IsScalarTower.toAlgHom ℂ (K a) P.CoverRing) = aeval s := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X]
  exact apply_coord P hx (.inl (.inl i))

theorem display : (frame P).store (character P s x hx) = AffineRings.encode (Fin.append s x) := by
  unfold AffineRings.Affine.store
  refine congrArg AffineRings.encode (funext fun i => ?_)
  rw [Function.comp_apply,gen]
  change Fin (a+(n+1+q)) at i
  induction i using Fin.addCases with
  | left i => rw [list,Fin.append_left,Fin.append_left]; exact apply_coord P hx (.inl (.inl i))
  | right i =>
    rw [list,Fin.append_right,Fin.append_right]
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact apply_y P hx i
    | right i => rw [Fin.append_right]; exact apply_coord P hx (.inr i)
end SharpPeriods.AlgSphere
