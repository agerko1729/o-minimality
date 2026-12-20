module

public import PeriodPureDouble.Smooth

@[expose] public section

/-! # Two reciprocal coordinates on a quadratic cover -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open PureCurve
open PureDouble LaurentPolynomial

/-- The branch polynomial reads the same in both coordinates. -/
structure Data (g : ℕ) where
  f : P
  branch : Branch f affine
  reciprocal : T (-((g:ℤ)+1)) * T (-((g:ℤ)+1)) * incl f = reverse f

theorem chainL (z) : dt (incl z) = incl (PureCurve.dx z) := by rw [chain,incl_X,dt_T,one_mul]
theorem chainR (z) : dt (reverse z) = -T (-2) * reverse (PureCurve.dx z) := by rw [chain,reverse_X,dt_inv]
theorem combine (g : ℕ) : (T ((g:ℤ)-1) : L) * T (-((g:ℤ)+1)) = T (-2) := by
  rw [←T_add];congr 1;omega

namespace Data
variable {g : ℕ} (H : Data g)

abbrev R := Double H.f
abbrev A := Double (incl H.f)

def middle : Branch (incl H.f) torus where
  half := incl H.branch.half
  a := incl H.branch.a
  b := incl H.branch.b
  deriv := by rw [←map_add,H.branch.deriv];exact (chainL H.f).symm
  bezout := by rw [←map_mul,←map_mul,←map_add,H.branch.bezout,map_one]

abbrev B := H.branch.gen
abbrev C := H.middle.gen
abbrev u : H.R →ₐ[ℂ] H.A := PureDouble.map _ _ incl 1 (by rw [one_mul,one_mul])
abbrev v : H.R →ₐ[ℂ] H.A := PureDouble.map _ _ reverse (T (-((g:ℤ)+1))) H.reciprocal

theorem u_eq (t) : H.u t = ⟨incl t.re,incl t.im⟩ := by rw [u,map_eq,one_mul]
theorem v_eq (t) : H.v t = ⟨reverse t.re,T (-((g:ℤ)+1))*reverse t.im⟩ := map_eq ..

theorem u_inj : Injective H.u := by
  intro t z e
  rw [u_eq,u_eq] at e
  exact QuadraticAlgebra.ext (incl_injective (congrArg QuadraticAlgebra.re e))
    (incl_injective (congrArg QuadraticAlgebra.im e))

theorem u_form (z) : H.C.coeff (DeRham.pull H.u 1 z) = H.u (H.B.coeff z) := by
  have t := H.branch.transition H.middle incl 1 (by rw [one_mul,one_mul]) isUnit_one 1
    (fun x => by rw [one_mul,one_mul];exact chainL x) z
  rw [map_one] at t
  exact t.trans (one_mul _)

theorem v_form (z) : H.C.coeff (DeRham.pull H.v 1 z) =
    c (incl H.f) (-T ((g:ℤ)-1)) * H.v (H.B.coeff z) :=
  H.branch.transition H.middle reverse _ H.reciprocal (isUnit_T _) _ (fun x => by
    rw [neg_mul,combine];exact chainR x) z

theorem curve (n : ℕ) (h : 1<n) : Subsingleton (DeRham.Omega ℂ H.R n) ∧ Subsingleton (DeRham.Omega ℂ H.A n) :=
  ⟨H.B.vanishes h,H.C.vanishes h⟩

instance smooth : Algebra.Smooth ℂ H.R := by
  have : Algebra.Smooth ℂ P := ⟨inferInstance,inferInstance⟩
  exact H.branch.smooth

end Data
end SharpPeriods.PureHyperelliptic
