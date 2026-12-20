module

public import PeriodPureHyperelliptic
public import PeriodPureCone

@[expose] public section

/-! # Standard projective coordinates of a reciprocal quadratic cover -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperScheme
open Koszul Schemes PureCurve PureDouble PureHyperelliptic LaurentPolynomial

abbrev Index (g : ℕ) := Fin (g+3)
def i (g n : ℕ) (h : n ≤ g+1) : Index g := ⟨n,by omega⟩
abbrev W (g : ℕ) := i g 0 (by omega)
abbrev E (g : ℕ) := i g (g+1) le_rfl
def M (g : ℕ) : Index g := ⟨g+2,by omega⟩

theorem distinct (g : ℕ) : W g ≠ E g := by
  intro h;have e := congrArg Fin.val h;change 0=g+1 at e;omega

theorem cases {g} (j : Index g) : (∃ n h,j = i g n h) ∨ j = M g := by
  by_cases h : j.val ≤ g+1
  · exact Or.inl ⟨j.val,h,rfl⟩
  right;apply Fin.ext;change j.val=g+2;have := j.isLt;omega

variable {g} (H : Data g)

abbrev X := c H.f Polynomial.X
abbrev Y := y H.f
abbrev τ (n : ℤ) := c (incl H.f) (T n)
abbrev ψ := y (incl H.f)

theorem τ_add (n m) : τ H (n+m) = τ H n * τ H m := by unfold τ;rw [T_add,map_mul]
theorem τ_pow (n : ℤ) (m : ℕ) : τ H n ^ m = τ H (m*n) := by unfold τ;rw [←map_pow,T_pow]
theorem τ_zero : τ H 0 = 1 := by unfold τ;rw [T_zero,map_one]
theorem τ_unit (n) : IsUnit (τ H n) := (isUnit_T n).map (c (incl H.f))

theorem u_x : H.u (X H) = τ H 1 := by rw [Data.u,X,map_c,incl_X]
theorem v_x : H.v (X H) = τ H (-1) := by rw [Data.v,X,map_c,reverse_X]
theorem u_y : H.u (Y H) = ψ H := by rw [Data.u,Y,map_y,map_one,one_mul]
theorem v_y : H.v (Y H) = τ H (-((g:ℤ)+1)) * ψ H := by rw [Data.v,Y,map_y]

theorem v_inj : Injective H.v := by
  intro x y e
  rw [H.v_eq,H.v_eq] at e
  have r : reverse x.re = reverse y.re := congrArg QuadraticAlgebra.re e
  exact QuadraticAlgebra.ext (twist_injective 0 (congrArg (fun t => T 0 * t) r))
    (twist_injective _ (congrArg QuadraticAlgebra.im e))

def q (j : Index g) : H.A := if j=M g then ψ H else τ H (j.val:ℤ)

@[simp] theorem qi (n h) : q H (i g n h) = τ H n := by
  unfold q;rw [ite_eq_right];rfl
  intro e;have := congrArg Fin.val e;change n=g+2 at this;omega

@[simp] theorem qm : q H (M g) = ψ H := by unfold q;rw [ite_eq_left rfl]

theorem qw : q H (W g) = 1 := (qi H 0 _).trans (τ_zero H)
theorem qe : q H (E g) = τ H ((g:ℤ)+1) := by rw [E,qi,Nat.cast_add,Nat.cast_one]

abbrev p := PureCone.point (q H)
abbrev grading := PureCone.grading (q H)
abbrev standard : Proj.Standard ℂ (p H) (grading H) := PureCone.standard (q H)
abbrev scheme := PureProj.space (grading H)
abbrev morphism := PureAtlas.structureMap (scheme H)

instance proper : IsProper (morphism H).left := PureCone.verified.proper (q H)
instance compact : CompactSpace (scheme H).left := PureProj.compact _ _ (standard H)

end SharpPeriods.PureHyperScheme
