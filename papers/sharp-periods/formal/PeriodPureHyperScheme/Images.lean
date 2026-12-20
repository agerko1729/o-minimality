module

public import PeriodPureHyperScheme.Ratios

@[expose] public section

/-! # Images of the chart and overlap ratio homomorphisms -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperScheme
open SmoothProj Koszul Schemes PureCurve PureDouble PureHyperelliptic LaurentPolynomial
variable {g : ℕ} (H : Data g)

variable {A : Type} [CommRing A] [Algebra ℂ A] (Z : Subalgebra ℂ A)

theorem polynomials (f : P →ₐ[ℂ] A) (h : f Polynomial.X ∈ Z) (z : P) : f z ∈ Z := by
  induction z using Polynomial.induction_on' with
  | add u v a b => rw [map_add];exact Z.add_mem a b
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,←Polynomial.algebraMap_eq,AlgHom.commutes]
    exact Z.mul_mem (Z.algebraMap_mem _) (Z.pow_mem h n)

theorem laurents (f : L →ₐ[ℂ] A) (a : f (T 1) ∈ Z) (b : f (T (-1)) ∈ Z) (z : L) : f z ∈ Z := by
  induction z using LaurentPolynomial.induction_on with
  | h_C c => rw [C_eq_algebraMap,AlgHom.commutes];exact Z.algebraMap_mem _
  | @h_add u v hu hv => rw [map_add];exact Z.add_mem hu hv
  | h_C_mul_T n c h => rw [T_add,←mul_assoc,map_mul];exact Z.mul_mem h a
  | h_C_mul_T_Z n c h => rw [sub_eq_add_neg,T_add,←mul_assoc,map_mul];exact Z.mul_mem h b

theorem contains (f : H.R →ₐ[ℂ] A) (a : f (X H) ∈ Z) (b : f (Y H) ∈ Z) : f.range ≤ Z := by
  rintro _ ⟨z,rfl⟩
  rw [expand _ z,map_add,map_mul]
  have h := polynomials Z (f.comp (c H.f)) a
  exact Z.add_mem (h _) (Z.mul_mem (h _) b)

variable {S : Face (Index g)} (h : UnitFace H S)

theorem includesW (a : W g ∈ S.val) : H.u.range ≤ (test H h).range := by
  refine contains H _ H.u ?_ ⟨_,branchW H h a⟩
  exact ⟨_,(getW H h a 1 (by omega)).trans (congrArg H.u (pow_one _))⟩

theorem includesE (a : E g ∈ S.val) : H.v.range ≤ (test H h).range := by
  refine contains H _ H.v ?_ ⟨_,branchE H h a⟩
  have t : X H ^ (g+1-g) = X H := by rw [show g+1-g=1 by omega,pow_one]
  exact ⟨_,(getE H h a g (by omega)).trans (congrArg H.v t)⟩

theorem imageW : (test H (wunit H)).range = H.u.range := by
  refine le_antisymm (PureCone.le_of_ratios _ _ _ _ ?_) (includesW H _ mW)
  intro j k hk
  have e : k=W g := Finset.mem_singleton.mp hk
  subst k
  rcases cases j with ⟨n,u,rfl⟩ | rfl
  · exact ⟨_,(getW H _ mW n u).symm⟩
  exact ⟨_,(branchW H _ mW).symm⟩

theorem imageE : (test H (eunit H)).range = H.v.range := by
  refine le_antisymm (PureCone.le_of_ratios _ _ _ _ ?_) (includesE H _ mE)
  intro j k hk
  have e : k=E g := Finset.mem_singleton.mp hk
  subst k
  rcases cases j with ⟨n,u,rfl⟩ | rfl
  · exact ⟨_,(getE H _ mE n u).symm⟩
  exact ⟨_,(branchE H _ mE).symm⟩

theorem imageJ : Surjective (test H (units H)) := by
  let B := (test H (units H)).range
  have wt : τ H 1 ∈ B := includesW H _ wJ ⟨_,u_x H⟩
  have et : τ H (-1) ∈ B := includesE H _ eJ ⟨_,v_x H⟩
  have w : ψ H ∈ B := includesW H _ wJ ⟨_,u_y H⟩
  have t := laurents B (c (incl H.f)) wt et
  intro z
  change z ∈ B
  rw [expand _ z]
  exact B.add_mem (t _) (B.mul_mem (t _) w)

end SharpPeriods.PureHyperScheme
