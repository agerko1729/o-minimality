module

public import PeriodPureMonicProj.Ratios

@[expose] public section

/-! # Images of the three affine chart homomorphisms -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)

open SmoothProj

variable {A R:Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    (Z:Subalgebra ℂ A) {n:ℕ} {s:Polynomial R}

theorem generated (D:Degree n s) (f : PureAdjunction.A s →ₐ[ℂ] A)
    (a : ∀r, f (c s r) ∈ Z) (b : f (y s) ∈ Z) : f.range ≤ Z := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,rfl⟩:=D.terms.symm.surjective z
  rw [D.sum,map_sum]
  refine Z.sum_mem fun j _=>?_
  rw [map_mul,map_pow]
  exact Z.mul_mem (a _) (Z.pow_mem b _)

theorem contains {t:Polynomial P} (D:Degree n t) (f : PureAdjunction.A t →ₐ[ℂ] A)
    (a : f (X t) ∈ Z) (b : f (y t) ∈ Z) : f.range ≤ Z :=
  generated Z D f (PureHyperScheme.polynomials Z (f.comp (c t)) a) b

variable {S : Face (Index d)} (h : UnitFace H S)

theorem includesW (a : W d ∈ S.val) : H.u.range ≤ (test H h).range := by
  refine contains _ H.fw H.u ?_ ⟨_,branchW H h a⟩
  exact ⟨_,(getW H h a 1 H.positive).trans (congrArg H.u (pow_one _))⟩

theorem includesE (a : E d ∈ S.val) : H.v.range ≤ (test H h).range := by
  refine contains _ H.eg H.v ?_ ⟨_,branchE H h a⟩
  have t : X H.g ^ (d-(d-1)) = X H.g := by rw [show d-(d-1)=1 by have:=H.positive;omega,pow_one]
  exact ⟨_,(getE H h a (d-1) (by omega)).trans (congrArg H.v t)⟩

theorem imageW : (test H (wunit H)).range = H.u.range := by
  refine le_antisymm (PureCone.le_of_ratios _ _ _ _ ?_) (includesW H _ mW)
  intro j k hk
  have e : k=W d := Finset.mem_singleton.mp hk
  subst k
  rcases cases j with ⟨n,u,rfl⟩ | rfl
  · exact ⟨_,(getW H _ mW n u).symm⟩
  exact ⟨_,(branchW H _ mW).symm⟩

theorem imageE : (test H (eunit H)).range = H.v.range := by
  refine le_antisymm (PureCone.le_of_ratios _ _ _ _ ?_) (includesE H _ mE)
  intro j k hk
  have e : k=E d := Finset.mem_singleton.mp hk
  subst k
  rcases cases j with ⟨n,u,rfl⟩ | rfl
  · exact ⟨_,(getE H _ mE n u).symm⟩
  exact ⟨_,(branchE H _ mE).symm⟩

theorem imageJ : Surjective (test H (units H)) := by
  let B := (test H (units H)).range
  have wt : τ H 1 ∈ B := includesW H _ wJ ⟨_,u_x H⟩
  have et : τ H (-1) ∈ B := includesE H _ eJ ⟨_,v_x H⟩
  have w : ψ H ∈ B := includesW H _ wJ ⟨_,u_y H⟩
  have t := PureHyperScheme.laurents B (c H.t) wt et
  intro z
  exact generated B H.middle (AlgHom.id ℂ _) t w ⟨z,rfl⟩

end SharpPeriods.PureMonicProj
