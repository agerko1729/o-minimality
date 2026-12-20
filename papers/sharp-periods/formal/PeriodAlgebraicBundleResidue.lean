module

public import PeriodAlgebraicBundleResidue.Expansion

@[expose] public section

/-! # Polynomial graph models of ordinary smooth coframes over function fields -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open AlgebraicBundleShear
variable {K F L R T : Type} [Field K] [Field F] [Field L] [Algebra F L] [Algebra K L]
    [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] [Fintype T]
    [Module.Finite F L] [Algebra.IsSeparable F L]
    (Q : Coframe.Coordinates K L T) (P : Spread.Smooth L R) (o : P.logarithmic = ∅)

def Dense (u : T → L) (S : Set R) :=
  ∀ a : R, ∃ b ∈ Fraction.base (K := K) u, b ≠ 0 ∧ b • a ∈ S

theorem ordinary (h : Coefficient.Dense (K := K) (F := F) Q.x) :
    ∃ (I : Type) (_ : Fintype I) (A : Chart (Q.absolute P o) I),
      Dense (K := K) Q.x (range (MvPolynomial.aeval A.z : MvPolynomial I K →ₐ[K] R)) := by
  let v := Finset.univ.image (Module.finBasis F L)
  obtain ⟨s,⟨A,ha⟩,hv⟩ := ((Expansion.sheets Q P o h).and (Filter.eventually_ge_atTop v)).exists
  refine ⟨_,_,A,fun a => ?_⟩
  rw [ha]
  exact Fraction.dense Q.x h P s (fun i => hv (Finset.mem_image_of_mem _ (Finset.mem_univ i))) a

structure Claims : Prop where
  parts : ∀ (K R I : Type) [Field K] [CommRing R] [Algebra K R] [Fintype I]
    (X Y : Coframe.Coordinates K R I) (k : I) (a : R),
    ∑ i, (Y.frame i).op (Jacobi.jac X Y i k * (a * Jacobi.rho X Y)) = (X.frame k).op a * Jacobi.rho X Y
  chart : ∀ (K F L R T : Type) [Field K] [Field F] [Field L] [Algebra F L] [Algebra K L]
    [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] [Fintype T]
    [Module.Finite F L] [Algebra.IsSeparable F L]
    (Q : Coframe.Coordinates K L T) (P : Spread.Smooth L R) (o : P.logarithmic = ∅),
    Coefficient.Dense (K := K) (F := F) Q.x →
    ∃ (I : Type) (_ : Fintype I) (A : Chart (Q.absolute P o) I),
      Dense (K := K) Q.x (range (MvPolynomial.aeval A.z : MvPolynomial I K →ₐ[K] R))
  residue : ∀ (K R I J : Type) [Field K] [CommRing R] [Algebra K R] [Fintype I]
    (X : Coframe.Coordinates K R J) (A : Chart X I) (n : ℕ) (e : I ⊕ I ≃ Fin n),
    (range (MvPolynomial.aeval A.z : MvPolynomial I K →ₐ[K] R) ⊆ range (A.functional e)) ∧
    (∀ i p, A.functional e ((A.graph e).module'.d (e (.inr i)) p) = 0) ∧
    (∀ i ∉ range A.label, ∀ p, A.functional e ((A.graph e).module'.x (e (.inl i)) p) = 0) ∧
    (∀ i p, A.functional e ((A.graph e).module'.x (e (.inl (A.label i))) p) = X.x i * A.functional e p) ∧
    (∀ i p, A.functional e ((A.graph e).module'.d (e (.inl (A.label i))) p) = (X.frame i).op (A.functional e p))

theorem verified : Claims where
  parts _ _ _ _ _ _ _ := Jacobi.parts
  chart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := ordinary
  residue _ _ _ _ _ _ _ _ _ A _ e := ⟨A.onto e,A.tangent e,A.normal e,A.horizontal_x e,A.horizontal_d e⟩


end SharpPeriods.AlgebraicBundleResidue
