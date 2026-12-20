module

public import PeriodAlgebraicBundleRealization.Dense
public import PeriodFreeConnection

@[expose] public section

/-! # Flat connections associated to commuting partial derivatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
namespace Operator
variable {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) {V : Type} [AddCommGroup V] [Module K V]
    (d : Fin n → V →+ V)
    (e : ∀ i a x,d i (a • x) = diff D i a • x + a • d i x)
    (h : ∀ i j x,d i (d j x) = d j (d i x))
    (δ η ρ : Derivation ℂ K K)

def apply : Derivation ℂ K K →ₗ[K] (V →+ V) where
  toFun τ := ∑ i,τ (D.x i) • d i
  map_add' τ σ := by simp only [Derivation.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a τ := by simp only [Derivation.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]
theorem formula (x) : apply D d δ x = ∑ i,δ (D.x i) • d i x := by
  unfold apply;exact AddMonoidHom.finsetSum_apply _ _ _
include e in
theorem product (a x) : apply D d δ (a • x) = δ a • x + a • apply D d δ x := by
  rw [D.rule δ a]
  simp only [formula,e,smul_add,Finset.sum_add_distrib,Finset.sum_smul,Finset.smul_sum,smul_smul,smul_eq_mul]
  simp only [mul_comm]
def cross (x : V) := ∑ i,∑ j,(η (D.x i)*δ (D.x j)) • d j (d i x)
include e in
theorem double (x) : apply D d δ (apply D d η x) =
    (∑ i,δ (η (D.x i)) • d i x) + cross D d δ η x := by
  rw [formula D d η,map_sum]
  simp only [product D d e,formula,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,cross]
include h in
theorem symmetric (x) : cross D d δ η x = cross D d η δ x := by
  unfold cross;rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,h]
def flat : FormalConnection.Flat K V where
  apply := apply D d
  leibniz := product D d e
  bracket τ σ ϕ he x := by
    rw [double D d e,double D d e,symmetric D d h τ σ,formula]
    simp only [he,sub_smul,Finset.sum_sub_distrib];abel
theorem coordinate (i x) : (flat D d e h).apply (D.component i) x = d i x := by
  change apply D d (D.component i) x = d i x
  rw [formula];change ∑ j,(D.frame i).op (D.x j) • d j x = _
  simp [D.dual]
end Operator

end SharpPeriods.AlgebraicBundleRealization


end

/-! ## Gauss–Manin on a free affine module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
variable {S : Rings K G} [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)
abbrev F := S.family A.D (S.smooth A.D)
abbrev W := (S.respects A.D (S.smooth A.D)).operators k
def basis := LinearEquiv.ofBijective (combo (restricted S k) A.v) A.basis
def der (i : Fin A.n) := (basis A).symm.toLinearMap.comp (((W A).d i).comp (basis A).toLinearMap)
theorem sends (i x) : basis A (der A i x) = (W A).d i (basis A x) := (basis A).apply_symm_apply _
theorem move (i x) : (basis A (der A i x)).val = (F A).op i (basis A x).val := congrArg Subtype.val (sends A i x)

omit [∀i,Algebra.Smooth K (S.R i)] in
theorem mult (b : K) (x) : basis A (b • x) = restricted S k b (basis A x) := combo_scale _ _ _ _
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem std (j) : basis A (Pi.single j 1) = A.v j := combo_single _ _ _
theorem leibniz (i b x) : der A i (b • x) = diff A.D i b • x + b • der A i x := by
  apply (basis A).injective;apply Subtype.ext
  rw [move,map_add,mult,mult,mult]
  change (F A).op i ((F A).action b _) = (F A).action _ _ + (F A).action b (basis A (der A i x)).val
  rw [move,(F A).leibniz];rfl
theorem commute (i j x) : der A i (der A j x) = der A j (der A i x) := by
  apply (basis A).injective
  simp only [sends]
  exact DFunLike.congr_fun ((W A).dd i j) (basis A x)
def connection : FormalConnection.Flat K (Fin A.r → K) :=
  Operator.flat A.D (fun i => (der A i).toAddMonoidHom) (leibniz A) (commute A)
theorem derivative (i x) : (connection A).apply (A.D.component i) x = der A i x :=
  Operator.coordinate _ _ _ _ _ _
def matrix (i : Fin A.n) (a b : Fin A.r) := der A i (Pi.single a 1) b
theorem coefficients (i a) : (W A).d i (A.v a) = ∑ b,restricted S k (matrix A i a b) (A.v b) := by
  rw [← std A a,← sends];rfl

end SharpPeriods.AlgebraicBundleRealization
