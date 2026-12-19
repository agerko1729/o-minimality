module

public import PeriodBundle.Connection
public import PeriodGeometry.MovingLoop

@[expose] public section

/-!
# Spectral criteria with variable recovery
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Rational logarithmic frame changes and rectangular presentations
-/

section Extend

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal

variable {n a r l : ℕ} {A : Affine n a}

/-- A logarithmic lattice written with generators and an algebraic
left inverse on the open stratum. No choice of constant recovery
or bound for the polar orders is required. -/
structure Extension (B : Connection A r) (l : ℕ) where
  rows : Fin l → Fin r → Fraction (n+a)
  recover : Fin r → Fin l → Fraction (n+a)
  left : Fin n → Fin l → Fin l → Fraction (n+a)
  regular : ∀ x ∈ A.good, ∀ i j, (rows i j).regular x
  recover_regular : ∀ x ∈ A.good, ∀ i j, (recover i j).regular x
  extended : ∀ x ∈ A.part, ∀ i j k, (left i j k).regular x
  inverse : ∀ x ∈ A.good, values recover x * values rows x = 1
  compatible : ∀ x ∈ A.good, ∀ i, A.rowDerivative rows i x + values rows x * B.left i x =
    values (left i) x * values rows x

namespace Extension

variable {B : Connection A r} (F : Extension B l) (D : A.Disc)

/-- The coefficient-chain construction of Affine.Model depends
only on its left equations. Forget the frame to reuse it. -/
def emptyBase : Ordinary 0 0 where
  base := univ
  isOpen := isOpen_univ
  left := Fin.elim0
  analytic i := Fin.elim0 i
  flat _ _ i := Fin.elim0 i

def data : A.Model emptyBase l where
  map := Fin.elim0
  rows _ := Fin.elim0
  recover := 0
  left := F.left
  map_regular _ _ i := Fin.elim0 i
  into _ _ := mem_univ _
  row_regular _ _ _ i := Fin.elim0 i
  identity _ _ := Subsingleton.elim _ _
  left_regular := F.extended
  compatible _ _ _ := Subsingleton.elim _ _

def matrix (z : Space n) := values F.rows (D.lift z)

theorem derivative_order {z : Space n} (hz : z ∈ regularDisc n D.s 32) (i : Fin n) :
    md D.s (D.order i) (F.matrix D) z = D.factor i (D.lift z) • A.rowDerivative F.rows i (D.lift z) := by
  ext t q
  exact D.mixed_log hz.1 ((F.rows t q).analytic (F.regular _ (D.into_good hz) t q)).differentiableAt i

def presentation : Presentation (B.system D) l where
  rows := F.matrix D
  analytic z hz i j := by
    have h := Affine.Model.to_large D (by norm_num) hz
    exact ((F.rows i j).analytic (F.regular _ (D.into_good h) i j)).comp (D.selector.analytic _ h.1)
  left := (F.data.presentation D).left
  compatible z hz i := by
    obtain ⟨k,rfl⟩ := D.order.surjective i
    have h := Affine.Model.to_large D (by norm_num) hz
    change md D.s (D.order k) (F.matrix D) z + F.matrix D z * B.coeff D (D.order k) z =
      values (F.data.coefficient D (D.order k)) (D.lift z) * F.matrix D z
    rw [F.derivative_order D h,B.coeff_order,scale_eq D h.1,F.data.coefficient_value,
      Matrix.mul_smul,Matrix.smul_mul,← smul_add,matrix,F.compatible _ (D.into_good h)]
    rfl

theorem inverse_on {z : Space n} (hz : z ∈ regularDisc n D.s 16) :
    values F.recover (D.lift z) * (F.presentation D).rows z = 1 :=
  F.inverse _ (D.into_good (Affine.Model.to_large D (by norm_num) hz))

theorem coefficients :
    ∃ m d b, ∃ H : ComplexSystem n m D.s d b 16, Nonempty (LeftCoefficients H (F.presentation D).left) := by
  obtain ⟨K,hK⟩ := F.data.profile_exists D
  exact ⟨_,_,_,F.data.system D hK,⟨F.data.coefficients D hK⟩⟩

end Extension

end Extend

/-!
## Spectral criteria with variable recovery
-/

section Circle

open Matrix SharpLN.LN Boxes Boxes.Cover AlgebraicChart Horizontal Exponential

variable {n a r l : ℕ} {A : Affine n a}

namespace Connection

variable (B : Connection A r)

def Circles := ∀ (D : A.Disc) (i : Fin D.s), CircleSpectrum ((B.system D).monodromy i)

def Quasi := ∀ (D : A.Disc) (i : Fin D.s), QuasiUnipotent ((B.system D).monodromy i)

theorem Quasi.circles {B : Connection A r} (h : B.Quasi) : B.Circles := fun D i => (h D i).circle

def Transverse := ∀ (D : A.Disc) (i : Fin D.s),
  ∃ l, ∃ T : Transversal (B.system D) i l, RationalSpectrum (T.left T.center)

theorem Transverse.quasi {B : Connection A r} (h : B.Transverse) : B.Quasi := by
  intro D i
  obtain ⟨_,T,ht⟩ := h D i
  exact T.quasi ht

end Connection

namespace Extension

variable {B : Connection A r} (F : Extension B l) (D : A.Disc)

def RealResidues := ∀ x ∈ A.part, ∀ i, A.u x i = 0 → ∀ b, (endo (values (F.left i) x)).HasEigenvalue b → b.im = 0

def RationalResidues := ∀ x ∈ A.part, ∀ i, A.u x i = 0 → RationalSpectrum (values (F.left i) x)

theorem rank : Function.Injective ((F.presentation D).solution.value 0).mulVec := by
  let K := values F.recover (D.lift (proj D.s 0))
  have hz : proj D.s (0 : Space n) ∈ regularDisc n D.s 16 := ⟨origin_mem (by norm_num),proj_regular D.s 0⟩
  have he : K * (F.presentation D).solution.value 0 = 1 := by
    change K * ((F.presentation D).rows _ * (B.system D).normalized 0) = _
    rw [(B.system D).normalized_spec.2.2,Matrix.mul_one]
    exact F.inverse_on D hz
  intro u v h
  simpa only [mulVec_mulVec,he,one_mulVec] using congrArg (fun w => K *ᵥ w) h

theorem residue_value (i : Fin D.s) : ∃ x ∈ A.part, ∃ k, A.u x k = 0 ∧
    (F.presentation D).residue i = values (F.left k) x :=
  F.data.residue_value D i

theorem circles_of_real (he : F.RealResidues) : B.Circles := by
  intro D
  obtain ⟨_,_,_,H,⟨hH⟩⟩ := F.coefficients D
  refine (F.presentation D).solution.realBoundary_circle hH (F.rank D) fun i b hb => ?_
  obtain ⟨x,hx,k,hk,hw⟩ := F.residue_value D i
  change (endo ((F.presentation D).residue i)).HasEigenvalue b at hb
  rw [hw] at hb
  exact he _ hx _ hk _ hb

theorem quasi_of_rational (he : F.RationalResidues) : B.Quasi := by
  intro D i
  obtain ⟨_,_,_,H,⟨hH⟩⟩ := F.coefficients D
  refine quasi_of_roots fun b hb => ?_
  obtain ⟨u,hu,rfl⟩ := (F.presentation D).solution.boundary_spectrum hH (F.rank D) i hb
  obtain ⟨x,hx,k,hk,hw⟩ := F.residue_value D i
  change (endo ((F.presentation D).residue i)).HasEigenvalue u at hu
  rw [hw] at hu
  obtain ⟨q,rfl⟩ := he x hx k hk u hu
  exact rational_phase q

end Extension

end Circle

end
end SharpPeriods.Bundle
