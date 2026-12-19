module

public import PeriodBundle.Logarithmic

@[expose] public section

/-!
# Logarithmic matrix one-forms and their residues
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Contraction against the logarithmic coordinate fields
-/

section Axis

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

variable {m n a r : ℕ} {A : Affine n a}

theorem rational_inv {U : Set (Space m)} {B : Space m → Mat r} (h : RegularMatrix U B)
    (hu : ∀ x ∈ U, IsUnit (B x)) : RegularMatrix U (fun x => (B x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((Rational.det h).inv fun x hx => ((Matrix.isUnit_iff_isUnit_det _).mp (hu x hx)).ne_zero).mul
    (Rational.adjugate h i j)

theorem rational_field (A : Affine n a) (i : Fin n) (j : Fin (n+a)) :
    Rational A.part (fun x => A.field i x j) := by
  have h : RegularMatrix A.part (matrix A.eqs) := fun _ _ => Rational.poly _
  have hr := rational_inv h (fun x hx => A.nonsingular x hx.1)
  simp only [Affine.field,Affine.tangent,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
  exact (Rational.poly _).mul (Rational.sum fun k => (hr j k).mul (Rational.const _))

def normalRate (A : Affine n a) (x w : Space (n+a)) (i : Fin n) :=
  fderiv ℂ (fun y => A.u y i) x w / A.u x i

theorem normal_field {x : Space (n+a)} (hx : x ∈ A.good) (i : Fin n) :
    normalRate A x (A.field i x) = Pi.single i 1 := by
  have h : fderiv ℂ (evaluate A.eqs) x (A.field i x) = A.u x i • Pi.single (i.castAdd a) 1 := by
    rw [evaluate_derivative,Affine.field,Affine.tangent,mulVec_smul,mulVec_mulVec,
      mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (A.nonsingular _ hx.1.1)),one_mulVec]
  funext t
  have hk : fderiv ℂ (fun y => A.u y t) x (A.field i x) =
      fderiv ℂ (evaluate A.eqs) x (A.field i x) (t.castAdd a) :=
    DFunLike.congr_fun (fderiv_apply (evaluate_analytic A.eqs x).differentiableAt (t.castAdd a)) _
  rw [normalRate,hk,h]
  by_cases he : t = i
  · subst t; simp [hx.2 i]
  · simp [he,(Fin.castAdd_injective n a).ne he]

theorem combine_single (K : Fin n → Mat r) (i : Fin n) : combine K (Pi.single i 1) = K i := by
  ext p q
  simp [combine_apply,Pi.single_apply,ite_mul]

theorem field_zero {x : Space (n+a)} {i : Fin n} (h : A.u x i = 0) : A.field i x = 0 := by
  simp [Affine.field,h]

theorem field_tangent {x : Space (n+a)} (hx : x ∈ A.good) (i : Fin n) : Tangent A.good x (A.field i x) :=
  fun _ hf hz => vanishes hx hf hz i

end Axis

/-!
## Logarithmic matrix one-forms and their residues
-/

section Form

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

variable {n a j r : ℕ} (A : Affine n a)

/-- The coefficient matrices of a logarithmic one-form
`Σ Gᵢ duᵢ/uᵢ + Σ Hₖ dxₖ` in local affine coordinates. -/
structure LogForm (r : ℕ) where
  residue : Fin n → Space (n+a) → Mat r
  smooth : Fin (n+a) → Space (n+a) → Mat r
  poles : ∀ i, RegularMatrix A.part (residue i)
  regular : ∀ k, RegularMatrix A.part (smooth k)

namespace LogForm

variable {A} (F : LogForm A r)

def atTangent (x v : Space (n+a)) :=
  combine (fun k => F.residue k x) (normalRate A x v) + contract F.smooth x v

def left (i : Fin n) (x : Space (n+a)) := F.residue i x + contract F.smooth x (A.field i x)

theorem left_regular (i : Fin n) : RegularMatrix A.part (F.left i) := by
  intro p q
  simp only [left,Matrix.add_apply,contract,combine_apply]
  exact (F.poles i p q).add (Rational.sum fun k => (rational_field A i k).mul (F.regular k p q))

theorem on_field {x : Space (n+a)} (hx : x ∈ A.good) (i : Fin n) :
    F.atTangent x (A.field i x) = F.left i x := by
  rw [atTangent,normal_field hx,combine_single,left]

theorem at_boundary {x : Space (n+a)} {i : Fin n} (he : A.u x i = 0) : F.left i x = F.residue i x := by
  ext p q
  simp [left,field_zero he,contract,combine_apply]

def Real := ∀ x ∈ A.part, ∀ i, A.u x i = 0 → ∀ b, (endo (F.residue i x)).HasEigenvalue b → b.im = 0

def RationalExponents := ∀ x ∈ A.part, ∀ i, A.u x i = 0 → RationalSpectrum (F.residue i x)

end LogForm

variable {B : Flat j r} (P : Projection B)

/-- A meromorphic isomorphism on the punctured chart. The usual
gauge identity is imposed on tangent vectors of the
ordinary stratum. The inverse of the gauge is computed. -/
structure LogGauge where
  form : LogForm P.chart r
  gauge : Fin r → Fin r → Fraction (P.n+P.a)
  regular : ∀ x ∈ P.chart.good, ∀ i k, (gauge i k).regular x
  basis : ∀ x ∈ P.chart.good, (values gauge x).det ≠ 0
  rule : ∀ x ∈ P.chart.good, ∀ v, Tangent P.chart.good x v →
    Matrix.of (fun i k => fderiv ℂ (gauge i k).value x v) +
        values gauge x * contract B.form (P.base x) (fderiv ℂ P.base x v) =
      form.atTangent x v * values gauge x

namespace LogGauge

variable {P} (G : LogGauge P)

def frame : Frame P.pull where
  rows := G.gauge
  left i := (G.form.left_regular i).fractions
  regular := G.regular
  basis := G.basis
  extended x hx i := (G.form.left_regular i).regular x hx
  compatible x hx i := by
    rw [(G.form.left_regular i).values_eq x hx.1,← G.form.on_field hx]
    change _ + _ * B.left P.chart P.base i x = _
    rw [Flat.left,Flat.step_eq _ _ (P.analytic _ hx).differentiableAt]
    exact G.rule _ hx _ (field_tangent hx i)

theorem boundary {x : Space (P.n+P.a)} (hx : x ∈ P.chart.part) {i : Fin P.n} (hi : P.chart.u x i = 0) :
    values (G.frame.left i) x = G.form.residue i x :=
  ((G.form.left_regular i).values_eq _ hx).trans (G.form.at_boundary hi)

theorem real (h : G.form.Real) : G.frame.extension.RealResidues := by
  intro x hx i hi
  change ∀ b, (endo (values (G.frame.left i) x)).HasEigenvalue b → b.im = 0
  rw [G.boundary hx hi]
  exact h x hx i hi

theorem rational (h : G.form.RationalExponents) : G.frame.extension.RationalResidues := by
  intro x hx i hi
  change RationalSpectrum (values (G.frame.left i) x)
  rw [G.boundary hx hi]
  exact h x hx i hi

def ofReal (h : G.form.Real) : Logarithmic B := Logarithmic.ofReal G.frame (G.real h)

def ofRational (h : G.form.RationalExponents) : Logarithmic B := Logarithmic.ofRational G.frame (G.rational h)

end LogGauge

end Form

end
end SharpPeriods.Bundle
