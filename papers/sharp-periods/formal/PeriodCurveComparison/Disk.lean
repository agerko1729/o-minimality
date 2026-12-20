module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PeriodCurveComparison.Equations

@[expose] public section

/-!
# Local fundamental matrices and their inverses on the complex line
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}

def Hol (A : ℂ → Mat r) (U : Set ℂ) := ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U

def DMat (A : ℂ → Mat r) (B : Mat r) (z : ℂ) := ∀ i j, HasDerivAt (fun w => A w i j) (B i j) z

theorem DMat.act {B : Mat r} (h : DMat A B z) {v : Vector r} (hy : HasDerivAt y v z) :
    HasDerivAt (fun w => A w *ᵥ y w) (B *ᵥ y z + A z *ᵥ v) z := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h i j).mul (hasDerivAt_pi.mp hy j)
  simpa only [Pi.add_apply,Matrix.mulVec,dotProduct,Finset.sum_add_distrib,Pi.mul_apply] using ht

structure Frame (A : ℂ → Mat r) (U : Set ℂ) where
  forward : ℂ → Mat r
  back : ℂ → Mat r
  inv : ∀ z ∈ U, back z * forward z = 1
  rule : ∀ z ∈ U, DMat forward (A z * forward z) z
  rule_back : ∀ z ∈ U, DMat back (-(back z * A z)) z

abbrev point (z : ℂ) : SharpLN.LN.Space 1 := fun _ => z

theorem point_deriv (z : ℂ) : HasDerivAt point (Pi.single 0 1) z := by
  apply hasDerivAt_pi.mpr
  intro i
  rw [Subsingleton.elim i 0,Pi.single_eq_same]
  exact hasDerivAt_id z

def system (hu : IsOpen U) (h : Hol A U) : Horizontal.Ordinary 1 r where
  base := {x | x 0 ∈ U}
  isOpen := hu.preimage (continuous_apply _)
  left _ x := A (x 0)
  analytic _ i j x hx := ((h i j).analyticOnNhd hu _ hx).comp (f := fun z : SharpLN.LN.Space 1 => z 0)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt x)
  flat _ _ i j := by rw [Subsingleton.elim i j]

theorem matrix_deriv {V : Set (SharpLN.LN.Space 1)} {G : SharpLN.LN.Space 1 → Mat r}
    (h : Horizontal.HolMat G V) (hz : point z ∈ V) :
    DMat (G ∘ point) (Horizontal.dm 0 G (point z)) z :=
  fun i j => (h i j _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z (point_deriv z)

theorem local_frame (hu : IsOpen U) (h : Hol A U) (hz : z ∈ U) :
    ∃ V, IsOpen V ∧ V ⊆ U ∧ z ∈ V ∧ Nonempty (Frame A V) := by
  obtain ⟨V,hv,hsub,hp,⟨F⟩⟩ := (system hu h).frame (z := point z) hz
  refine ⟨point ⁻¹' V,hv.preimage (continuous_pi fun _ => continuous_id),fun _ hx => hsub hx,hp,
    ⟨F.forward ∘ point,F.back ∘ point,fun _ hx => F.inv _ hx,?_,?_⟩⟩
  · intro w hw
    have he := matrix_deriv F.analytic hw
    rw [F.rule _ hw] at he
    exact he
  · intro w hw
    have he := matrix_deriv F.analytic_back hw
    rw [F.rule_back _ hw] at he
    exact he

end SharpPeriods.CurveComparison
