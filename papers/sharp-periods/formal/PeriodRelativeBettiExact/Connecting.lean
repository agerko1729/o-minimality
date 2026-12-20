module

public import PeriodRelativeBettiExact.Sequence
public import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

/-!
# Computing the connecting map by lifting and differentiating cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex RelativeBetti.Kronecker

variable {K : Type} [CommRing K] {A : ShortComplex (Cochains K)} (h : A.ShortExact) (k : ℕ)

theorem derivative (C : Cochains K) (z : Closed (C.sc k)) : C.d k (k+1) z.val = 0 := by
  rw [← (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel k (k+1) from rfl)]
  exact z.2

private theorem choice_eq (C : Cochains K) (z : Closed (C.sc k)) (j : ℕ)
    (hj : (ComplexShape.up ℕ).next k = j) (hz : C.d k j z.val = 0) :
    C.cyclesMk z.val j hj hz = (C.sc k).moduleCatCyclesIso.inv z := by
  apply (ModuleCat.mono_iff_injective (C.iCycles k)).mp inferInstance
  have he : C.iCycles k ((C.sc k).moduleCatCyclesIso.inv z) = z.val :=
    ConcreteCategory.congr_hom (C.sc k).moduleCatCyclesIso_inv_iCycles z
  exact (C.i_cyclesMk _ j hj hz).trans he.symm

theorem connecting (z : Closed (A.X₃.sc k)) (a : A.X₂.X k) (y : Closed (A.X₁.sc (k+1)))
    (ha : A.g.f k a = z.val) (hy : A.f.f (k+1) y.val = A.X₂.d k (k+1) a) :
    h.δ k (k+1) rfl (cls _ z) = cls _ y := by
  have he := h.δ_apply k (k+1) rfl z.val (derivative k A.X₃ z) a ha y.val hy _ rfl
  erw [choice_eq k A.X₃ z,choice_eq (k+1) A.X₁ y] at he
  rw [cls_eq,cls_eq]
  exact he

include h in
theorem lifting (z : Closed (A.X₃.sc k)) :
    ∃ (a : A.X₂.X k) (y : Closed (A.X₁.sc (k+1))),
      A.g.f k a = z.val ∧ A.f.f (k+1) y.val = A.X₂.d k (k+1) a := by
  let hh := (shortExact_iff_degreewise_shortExact _).mp h
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective (A.g.f k)).mp (hh k).epi_g z.val
  have h0 : A.g.f (k+1) (A.X₂.d k (k+1) a) = 0 := by
    calc
      _ = A.X₃.d k (k+1) (A.g.f k a) := ConcreteCategory.congr_hom (A.g.comm k (k+1)).symm a
      _ = 0 := by rw [ha,derivative]
  obtain ⟨y,hy⟩ := ((exact_values (hh (k+1)).exact (A.X₂.d k (k+1) a)).mp h0)
  exact ⟨a,⟨y,h.d_eq_zero_of_f_eq_d_apply k (k+1) a y hy _⟩,ha,hy⟩

end SharpPeriods.RelativeBetti.LongExact
