module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

@[expose] public section

/-!
# Detecting a connecting map by a universal lift of cocycles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Snake

variable {ι C : Type*} {c : ComplexShape ι} [Category C] [Abelian C]
  {A : ShortComplex (HomologicalComplex C c)} (h : A.ShortExact)
  {i j : ι} (hij : c.Rel i j)

theorem rule {Z : C} (z : Z ⟶ A.X₃.cycles i) (a : Z ⟶ A.X₂.X i) (y : Z ⟶ A.X₁.cycles j)
    (ha : a ≫ A.g.f i = z ≫ A.X₃.iCycles i)
    (hy : y ≫ A.X₁.iCycles j ≫ A.f.f j = a ≫ A.X₂.d i j) :
    z ≫ A.X₃.homologyπ i ≫ h.δ i j hij = y ≫ A.X₁.homologyπ j := by
  have he := h.δ_eq i j hij (z ≫ A.X₃.iCycles i) (by simp) a ha
    (y ≫ A.X₁.iCycles j) ((Category.assoc _ _ _).trans hy) _ rfl
  have aux (B : HomologicalComplex C c) {k l : ι} (q : Z ⟶ B.cycles k)
      (hl : c.next k = l) (h0 : (q ≫ B.iCycles k) ≫ B.d k l = 0) :
      B.liftCycles (q ≫ B.iCycles k) l hl h0 = q := by
    rw [← cancel_mono (B.iCycles k),liftCycles_i]
  rwa [aux,aux] at he

include h in
theorem testing (i j : ι) : ∃ (Z : C) (z : Z ⟶ A.X₃.cycles i) (a : Z ⟶ A.X₂.X i)
    (y : Z ⟶ A.X₁.cycles j), Epi z ∧ a ≫ A.g.f i = z ≫ A.X₃.iCycles i ∧
    y ≫ A.X₁.iCycles j ≫ A.f.f j = a ≫ A.X₂.d i j := by
  let _ := h.epi_g
  let _ := h.mono_f
  let z := pullback.snd (A.g.f i) (A.X₃.iCycles i)
  let a := pullback.fst (A.g.f i) (A.X₃.iCycles i)
  have ha : a ≫ A.g.f i = z ≫ A.X₃.iCycles i := pullback.condition
  have h0 : (a ≫ A.X₂.d i j) ≫ A.g.f j = 0 := by
    rw [Category.assoc,← A.g.comm,← Category.assoc,ha,Category.assoc,iCycles_d,comp_zero]
  let B := A.map (HomologicalComplex.eval C c j)
  have hB : B.ShortExact := (shortExact_iff_degreewise_shortExact _).mp h j
  let _ := hB.mono_f
  let b : _ ⟶ A.X₁.X j := hB.exact.lift (a ≫ A.X₂.d i j) h0
  have hb : b ≫ A.f.f j = a ≫ A.X₂.d i j := hB.exact.lift_f _ h0
  have hh : b ≫ A.X₁.d j (c.next j) = 0 := by
    rw [← cancel_mono (A.f.f (c.next j)),Category.assoc,← A.f.comm,← Category.assoc,hb,Category.assoc,
      d_comp_d,comp_zero,zero_comp]
  refine ⟨_,z,a,A.X₁.liftCycles b _ rfl hh,inferInstance,ha,?_⟩
  rw [← Category.assoc,liftCycles_i,hb]

end Snake

end SharpPeriods.RelativeBetti.LongExact
