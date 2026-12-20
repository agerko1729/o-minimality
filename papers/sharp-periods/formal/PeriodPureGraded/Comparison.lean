module

public import PeriodPureGraded.Row

@[expose] public section

/-! # Comparing horizontal cohomology with a graded step of de Rham cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration

open PureForms
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (k n : ℕ)
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

theorem membership (x : cocycles (filtration S) k n) :
    send S k n x ∈ image S k n ↔ x ∈ boundaries (filtration S) k n := by
  rw [boundary]
  change (∃ w,drow S n w = row S n x.val) ↔ _
  have h : x.val ∈ forms S n := Closed.step x.prop
  have sub (y) (hy : y ∈ forms S n) : x.val - S.rel.d y ∈ forms S n := by
    intro i m hm
    change x.val i m - S.rel.d y i m = 0
    rw [h i m hm,differential S n y hy i m hm,sub_self]
  constructor
  · rintro ⟨w,e⟩
    let y := place S n w
    have hy : y ∈ forms S n := high S n w
    have t := sub y hy
    refine ⟨y,hy,(step_down S t).mpr ?_⟩
    change row S n x.val - row S n (S.rel.d y) = 0
    rw [row_diff S hy,←drow_eq,show row S n y = w from read_place S n w,e,sub_self]
  rintro ⟨y,hy,he⟩
  change y ∈ forms S n at hy
  have t := sub y hy
  have g := (step_down S t).mp he
  change row S n x.val - row S n (S.rel.d y) = 0 at g
  rw [row_diff S hy,←drow_eq,sub_eq_zero] at g
  exact ⟨_,g.symm⟩

def project := (image S k n).mkQ.comp (send S k n)
theorem surj : Surjective (project S k n) :=
  (image S k n).mkQ_surjective.comp (send_onto S k n)

theorem ker_eq : (boundaries (filtration S) k n).mkQ.ker = (project S k n).ker := by
  rw [Submodule.ker_mkQ,project,LinearMap.ker_comp,Submodule.ker_mkQ]
  exact Submodule.ext fun x => (membership S k n x).symm

/-- Identifies the first page for the ordinary form filtration
with the cohomology of the diagram in this one form degree. -/
def pageIso : Page (filtration S) k n ≃ₗ[ℂ] Horizontal S k n :=
  identify _ _ (boundaries (filtration S) k n).mkQ_surjective (surj S k n) (ker_eq S k n)

theorem page_eq (x : cocycles (filtration S) k n) :
    pageIso S k n ((boundaries (filtration S) k n).mkQ x) = project S k n x :=
  identify_eq ..

def comparison (hs : (filtration S).Strict) : Piece (filtration S) k n ≃ₗ[ℂ] Horizontal S k n :=
  (iso _ k n hs).trans (pageIso S k n)

theorem on_cycle (hs : (filtration S).Strict) (x : cycles (filtration S) k n) :
    comparison S k n hs (leading _ k n x) = project S k n (forget _ k n x) := by
  rw [comparison,LinearEquiv.trans_apply,iso_eq]
  exact page_eq S k n _

end SharpPeriods.PureGraded
