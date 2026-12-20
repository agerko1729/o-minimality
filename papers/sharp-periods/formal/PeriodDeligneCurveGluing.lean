module

public import PeriodDeligneProductGrades
public import PeriodDeligneComponentCover

@[expose] public section

/-! # Integral mixed cohomology with all intersections marked -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveGluing
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]

open DeligneExceptional (enlarge)
open DeligneComponentCover (Large large)
open DeligneGradedPolarization (All)
open DeligneEffective (Effective)
open DeligneCurveDegrees (trivialStructure)
open DeligneMarked (arrow)
variable (t:Curves X) (m:Algebraic M) (S:Large M)
abbrev part (i:Index X) (k:ℕ) := DeligneCurveComponents.mixed (t i) (m.pull (enter i)) k
abbrev project (M:Mark X) (k:ℕ) (i:Index X) := RelativeBetti.pull k (projection (enter i) M)
abbrev push (k:ℕ) := RelativeBetti.pull k (enlarge S.larger)
def whole (k:ℕ) : DeligneCanonical.Mixed S.B k :=
  DeligneMixedProduct.mixed (S.split m k) ((S.closed m).full k)
    (fun i => part t (S.closed m) i k) (S.integral m k)
theorem weight (k:ℕ) (x:Cohomology (pair S.B) k) (j:ℤ) :
    x∈(whole t m S k).W j ↔ ∀i,project S.B k i x∈(part t (S.closed m) i k).W j := by
  change (∀i,S.split m k x i∈(part t (S.closed m) i k).W j) ↔ _
  simp only [S.evaluate,project]
theorem hodge (k:ℕ) (x:Cohomology (pair S.B) k) (j:ℤ) :
    x∈(whole t m S k).F j ↔ ∀i,project S.B k i x∈(part t (S.closed m) i k).F j := by
  change (∀i,S.split m k x i∈(part t (S.closed m) i k).F j) ↔ _
  simp only [S.evaluate,project]
theorem maps (k:ℕ) (i:Index X) :
    (whole t m S k).Maps (part t (S.closed m) i k) (project S.B k i) :=
  ⟨fun _ z => RationalHodge.integral _ (integral_pull _ _ z),fun n x h => (weight t m S k x n).mp h i,
    fun p x h => (hodge t m S k x p).mp h i⟩
theorem effective (k:ℕ) : Effective (whole t m S k) :=
  DeligneMixedProduct.effective _ _ _ _ (fun _ => DeligneCurveComponents.effective _ _ _)
theorem polarized (k:ℕ) : All (whole t m S k) :=
  DeligneProductGrades.polarized _ _ _ _ (fun _ => DeligneCurveComponents.effective _ _ _)
    (fun _ => DeligneCurveComponents.graded _ _ _)
theorem zero : whole t m S 0=trivialStructure ((S.closed m).full 0) := by
  apply DeligneExceptional.zero_type _ (effective t m S 0)
  apply top_unique;intro x _
  refine (weight t m S 0 x 0).mpr fun i => ?_
  rw [part,DeligneCurveComponents.zero]
  exact Submodule.mem_top

end SharpPeriods.DeligneCurveGluing


end

/-! ## Finite enlargement changes only weight zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveGluing
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]

open DeligneExceptional (enlarge)
open DeligneComponentCover (Large large)
open DeligneGradedPolarization (All)
open DeligneEffective (Effective)
open DeligneCurveDegrees (trivialStructure)
open DeligneMarked (arrow)
variable (t:Curves X) (m:Algebraic M) (S:Large M)
omit [CompactSpace X.left] in
include m in
theorem onto (k:ℕ) : Surjective (push S (k+1)) := by
  have := DeligneModification.hausdorff X
  exact DeligneFiniteExtras.surjective S.larger m.closed S.extra k
omit [CompactSpace X.left] in
include m in
theorem iso (k:ℕ) : Bijective (push S (k+2)) := by
  have := DeligneModification.hausdorff X
  exact Local.bijective_pull _ _ (DeligneFiniteExtras.iso S.larger m.closed S.extra k)
theorem bound (k:ℕ) : (push S (k+1)).ker≤(whole t m S (k+1)).W 0 := by
  cases k with
  | succ k => exact (LinearMap.ker_eq_bot.mpr (iso m S k).1).le.trans bot_le
  | zero =>
    intro x hx
    refine (weight t m S 1 x 0).mpr fun i => ?_
    let v : pre (enter i) M ⊆ pre (enter i) S.B := preimage_mono S.larger
    apply DeligneCurveComponents.kernel (t i) ((S.closed m).pull (enter i)) v
    change pull 1 (enlarge v) (pull 1 (projection (enter i) S.B) x)=0
    rw [←LinearMap.comp_apply,←DeligneExceptional.pull_comp,DeligneExceptional.square (enter i) S.larger,
        DeligneExceptional.pull_comp,LinearMap.comp_apply,show pull 1 (enlarge S.larger) x=0 from hx,map_zero]

def result : (k:ℕ) → DeligneCanonical.Mixed M k
  | 0 => trivialStructure (m.full 0)
  | k+1 => DeligneEffective.descend (whole t m S (k+1)) (push S (k+1)) (m.full (k+1))
      (fun _ h => integral_pull _ _ h) (onto m S k) (bound t m S k) (effective t m S (k+1))
theorem projects (k:ℕ) : (whole t m S k).Maps (result t m S k) (push S k) := by
  cases k with
  | zero => rw [zero];exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    exact DeligneEffective.maps _ _ (m.full (k+1)) (fun _ h => integral_pull _ _ h)
      (onto m S k) (bound t m S k) (effective t m S (k+1))
theorem ready (k:ℕ) : Effective (result t m S k) := by
  cases k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k =>
    exact DeligneEffective.effective _ _ (m.full (k+1)) (fun _ h => integral_pull _ _ h)
      (onto m S k) (bound t m S k) (effective t m S (k+1))
theorem graded (k:ℕ) : All (result t m S k) := by
  cases k with
  | zero => exact DeligneGradedPolarization.immediate _ (ready t m S 0) rfl
  | succ k => exact DeligneFiniteModification.surject (projects t m S _) (onto m S k) (polarized t m S _)

end SharpPeriods.DeligneCurveGluing


end

/-! ## The quotient structures on singular scheme pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveGluing
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]

open DeligneExceptional (enlarge)
open DeligneComponentCover (Large large)
open DeligneGradedPolarization (All)
open DeligneEffective (Effective)
open DeligneCurveDegrees (trivialStructure)
open DeligneMarked (arrow)
variable (t:Curves X) (m:Algebraic M) (S:Large M)
structure Claims : Prop where
  produces : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (t:Curves X) (M:Mark X) (m:Algebraic M) (S:Large M) (k:ℕ),
      Effective (result t m S k) ∧ All (result t m S k) ∧
      (whole t m S k).Maps (result t m S k) (push S k) ∧
      Surjective (push S (k+1)) ∧ (push S (k+1)).ker≤(whole t m S (k+1)).W 0
theorem verified : Claims := ⟨fun _ _ _ _ t _ m S k => ⟨ready t m S k,graded t m S k,
    projects t m S k,onto m S k,bound t m S k⟩⟩
end SharpPeriods.DeligneCurveGluing
