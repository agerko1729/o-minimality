module

public import PeriodDeligneSmoothComparison

@[expose] public section

/-! # Lifting the actual Betti filtrations to smooth logarithmic presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFlags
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

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)

open DeligneCurveSheets (Sheets)
open DeligneCurves (mixed)
variable (t:Curves X) (m:Algebraic M) (R:Sheets M)

open DeligneSmoothComparison (target source op push bag split product onto forgets identifies)
theorem weight (k:ℕ) (x:Cohomology (pair R.B) k) (j:ℤ) :
    x∈(target t m R k).W j ↔ ∀i,op R k i x∈(source R k i).W j := by
  rw [identifies]
  change (∀i,DeligneMixedProduct.project (split R k) i x∈(source R k i).W j) ↔ _
  simp only [DeligneSmoothComparison.projs]
theorem hodge (k:ℕ) (x:Cohomology (pair R.B) k) (j:ℤ) :
    x∈(target t m R k).F j ↔ ∀i,op R k i x∈(source R k i).F j := by
  rw [identifies]
  change (∀i,DeligneMixedProduct.project (split R k) i x∈(source R k i).F j) ↔ _
  simp only [DeligneSmoothComparison.projs]
theorem weights (k:ℕ) (x:Cohomology (pair M) (k+1)) (j:ℤ) :
    x∈(mixed t m (k+1)).W j ↔ ∃y,(∀i,op R (k+1) i y∈(source R (k+1) i).W j) ∧ push R (k+1) y=x := by
  rw [←((forgets t m R (k+1)).identifies (onto m R k) j).2]
  exact exists_congr fun y => and_congr (weight t m R (k+1) y j) Iff.rfl
theorem forms (k:ℕ) (x:Cohomology (pair M) (k+1)) (j:ℤ) :
    x∈(mixed t m (k+1)).F j ↔ ∃y,(∀i,op R (k+1) i y∈(source R (k+1) i).F j) ∧ push R (k+1) y=x := by
  rw [←((forgets t m R (k+1)).identifies (onto m R k) j).1]
  exact exists_congr fun y => and_congr (hodge t m R (k+1) y j) Iff.rfl

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem faithful (k:ℕ) (x:Cohomology (pair R.B) k) (h:∀i,op R k i x=0) : x=0 := by
  apply (split R k).injective;rw [map_zero];funext i
  change DeligneMixedProduct.project (split R k) i x=0
  rw [DeligneSmoothComparison.projs,h]

include m t in
theorem above (k:ℕ) : Subsingleton (Cohomology (pair M) (k+3)) := by
  let R := DeligneCurveSheets.sheets t m
  refine _root_.subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y,rfl⟩ := onto m R (k+2) x
  have d : y=0 := faithful R _ y fun i => by
    have := (R.D i).above (R.total i) k
    exact Subsingleton.elim _ _
  rw [d,map_zero]

end SharpPeriods.DeligneCurveFlags


end

/-! ## Weights and Hodge types in every degree except one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFlags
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

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)

open DeligneCurveSheets (Sheets)
open DeligneCurves (mixed)
variable (t:Curves X) (m:Algebraic M) (R:Sheets M)

open DeligneSmoothComparison (target source op push bag split product onto forgets identifies)
def flag (V:Type) [AddCommGroup V] [Module ℂ V] (p:Prop) : Submodule ℂ V :=
  if p then ⊤ else ⊥
omit [CompactSpace X.left] in
include m in
theorem constant (k:ℕ) (u:Prop) (x:Cohomology (pair M) (k+1)) :
    (∃y,(∀i,op R (k+1) i y∈flag _ u) ∧ push R (k+1) y=x) ↔ x∈flag _ u := by
  unfold flag
  by_cases s:u
  · simp only [ite_eq_left s,Submodule.mem_top,implies_true,true_and,iff_true]
    exact onto m R k x
  simp only [ite_eq_right s,Submodule.mem_bot]
  refine ⟨?_,fun h => ⟨0,fun _ => map_zero _,(map_zero _).trans h.symm⟩⟩
  rintro ⟨y,a,rfl⟩
  rw [faithful R _ y a,map_zero]

theorem even (k:ℕ) (h:k≠1) (j:ℤ) :
    (mixed t m k).W j=flag _ (k≤j) ∧ (mixed t m k).F j=flag _ (2*j≤k) := by
  cases k with
  | zero =>
    obtain ⟨a,b⟩ := DeligneCurveDegrees.step (m.full 0) j
    refine ⟨b.trans ?_,a.trans ?_⟩ <;> unfold flag <;> split_ifs <;> first | rfl | omega
  | succ k =>
    let R := DeligneCurveSheets.sheets t m
    have w (i:R.I) : (source R (k+1) i).W j=flag _ (↑(k+1)≤j) := by
      unfold DeligneSmoothComparison.source
      rw [((R.D i).even (R.total i) (k+1) h j).1]
      unfold flag;split_ifs <;> first | rfl | omega
    have f (i:R.I) : (source R (k+1) i).F j=flag _ (2*j≤↑(k+1)) := by
      unfold DeligneSmoothComparison.source
      rw [((R.D i).even (R.total i) (k+1) h j).2]
      unfold flag;split_ifs <;> rfl
    constructor
    · ext x;rw [weights t m R k x j];simp only [w];exact constant m R k _ x
    ext x;rw [forms t m R k x j];simp only [f];exact constant m R k _ x

end SharpPeriods.DeligneCurveFlags


end

/-! ## The bounded degree-one flags -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFlags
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

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)

open DeligneCurveSheets (Sheets)
open DeligneCurves (mixed)
variable (t:Curves X) (m:Algebraic M) (R:Sheets M)

open DeligneSmoothComparison (target source op push bag split product onto forgets identifies)
theorem one (j:ℤ) :
    (j<0 → (mixed t m 1).W j=⊥) ∧ (2≤j → (mixed t m 1).W j=⊤) ∧
    (j≤0 → (mixed t m 1).F j=⊤) ∧ (2≤j → (mixed t m 1).F j=⊥) := by
  have h := (DeligneCurves.intrinsic t m 1).effective
  let R := DeligneCurveSheets.sheets t m
  refine ⟨fun q => bot_unique (((mixed t m 1).up (by omega)).trans_eq h.negative),fun q => ?_,
    fun q => top_unique (h.zero.ge.trans ((mixed t m 1).down q)),fun q => ?_⟩
  · apply top_unique;intro x _
    apply (weights t m R 0 x j).mpr
    obtain ⟨y,hy⟩ := onto m R 0 x
    refine ⟨y,fun i => ?_,hy⟩
    change op R 1 i y∈((R.D i).degreeOne (R.total i)).W j
    rw [Compactification.W,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    trivial
  apply bot_unique;intro x hx
  obtain ⟨y,hy,rfl⟩ := (forms t m R 0 x j).mp hx
  have r : y=0 := faithful R _ y fun i => by
    have w : op R 1 i y∈((R.D i).degreeOne (R.total i)).F j := hy i
    rw [Compactification.H,PureOpen.one,ite_eq_right (by omega),ite_eq_right (by omega)] at w
    exact w
  rw [r,map_zero];exact Submodule.zero_mem _

structure Claims : Prop where
  bounds : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (M:Mark X) (m:Algebraic M) (k:ℕ),
    Subsingleton (Cohomology (pair M) (k+3)) ∧
    (k≠1 → ∀j:ℤ,(mixed (curves s) m k).W j=flag _ (k≤j) ∧ (mixed (curves s) m k).F j=flag _ (2*j≤k)) ∧
      (mixed (curves s) m 1).W 2=⊤ ∧ (mixed (curves s) m 1).F 2=⊥
theorem verified : Claims := ⟨fun _ _ _ _ s _ m k => ⟨above (curves s) m k,even (curves s) m k,
    (one (curves s) m 2).2.1 le_rfl,(one (curves s) m 2).2.2.2 le_rfl⟩⟩
end SharpPeriods.DeligneCurveFlags
