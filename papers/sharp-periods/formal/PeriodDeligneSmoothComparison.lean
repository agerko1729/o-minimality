module

public import PeriodDeligneCurveSheets

@[expose] public section

/-! # Testing the intrinsic filtrations on every smooth curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothComparison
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
theorem test (k:ℕ) (D:Compactification Y) (A:Mark Y) (a:A.Finite)
    (f:Y⟶X) (s:MapsTo (along f) A M) :
    (mixed t m k).Maps (D.mixed a k) (pull k (arrow f s)) := by
  have := D.domain
  have := D.regular
  have := D.finite
  have := D.compact
  have := DeligneCurveModels.separated D
  have c := DeligneDimensionOne.smooth Y
  have z := DeligneComponentMaps.integral t m (DeligneComponentCover.large t M)
    (DeligneClosedSupports.finite a) f s (show Types Y from Or.inl c) k
  rw [DeligneCurveComponents.mixed,dite_eq_left c,(DeligneIntegralCurves.intrinsic _ _ _).smooth D,
      Compactification.relative,dite_eq_left a] at z
  exact z

abbrev bag (R:Sheets M) (i:R.I) := pre (R.f i) R.B
abbrev source (k:ℕ) (i:R.I) := (R.D i).mixed (R.total i) k
abbrev target (k:ℕ) := mixed t (R.closed m) k
abbrev op (k:ℕ) (i:R.I) := pull k (projection (R.f i) R.B)
abbrev push (k:ℕ) := pull k (enlarge R.larger)
abbrev split (k:ℕ) : Cohomology (pair R.B) k ≃ₗ[ℂ] (∀i,Cohomology (pair (bag R i)) k) :=
  DeligneClosedCover.split R.ready k

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem projs (k:ℕ) (i:R.I) : DeligneMixedProduct.project (split R k) i=op R k i :=
  LinearMap.ext fun x => DeligneClosedCover.apply R.ready k x i
theorem maps (k:ℕ) (i:R.I) : (target t m R k).Maps (source R k i) (op R k i) :=
  test t (R.closed m) k (R.D i) (bag R i) (R.total i) (R.f i) (fun _ h => h)
theorem forgets (k:ℕ) : (target t m R k).Maps (mixed t m k) (push R k) := by
  have h:=DeligneCurves.maps t (R.closed m) t m (𝟙 X) (DeligneExceptionalMaps.same R.larger) k
  rw [show arrow (𝟙 X) (DeligneExceptionalMaps.same R.larger)=enlarge R.larger by
    apply Cycles.Transport.pair_ext;ext x;exact Category.comp_id x] at h
  exact h
omit [CompactSpace X.left] in
include m in
theorem onto (k:ℕ) : Surjective (push R (k+1)) := by
  have := DeligneModification.hausdorff X
  exact DeligneFiniteExtras.surjective R.larger m.closed R.extra k

end SharpPeriods.DeligneSmoothComparison


end

/-! ## Uniqueness relative to any comparison respecting smooth logarithmic integrals -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothComparison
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
def product (k:ℕ) := DeligneMixedProduct.mixed (split R k) ((R.closed m).full k)
  (source R k) (DeligneClosedCover.integralSteps R.ready k)
omit [IsSeparated X.hom] in
theorem forced (k:ℕ) (Q:DeligneCanonical.Mixed R.B k)
    (a:∀i,Q.Maps (source R k i) (op R k i)) : Q=product m R k := by
  apply DeligneMixedProduct.unique
  intro i
  rw [projs]
  exact a i
theorem identifies (k:ℕ) : target t m R k=product m R k :=
  forced m R k _ (maps t m R k)
theorem unique (k:ℕ) (A:DeligneCanonical.Mixed R.B (k+1)) (D:DeligneCanonical.Mixed M (k+1))
    (b:A.Maps D (push R (k+1))) (a:∀i,A.Maps (source R (k+1) i) (op R (k+1) i)) :
    D=mixed t m (k+1) := by
  rw [forced m R _ A a,←identifies t m] at b
  exact DeligneEffective.unique _ _ (onto m R k) b (forgets t m R (k+1))

structure Extends (k:ℕ) (D:DeligneCanonical.Mixed M k) : Prop where
  zero : k=0 → D=DeligneCurveDegrees.trivialStructure (m.full k)
  larger : ∀(B:Mark X) (h:M⊆B), (B \ M).Finite → ∃Q:DeligneCanonical.Mixed B k,Q.Maps D (pull k (enlarge h)) ∧
    ∀(Y:Space) (P:Compactification Y) (N:Mark Y) (n:N.Finite) (f:Y⟶X) (s:MapsTo (along f) N B),
      Q.Maps (P.mixed n k) (pull k (arrow f s))
theorem extends_all (k:ℕ) : Extends m k (mixed t m k) where
  zero z := by subst k;rfl
  larger B h w := by
    have p : Algebraic B := by rw [←union_sdiff_cancel h];exact m.union (DeligneClosedSupports.finite w)
    refine ⟨mixed t p k,?_,fun _ => test t p k⟩
    have z:=DeligneCurves.maps t p t m (𝟙 X) (DeligneExceptionalMaps.same h) k
    rw [show arrow (𝟙 X) (DeligneExceptionalMaps.same h)=enlarge h by
      apply Cycles.Transport.pair_ext;ext x;exact Category.comp_id x] at z
    exact z
theorem any (k:ℕ) (D:DeligneCanonical.Mixed M k) (e:Extends m k D) : D=mixed t m k := by
  cases k with
  | zero => exact e.zero rfl
  | succ k =>
    let Q := DeligneCurveSheets.sheets t m
    obtain ⟨A,a,b⟩ := e.larger _ Q.larger Q.extra
    exact unique t m Q k A D a fun i => b _ (Q.D i) _ (Q.total i) (Q.f i) (fun _ h => h)

end SharpPeriods.DeligneSmoothComparison


end

/-! ## The universal comparison on arbitrary curve pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothComparison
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
structure Claims : Prop where
  canonical : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (M:Mark X) (m:Algebraic M) (k:ℕ) (D:DeligneCanonical.Mixed M k),
    Extends m k D ↔ D=mixed (curves s) m k
  computes : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (t:Curves X) (M:Mark X) (m:Algebraic M) (R:Sheets M) (k:ℕ),
    target t m R k=product m R k ∧ (target t m R k).Maps (mixed t m k) (push R k)
theorem verified : Claims := ⟨fun _ _ _ _ s _ m k D => ⟨any (curves s) m k D,
    fun e => e.symm ▸ extends_all (curves s) m k⟩,fun _ _ _ _ t _ m R k => ⟨identifies t m R k,forgets t m R k⟩⟩
end SharpPeriods.DeligneSmoothComparison
