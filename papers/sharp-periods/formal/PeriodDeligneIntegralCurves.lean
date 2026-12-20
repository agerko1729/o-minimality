module

public import PeriodDeligneCurveModels

@[expose] public section

/-! # Allowing a closed marking of the entire curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralCurves
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
open DeligneCurveModels (Model)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open PurePunctured.Compactification (whole)
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
variable [CompactSpace X.left] (T:Model X) (s:Allowed M)
omit [IsSeparated X.hom] in
include s in
theorem full (k:ℕ) : Hodge.Full (lattice (pair M) k) := by
  rcases s with e|rfl
  · have := DeligneExceptional.finite e k
    exact RelativeBetti.full _ _
  have w : range (along (𝟙 X))=univ := eq_univ_of_forall (fun x => ⟨x,Category.comp_id x⟩)
  have a := IntegralChains.finite_closed (𝟙 X) k
  rw [w] at a
  exact RelativeBetti.full _ _

def value (k:ℕ) : DeligneCanonical.Mixed M k :=
  if m:M.Finite then (T.data.union m).result k else trivialStructure (full s k)

theorem finite (e:M.Finite) (k:ℕ) : value T s k=(T.data.union e).result k := dite_eq_left e

theorem effective (k:ℕ) : Effective (value T s k) := by
  unfold value
  split
  · exact (T.data.union _).ready k
  exact ⟨rfl,rfl⟩
theorem graded (k:ℕ) : All (value T s k) := by
  by_cases e:M.Finite
  · rw [finite _ _ e];exact (T.data.union _).graded k
  apply DeligneGradedPolarization.immediate _ (effective _ _ _)
  unfold value;rw [dite_eq_right e];rfl
theorem independent (D:Model X) (k:ℕ) : value T s k=value D s k := by
  unfold value;split
  · exact DeligneCurveModels.independent _ _ k
  rfl
theorem agrees (D:Compactification X) (k:ℕ) : value T s k=D.relative s k := by
  unfold value Compactification.relative;split
  · exact DeligneCurveModels.agrees _ D k
  rfl

variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (P:Model Y) (t:Allowed N) (f:Y⟶X) (v:MapsTo (along f) N M)
theorem maps (k:ℕ) : (value T s k).Maps (value P t k) (pull k (arrow f v)) := by
  have b : MapsTo (pull k (arrow f v)) (lattice _ k) (lattice _ k) :=
    fun _ w => integral_pull _ _ w
  by_cases m:M.Finite
  · by_cases n:N.Finite
    · rw [finite T s m,finite P t n]
      exact DeligneCurveModels.natural _ _ f v k
    have := whole (t.resolve_left n) k
    exact DeligneCurveDegrees.null _ b _ _ (fun _ => Subsingleton.elim _ _)
  have := whole (s.resolve_left m) k
  exact DeligneCurveDegrees.null _ b _ _ (fun x => by rw [Subsingleton.elim x 0,map_zero])
end SharpPeriods.DeligneIntegralCurves


end

/-! ## The intrinsic Betti filtrations of a separated integral curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralCurves
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
open DeligneCurveModels (Model)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open PurePunctured.Compactification (whole)
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
variable [AlgebraicGeometry.IsIntegral X.left] (h:Curve X) (s:Allowed M) (k:ℕ)
abbrev model := DeligneCurveModels.normalization X h
def mixed : DeligneCanonical.Mixed M k :=
  letI:=DeligneCurveConductor.compact X h
  value (model h) s k
structure Intrinsic (S:DeligneCanonical.Mixed M k) : Prop where
  effective : Effective S
  graded : All S
  smooth : ∀D:Compactification X,S=D.relative s k
  modified : letI:=DeligneCurveConductor.compact X h
    ∀T:Model X,S=value T s k

theorem intrinsic : Intrinsic h s k (mixed h s k) := by
  have := DeligneCurveConductor.compact X h
  exact ⟨effective _ _ _,graded _ _ _,fun D => agrees _ _ D _,fun T => independent _ _ T _⟩
def UniqueStructure := ∃!S:DeligneCanonical.Mixed M k,Intrinsic h s k S
theorem exists_unique : UniqueStructure h s k :=
  ⟨mixed h s k,intrinsic h s k,fun _ e => e.modified (model h)⟩

variable {B:Space} (i:B⟶X) [IsClosedImmersion i.left]
abbrev relative := mixed h (DeligneCurveConductor.marking X h i) k
theorem pair : UniqueStructure h (DeligneCurveConductor.marking X h i) k :=
  exists_unique h (DeligneCurveConductor.marking X h i) k

variable [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    (g:Curve Y) (t:Allowed N) (f:Y⟶X) (v:MapsTo (along f) N M)
theorem natural : (mixed h s k).Maps (mixed g t k) (pull k (arrow f v)) := by
  have := DeligneCurveConductor.compact X h
  have := DeligneCurveConductor.compact Y g
  exact maps _ _ _ _ f v k

structure Claims : Prop where
  intrinsic : ∀(X B:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] (h:Curve X) (i:B⟶X) [IsClosedImmersion i.left] (k:ℕ),
    UniqueStructure h (DeligneCurveConductor.marking X h i) k
  natural : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [AlgebraicGeometry.IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    [IsSeparated Y.hom] (h:Curve X) (g:Curve Y) (M:Mark X) (N:Mark Y) (s:Allowed M)
    (t:Allowed N) (f:Y⟶X) (v:MapsTo (along f) N M) (k:ℕ),
      (mixed h s k).Maps (mixed g t k) (pull k (arrow f v))

theorem verified : Claims := ⟨fun _ _ _ _ _ h i _ k => pair h k i,
    fun _ _ _ _ _ _ _ _ h g _ _ s t f v k => natural h s k g t f v⟩
end SharpPeriods.DeligneIntegralCurves
