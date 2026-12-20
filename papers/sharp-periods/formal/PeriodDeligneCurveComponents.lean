module

public import PeriodDeligneCurveDimension

@[expose] public section

/-! # The canonical structures on each reduced component -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveComponents
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open DeligneMarked (Mark arrow)
open DeligneExceptional (pair pre enlarge pull_comp)
open DeligneClosedSupports (Algebraic)
open DeligneDimensionOne (degree Curve)
open DeligneCurveDimension (Types)
open PurePunctured.Compactification (Allowed)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (a:Types X) (m:Algebraic M)
include a m
theorem allowed : Allowed M := by
  rcases a with h | h
  · obtain ⟨Z,rfl⟩ := m
    rw [←DeligneClosedSupports.points]
    exact DeligneCurveConductor.marking X h (DeligneClosedSupports.inclusion Z)
  have := DeligneCurveDimension.finite X h
  exact Or.inl (toFinite _)

variable [CompactSpace X.left]
def mixed (k:ℕ) : DeligneCanonical.Mixed M k :=
  if h:Curve X then DeligneIntegralCurves.mixed h (allowed a m) k else trivialStructure (m.full k)
theorem effective (k:ℕ) : Effective (mixed a m k) := by
  unfold mixed;split
  · exact (DeligneIntegralCurves.intrinsic _ _ _).effective
  exact ⟨rfl,rfl⟩
theorem graded (k:ℕ) : All (mixed a m k) := by
  unfold mixed;split
  · exact (DeligneIntegralCurves.intrinsic _ _ _).graded
  exact DeligneGradedPolarization.immediate _ ⟨rfl,rfl⟩ rfl

theorem zero : mixed a m 0=trivialStructure (m.full 0) := by
  unfold mixed;split
  · unfold DeligneIntegralCurves.mixed DeligneIntegralCurves.value;split <;> rfl
  rfl

omit m [CompactSpace X.left] in
theorem vanish (h:¬Curve X) (k:ℕ) : Subsingleton (DeligneExceptional.Group M (k+1)) := by
  have := DeligneCurveDimension.finite X (a.resolve_left h)
  have := PurePunctured.Compactification.whole (rfl: (univ:Mark X)=univ) (k+1)
  exact (DeligneExceptional.onto (toFinite (univ:Mark X)) (subset_univ M) (Nat.succ_pos k)).subsingleton

end SharpPeriods.DeligneCurveComponents


end

/-! ## Functoriality and the kernel of forgetting extra points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveComponents
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open DeligneMarked (Mark arrow)
open DeligneExceptional (pair pre enlarge pull_comp)
open DeligneClosedSupports (Algebraic)
open DeligneDimensionOne (degree Curve)
open DeligneCurveDimension (Types)
open PurePunctured.Compactification (Allowed)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (a:Types X) (m:Algebraic M)
variable [CompactSpace X.left]
    [AlgebraicGeometry.IsIntegral Y.left] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] [CompactSpace Y.left]
    (b:Types Y) (n:Algebraic N)
theorem maps (f:Y⟶X) (h:MapsTo (along f) N M) (k:ℕ) :
    (mixed a m k).Maps (mixed b n k) (pull k (arrow f h)) := by
  have r : MapsTo (pull k (arrow f h)) (lattice _ k) (lattice _ k) := fun _ w => integral_pull _ _ w
  cases k with
  | zero => rw [zero,zero];exact DeligneCurveDegrees.simple _ _ _ r
  | succ k =>
    by_cases u : Curve X
    · by_cases v : Curve Y
      · unfold mixed;rw [dite_eq_left u,dite_eq_left v]
        exact DeligneIntegralCurves.natural ..
      have := vanish (M:=N) b v k
      exact DeligneCurveDegrees.null _ r _ _ (fun _ => Subsingleton.elim _ _)
    have := vanish (M:=M) a u k
    exact DeligneCurveDegrees.null _ r _ _ (fun x => by rw [Subsingleton.elim x 0,map_zero])

theorem kernel {E:Mark X} (h:E⊆M) : (pull 1 (enlarge h)).ker≤(mixed a m 1).W 0 := by
  unfold mixed
  by_cases u : Curve X
  · rw [dite_eq_left u]
    unfold DeligneIntegralCurves.mixed
    by_cases w : M.Finite
    · let T := (DeligneIntegralCurves.model u).data
      let L := T.union w
      have p : DeligneModificationTheory.bare T M=DeligneModificationTheory.bare T E ≫ enlarge h := by
        apply Cycles.Transport.pair_ext
        rfl
      rw [DeligneIntegralCurves.finite _ _ w]
      change _≤(L.result 1).W 0
      rw [DeligneModificationTheory.weight,p,pull_comp]
      exact LinearMap.ker_le_ker_comp _ _
    have := PurePunctured.Compactification.whole ((allowed a m).resolve_left w) 1
    exact (Subsingleton.elim _ _).le
  rw [dite_eq_right u];exact le_top
end SharpPeriods.DeligneCurveComponents


end

/-! ## Canonical functorial component structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveComponents
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open DeligneMarked (Mark arrow)
open DeligneExceptional (pair pre enlarge pull_comp)
open DeligneClosedSupports (Algebraic)
open DeligneDimensionOne (degree Curve)
open DeligneCurveDimension (Types)
open PurePunctured.Compactification (Allowed)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (a:Types X) (m:Algebraic M)
structure Claims : Prop where
  graded : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [CompactSpace X.left] (t:Types X) (M:Mark X) (m:Algebraic M) (k:ℕ),
      Effective (mixed t m k) ∧ All (mixed t m k) ∧
      ∀ (E:Mark X) (h:E⊆M),(pull 1 (enlarge h)).ker≤(mixed t m 1).W 0
  natural : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [CompactSpace X.left] [AlgebraicGeometry.IsIntegral Y.left] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [CompactSpace Y.left] (a:Types X) (b:Types Y) (M:Mark X) (N:Mark Y) (m:Algebraic M) (n:Algebraic N)
    (f:Y⟶X) (h:MapsTo (along f) N M) (k:ℕ),
    (mixed a m k).Maps (mixed b n k) (pull k (arrow f h))
theorem verified : Claims := ⟨fun _ _ _ _ _ t _ m _ => ⟨effective _ _ _,graded _ _ _,fun _ => kernel t m⟩,
    fun _ _ _ _ _ _ _ _ _ _ a b _ _ m n => maps a m b n⟩
end SharpPeriods.DeligneCurveComponents
