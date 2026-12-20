module

public import PeriodDeligneModificationTheory

@[expose] public section

/-! # The mixed theory of a smooth curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveModels
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
theorem separated (D:Compactification X) : IsSeparated X.hom := by
  have : IsProper D.X.hom := PureIntrinsic.proper D.X
  rw [←D.i.w];infer_instance

def theory (D:Compactification X) : Theory X where
  finite := D.finite
  compact := D.compact
  separated := separated D
  structureOn := D.mixed
  effective := D.effective
  graded := D.graded
  zero _ := rfl
  weight m := by
    change (D.degreeOne m).W 0=_
    simpa only [lt_self_iff_false,ite_false,ite_true] using D.W m 0
  enlarges b c p k := by
    have e : enlarge p=arrow (𝟙 X) (DeligneExceptionalMaps.same p) := by
      apply Cycles.Transport.pair_ext
      ext x;exact (Category.comp_id x).symm
    rw [e];exact D.functorial b D c (𝟙 X) (DeligneExceptionalMaps.same p) k

structure Model (X:Space) where
  Y:Space
  f:Y⟶X
  curve : Compactification Y
  [small:IsFinite f.left]
  E:Mark X
  fin:E.Finite
  outside:Unique f E
attribute [instance] Model.small

def Model.data (T:Model X) : DeligneFiniteModification.Model X :=
  ⟨T.Y,T.f,theory T.curve,T.E,T.fin,T.outside⟩

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
   [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
   {T:Model X} {P:Model Y}
theorem natural (L:T.data.Large M) (V:P.data.Large N) (f:Y⟶X)
    (s:MapsTo (along f) N M) (k:ℕ) :
    (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  have : AlgebraicGeometry.IsIntegral P.data.Y.left := P.curve.domain
  have : SmoothOfRelativeDimension 1 P.data.Y.hom := P.curve.regular
  have : Smooth P.data.Y.hom := PureIntrinsic.regular P.data.Y
  refine DeligneModificationTheory.arbitrary L V ?_ f s k
  intro g A B a b w j
  exact P.curve.functorial b T.curve a g w j

theorem independent (L:T.data.Large M) {R:Model X} (U:R.data.Large M) (k:ℕ) :
    L.result k=U.result k :=
  DeligneExceptionalMaps.equal (natural L U (𝟙 X) (DeligneExceptionalMaps.same Subset.rfl) k)
end SharpPeriods.DeligneCurveModels


end

/-! ## An unconditional model on the scheme normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveModels
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
open DeligneCurveNormalization (normalized resolve smooth)
variable (X) [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (h:Curve X)
def normalization : Model X where
  Y := normalized X
  f := resolve X
  curve := letI:=smooth X h;DeligneSmoothCurves.model (normalized X)
  E := (DeligneCurveConductor.exceptional X h).choose
  fin := (DeligneCurveConductor.exceptional X h).choose_spec.1
  outside := (DeligneCurveConductor.exceptional X h).choose_spec.2
end SharpPeriods.DeligneCurveModels


end

/-! ## Compatibility with integration on the original smooth curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveModels
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
   {T:Model X} (L:T.data.Large M) (D:Compactification X)

theorem agrees (k:ℕ) : L.result k=D.mixed L.fin k := by
  have := T.curve.finite
  have v := T.curve.functorial (DeligneExceptional.preimage T.f L.total) D L.total T.f (fun _ h => h) k
  have r := DeligneTransport.common _ (L.bijective k).1 (L.maps k) v
  cases k with
  | zero => rfl
  | succ k =>
    have t := (theory D).enlarges L.fin L.total L.larger (k+1)
    change (D.mixed L.total (k+1)).Maps _ _ at t
    rw [←r] at t
    exact DeligneEffective.unique _ _ (DeligneExceptional.onto L.total L.larger (Nat.succ_pos k))
      (L.projects (k+1)) t

structure Claims : Prop where
  exists_model : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom],Curve X → Nonempty (Model X)
  compares : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (T:Model X) (M:Mark X) (L:T.data.Large M) (k:ℕ),
      (∀D:Compactification X,L.result k=D.mixed L.fin k) ∧
      (∀(P:Model X) (V:P.data.Large M),L.result k=V.result k)
  natural : ∀(X Y:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (T:Model X) (P:Model Y) (M:Mark X) (N:Mark Y) (L:T.data.Large M) (V:P.data.Large N)
    (f:Y⟶X) (s:MapsTo (along f) N M) (k:ℕ),
    (L.result k).Maps (V.result k) (pull k (arrow f s))
theorem verified : Claims :=
  ⟨fun X _ _ _ h => ⟨normalization X h⟩,
   fun _ _ _ _ _ _ L k => ⟨fun D => agrees L D k,fun _ V => independent L V k⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ L V => natural L V⟩
end SharpPeriods.DeligneCurveModels
