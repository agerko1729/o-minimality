module

public import PeriodDeligneCurveGluing

@[expose] public section

/-! # Restriction to every integral test curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComponentMaps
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

open DeligneCurveGluing (part whole push result project projects)
open DeligneExceptional (pull_comp)
variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {B:Mark Y} (u:Curves Y) (b:Algebraic B) (P:Large B)
variable (f:Y⟶X) (h:MapsTo (along f) B M)
theorem restricts [AlgebraicGeometry.IsIntegral Y.left] (c:Types Y) (d:MapsTo (along f) B S.B) (k:ℕ) :
    (whole t m S k).Maps (DeligneCurveComponents.mixed c b k) (pull k (arrow f d)) := by
  obtain ⟨i,g,q⟩ := DeligneIrreducibleComponents.factors f
  have w : MapsTo (along g) B (pre (enter i) S.B) := fun x hx => by
    change (x≫g)≫enter i∈S.B
    rw [Category.assoc,q];exact d hx
  have e : arrow g w ≫ projection (enter i) S.B=arrow f d := by
    apply Cycles.Transport.pair_ext
    ext x
    change Point Y at x
    change (x≫g)≫enter i=x≫f
    rw [Category.assoc,q]
  rw [←e,pull_comp]
  exact DeligneTransport.comp _ (DeligneCurveGluing.maps t m S k i)
    (DeligneCurveComponents.maps (t i) ((S.closed m).pull (enter i)) c b g w k)

theorem integral [AlgebraicGeometry.IsIntegral Y.left] (c:Types Y) (k:ℕ) :
    (result t m S k).Maps (DeligneCurveComponents.mixed c b k) (pull k (arrow f h)) := by
  cases k with
  | zero =>
    rw [DeligneCurveComponents.zero]
    exact DeligneCurveDegrees.simple _ _ _ (fun _ z => integral_pull _ _ z)
  | succ k =>
    have d : MapsTo (along f) B S.B := fun _ z => S.larger (h z)
    have b' := restricts t m S b f c d (k+1)
    have eqn : arrow f d=arrow f h ≫ enlarge S.larger := by apply Cycles.Transport.pair_ext;rfl
    rw [eqn,pull_comp] at b'
    exact DeligneEffective.lift _ _ (DeligneCurveGluing.onto m S k)
      (projects t m S (k+1)) (fun _ z => RationalHodge.integral _ (integral_pull _ _ z)) b'

theorem agrees [AlgebraicGeometry.IsIntegral X.left] (c:Types X) (k:ℕ) :
    result t m S k=DeligneCurveComponents.mixed c m k :=
  DeligneExceptionalMaps.equal (integral t m S m (𝟙 X) (DeligneExceptionalMaps.same Subset.rfl) c k)

end SharpPeriods.DeligneComponentMaps


end

/-! ## Maps of pairs on arbitrary component enlargements -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComponentMaps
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

open DeligneCurveGluing (part whole push result project projects)
open DeligneExceptional (pull_comp)
variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {B:Mark Y} (u:Curves Y) (b:Algebraic B) (P:Large B)
variable (f:Y⟶X) (h:MapsTo (along f) B M) (d:MapsTo (along f) P.B S.B)
theorem upper (k:ℕ) : (whole t m S k).Maps (whole u b P k) (pull k (arrow f d)) := by
  have r (i:Index Y) :
      (whole t m S k).Maps (part u (P.closed b) i k) ((project P.B k i).comp (pull k (arrow f d))) := by
    have z : MapsTo (along (enter i≫f)) (pre (enter i) P.B) S.B := fun x hx => by
      rw [along_comp,comp_apply];exact d hx
    have a : projection (enter i) P.B ≫ arrow f d=arrow (enter i≫f) z := by
      apply Cycles.Transport.pair_ext
      ext x;exact Category.assoc (show Point (piece i) from x) (enter i) f
    rw [DeligneCurveGluing.project,←pull_comp,a]
    exact restricts t m S ((P.closed b).pull (enter i)) (enter i≫f) (u i) z k
  exact ⟨fun _ z => RationalHodge.integral _ (integral_pull _ _ z),
    fun n x hx => (DeligneCurveGluing.weight u b P k _ n).mpr fun i => (r i).weight n hx,
    fun p x hx => (DeligneCurveGluing.hodge u b P k _ p).mpr fun i => (r i).hodge p hx⟩

include d in
theorem respecting (k:ℕ) : (result t m S k).Maps (result u b P k) (pull k (arrow f h)) := by
  cases k with
  | zero => exact DeligneCurveDegrees.simple _ _ _ (fun _ z => integral_pull _ _ z)
  | succ k =>
    have e : enlarge P.larger ≫ arrow f d=arrow f h ≫ enlarge S.larger := by
      apply Cycles.Transport.pair_ext;rfl
    have z := DeligneTransport.comp _ (upper t m S u b P f d (k+1)) (projects u b P (k+1))
    rw [push,←pull_comp,e,pull_comp] at z
    exact DeligneEffective.lift _ _ (DeligneCurveGluing.onto m S k)
      (projects t m S (k+1)) (fun _ q => RationalHodge.integral _ (integral_pull _ _ q)) z

end SharpPeriods.DeligneComponentMaps


end

/-! ## Independence and functoriality without any compatibility assumption on the extra points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComponentMaps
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

open DeligneCurveGluing (part whole push result project projects)
open DeligneExceptional (pull_comp)
variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {B:Mark Y} (u:Curves Y) (b:Algebraic B) (P:Large B)
open DeligneExceptionalMaps (same equal)
theorem refines (U:Large M) (a:U.B⊆S.B) (k:ℕ) : result t m S k=result t m U k :=
  equal (respecting t m S t m U (𝟙 X) (same Subset.rfl) (same a) k)
theorem maps (f:Y⟶X) (h:MapsTo (along f) B M) (k:ℕ) :
    (result t m S k).Maps (result u b P k) (pull k (arrow f h)) := by
  let L := S.add (P.extra.image (along f))
  have d : MapsTo (along f) P.B L.B := by
    intro x hx
    by_cases r:x∈B
    · exact Or.inl (S.larger (h r))
    exact Or.inr ⟨x,⟨hx,r⟩,rfl⟩
  rw [←refines t m L S subset_union_left k]
  exact respecting t m L u b P f h d k

theorem independent (U:Large M) (k:ℕ) : result t m S k=result t m U k :=
  equal (maps t m S t m U (𝟙 X) (same Subset.rfl) k)
structure Claims : Prop where
  natural : ∀(X Y:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (t:Curves X) (u:Curves Y) (M:Mark X) (B:Mark Y) (m:Algebraic M) (b:Algebraic B)
    (S:Large M) (P:Large B) (f:Y⟶X) (a:MapsTo (along f) B M) (k:ℕ),
    (result t m S k).Maps (result u b P k) (pull k (arrow f a))
  compatibility : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (t:Curves X) (M:Mark X) (m:Algebraic M) (S U:Large M) (k:ℕ),
      result t m S k=result t m U k ∧
      ∀[AlgebraicGeometry.IsIntegral X.left] (c:Types X),result t m S k=DeligneCurveComponents.mixed c m k
theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ t u _ _ m b S P => maps t m S u b P,
    fun _ _ _ _ t _ m S U k => ⟨independent t m S U k,fun c => agrees t m S c k⟩⟩

end SharpPeriods.DeligneComponentMaps
