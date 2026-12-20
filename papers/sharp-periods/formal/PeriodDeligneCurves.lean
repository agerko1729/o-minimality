module

public import PeriodDeligneComponentMaps

@[expose] public section

/-! # Canonical comparison on the relative cohomology of any curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurves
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
variable (t:Curves X) (m:Algebraic M)

open DeligneCurveGluing (part whole push result project projects)
open DeligneCurveDimension (Small curves)
def mixed (k:ℕ) : DeligneCanonical.Mixed M k := result t m (large t M) k
structure Intrinsic (k:ℕ) (Z:DeligneCanonical.Mixed M k) : Prop where
  effective : Effective Z
  graded : All Z
  zero : k=0 → Z.W 0=⊤
  comparison : ∀S:Large M,∃A:DeligneCanonical.Mixed S.B k,A.Maps Z (push S k) ∧
    ∀i,A.Maps (part t (S.closed m) i k) (DeligneCurveGluing.project S.B k i)

theorem independent (S:Large M) (k:ℕ) : mixed t m k=result t m S k :=
  DeligneComponentMaps.independent t m _ S k
theorem intrinsic (k:ℕ) : Intrinsic t m k (mixed t m k) where
  effective := DeligneCurveGluing.ready ..
  graded := DeligneCurveGluing.graded t m (large t M) k
  zero e := by subst k;rfl
  comparison S := by
    rw [independent t m S]
    exact ⟨whole t m S k,projects t m S k,DeligneCurveGluing.maps t m S k⟩

theorem characterizes (k:ℕ) (Z:DeligneCanonical.Mixed M k) (h:Intrinsic t m k Z) :
    Z=mixed t m k := by
  cases k with
  | zero => exact DeligneExceptional.zero_type _ h.effective (h.zero rfl)
  | succ k =>
    let S := large t M
    obtain ⟨A,b,c⟩ := h.comparison S
    have p:A=whole t m S (k+1) := by
      apply DeligneMixedProduct.unique (S.split m (k+1)) ((S.closed m).full (k+1))
        (fun i => part t (S.closed m) i (k+1)) (S.integral m _) A
      intro i
      rw [show DeligneMixedProduct.project (S.split m (k+1)) i=DeligneCurveGluing.project S.B (k+1) i from
        LinearMap.ext fun x => S.evaluate m _ x i]
      exact c i
    rw [p] at b
    exact DeligneEffective.unique _ _ (DeligneCurveGluing.onto m S k) b (projects t m S _)

theorem unique (k:ℕ) : ∃!Z,Intrinsic t m k Z :=
  ⟨mixed t m k,intrinsic t m k,characterizes t m k⟩
theorem integral [AlgebraicGeometry.IsIntegral X.left] (h:Curve X) (k:ℕ) :
    mixed t m k=DeligneIntegralCurves.mixed h (DeligneCurveComponents.allowed (.inl h) m) k := by
  rw [mixed,DeligneComponentMaps.agrees t m _ (show Types X from .inl h),DeligneCurveComponents.mixed,dite_eq_left h]

end SharpPeriods.DeligneCurves


end

/-! ## Unconditional existence and functoriality in Krull dimension at most one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurves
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
variable (t:Curves X) (m:Algebraic M)

open DeligneCurveGluing (part whole push result project projects)
open DeligneCurveDimension (Small curves)
variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {B:Mark Y} (u:Curves Y) (b:Algebraic B) (f:Y⟶X) (p:MapsTo (along f) B M)
theorem maps (k:ℕ) : (mixed t m k).Maps (mixed u b k) (pull k (arrow f p)) :=
  DeligneComponentMaps.maps t m _ u b _ f p k

variable {D E:Space} (s:Small X) (d:Small Y)
    (i:D⟶X) [IsClosedImmersion i.left] (j:E⟶Y) [IsClosedImmersion j.left]
abbrev relative (k:ℕ) := mixed (curves s) (immersion i) k
abbrev Canonical (k:ℕ) := Intrinsic (curves s) (immersion i) k
theorem scheme (k:ℕ) : ∃!Z,Canonical s i k Z := unique _ _ k
theorem natural (a:MapsTo (along f) (range (along j)) (range (along i))) (k:ℕ) :
    (relative s i k).Maps (relative d j k) (pull k (arrow f a)) := maps _ _ _ _ f a k

structure Claims : Prop where
  intrinsic : ∀(X D:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (i:D⟶X) [IsClosedImmersion i.left] (k:ℕ),∃!Z,Canonical s i k Z
  natural : ∀(X Y D E:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (s:Small X) (d:Small Y) (i:D⟶X) [IsClosedImmersion i.left] (j:E⟶Y) [IsClosedImmersion j.left]
    (f:Y⟶X) (a:MapsTo (along f) (range (along j)) (range (along i))) (k:ℕ),
    (relative s i k).Maps (relative d j k) (pull k (arrow f a))
  integral : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [AlgebraicGeometry.IsIntegral X.left] (s:Small X) (h:Curve X) (M:Mark X) (m:Algebraic M) (k:ℕ),
    mixed (curves s) m k=DeligneIntegralCurves.mixed h (DeligneCurveComponents.allowed (.inl h) m) k

theorem verified : Claims := ⟨fun _ _ _ _ _ s i _ => scheme s i,
  fun _ _ _ _ _ _ _ _ _ _ s d i _ j _ f => natural f s d i j,
  fun _ _ _ _ _ s h _ m => integral (curves s) m h⟩

end SharpPeriods.DeligneCurves
