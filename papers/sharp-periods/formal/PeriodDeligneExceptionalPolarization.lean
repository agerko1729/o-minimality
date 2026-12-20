module

public import PeriodDelignePureAbsolute
public import PeriodDeligneGradedPolarization

@[expose] public section

/-! # Restriction computes the entire positive weight in every degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptionalPolarization
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneMarked DeligneExceptional DeligneExceptionalMaps DeligneGradedPolarization
open scoped Schemes
variable {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {T:Model X} {M:Mark X} (L:T.Large M)

include L in
theorem above (k:ℕ) : Injective (pull (k+2) (bare T M)) := by
  let _ := locallyFinite (PureAtlas.structureMap T.Y)
  have : IsSeparated T.Y.hom := T.pure.separated
  have := DeligneModification.hausdorff T.Y
  have := (preimage T.f L.total).to_subtype
  have e : Injective (DelignePairWeights.pull (pre T.f L.B) (k+2)) :=
    (Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset (pre T.f L.B)) k)).1
  have v : Injective ((pull (k+2) (bare T M)).comp (L.push (k+2))) := by
    rw [DeligneExceptionalMaps.factor]
    exact e.comp (L.bijective _).1
  have x : Surjective (L.push (k+2)) := onto L.total L.larger (by omega)
  intro a b h
  obtain ⟨a,rfl⟩ := x a
  obtain ⟨b,rfl⟩ := x b
  rw [v h]

theorem prev (k:ℕ) : (L.result (k+1)).prev (k+1)=(pull (k+1) (bare T M)).ker := by
  unfold Mixed.prev
  rw [DeligneExceptionalMaps.weights,ite_eq_right (by omega),ite_eq_left (by omega)]

theorem constant (k i:ℕ) (hi:0 < i) (d:k+1≠i) : (L.result (k+1)).W i=(L.result (k+1)).prev i := by
  unfold Mixed.prev
  rw [DeligneExceptionalMaps.weights,DeligneExceptionalMaps.weights]
  rcases lt_or_gt_of_ne d with a|a
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]
  have b : (pull (k+1) (bare T M)).ker=⊥ := by
    cases k with
    | zero => omega
    | succ k => exact LinearMap.ker_eq_bot.mpr (above L k)
  rw [b,ite_self,ite_eq_right (by omega),ite_self]

theorem all (p:DelignePureAbsolute.Polarizable T.Y) (k:ℕ) : All (L.result k) := by
  rcases k with _ | k
  · exact immediate _ (L.ready 0) ((DeligneCurveDegrees.step (L.full 0) 0).2.trans (ite_eq_right (by omega)))
  intro i
  by_cases t:k+1=i
  · subst i
    exact highest _ _ (below L (k+1)) (prev L k) (DelignePureAbsolute.ordinary _ p (k+1))
  by_cases n:i=0
  · subst i
    exact neutral _ (L.ready _)
  exact unchanged _ i (constant L k i (by omega) t)

end SharpPeriods.DeligneExceptionalPolarization


end

/-! ## Integral polarizability for marked projective spaces and marked curves of every genus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptionalPolarization
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneMarked DeligneExceptional DeligneExceptionalMaps DeligneGradedPolarization
open scoped Schemes
variable {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {T:Model X} {M:Mark X} (L:T.Large M)

def self (X:Space) [Pure X] : Model X where
  Y := X
  f := 𝟙 X
  E := ∅
  fin := finite_empty
  outside y _ := ⟨y,Category.comp_id y,fun z h => (Category.comp_id z).symm.trans h⟩

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem marked [Pure X] (p:DelignePureAbsolute.Polarizable X) (e:M.Finite) (k:ℕ) :
    All (DeligneMarked.mixed e k) := by
  have : IsSeparated X.hom := Pure.separated (X:=X)
  have := locallyFinite (PureAtlas.structureMap X)
  let A := (self X).union e
  rw [←DeligneExceptionalMaps.smooth A k]
  exact all A p k

open DeligneExamples
structure Claims : Prop where
  modified : ∀ {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {T:Model X} {M:Mark X} (L:T.Large M), DelignePureAbsolute.Polarizable T.Y → ∀k,
    All (L.result k) ∧ Bijective (pull (k+2) (bare T M))
  marked : ∀{X:Space} [Pure X] {M:Mark X},DelignePureAbsolute.Polarizable X → ∀(e:M.Finite) (k:ℕ),
    All (DeligneMarked.mixed e k)
  projective : ∀d {M:Mark (P d)} (e:M.Finite) (k:ℕ),All (DeligneMarked.mixed e k)
  even : ∀g {M:Mark (DeligneExamples.even g)} (e:M.Finite) (k:ℕ),All (DeligneMarked.mixed e k)
  odd : ∀g (h:0<g) {M:Mark (DeligneExamples.odd g h)} (e:M.Finite) (k:ℕ),All (DeligneMarked.mixed e k)
theorem verified : Claims :=
  ⟨fun L p k => ⟨all L p k,above L k,DeligneExceptionalMaps.full L (k+1)⟩,fun p => marked p,
   fun d {_} => marked (DelignePureAbsolute.projective d),fun g {_} => marked (DelignePureAbsolute.first g),
   fun g h {_} => marked (DelignePureAbsolute.second g h)⟩

end SharpPeriods.DeligneExceptionalPolarization
