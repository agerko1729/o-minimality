module

public import PeriodReducible.Members
public import PeriodReducible.Unions
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public section

/-!
# Decomposing the two members of a projective pair independently
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K))

/-- The marked copy of a closed set is optional. -/
def layers (b : Bool) (U : Set X) : Set (Fin 2 × X) :=
  {z | (z.1 = 0 ∨ b = true) ∧ z.2 ∈ U}

variable (V : Member X)

theorem nested : Set.range (V.f 1) ⊆ Set.range (V.f 0) := by
  rintro _ ⟨w,rfl⟩
  exact ⟨V.mark w,congrArg (fun g : V.Y 1 ⟶ X => g w) V.commutes⟩

theorem separate_union :
    layers false (Set.range (V.f 0)) ∪ layers true (Set.range (V.f 1)) = V.set := by
  ext ⟨i,w⟩
  change ((_ ∨ _) ∧ _ ∨ (_ ∨ _) ∧ _) ↔ w ∈ Set.range (V.f i)
  by_cases h : i = 0
  · subst i
    exact ⟨fun q => q.elim And.right (fun r => nested V r.2),fun q => Or.inl ⟨Or.inl rfl,q⟩⟩
  · have h' : i = 1 := by omega
    subst i
    refine ⟨?_,fun q => Or.inr ⟨Or.inr rfl,q⟩⟩
    rintro (⟨(h₁ | h₂),_⟩ | ⟨_,q⟩)
    · exact (h h₁).elim
    · cases h₂
    · exact q

theorem separate_inter :
    layers false (Set.range (V.f 0)) ∩ layers true (Set.range (V.f 1)) =
      layers false (Set.range (V.f 1)) := by
  ext x
  exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,nested V h.2⟩,Or.inr rfl,h.2⟩⟩

variable {Y : Scheme.{0}} (j : Y ⟶ X) [IsClosedImmersion j]

def diagonal : Member X where
  Y _ := Y
  f _ := j
  closed _ := inferInstance
  mark := 𝟙 _
  commutes := Category.id_comp _

abbrev source (Y : Scheme.{0}) : Fin 2 → Scheme.{0} := Fin.cases Y (fun _ => (∅ : Scheme))

abbrev inclusion (i : Fin 2) : source Y i ⟶ X :=
  Fin.cases (motive := fun t : Fin 2 => source Y t ⟶ X) j (fun _ => (default : (∅ : Scheme) ⟶ Y) ≫ j) i

def bare : Member X where
  Y := source Y
  f := inclusion j
  closed := Fin.cases (inferInstance : IsClosedImmersion j) (fun _ =>
    (inferInstance : IsClosedImmersion ((default : (∅ : Scheme) ⟶ Y) ≫ j)))
  mark := (default : (∅ : Scheme) ⟶ Y)
  commutes := rfl

theorem bare_set : (bare j).set = layers false (Set.range j) := by
  ext ⟨i,x⟩
  by_cases h : i = 0
  · subst i
    exact ⟨fun e => ⟨Or.inl rfl,e⟩,And.right⟩
  · have he : i = 1 := by omega
    subst i
    constructor
    · rintro ⟨y,_⟩
      exact isEmptyElim (show (∅ : Scheme) from y)
    · rintro ⟨(e|e),_⟩
      · exact (h e).elim
      · cases e

theorem bare_smooth [AlgebraicGeometry.Smooth (j ≫ f)] (i : Fin 2) :
    AlgebraicGeometry.Smooth ((bare j).f i ≫ f) := by
  by_cases h : i = 0
  · subst i;exact inferInstanceAs (AlgebraicGeometry.Smooth (j ≫ f))
  · have he : i = 1 := by omega
    subst i
    apply (AlgebraicGeometry.Smooth.iff_forall_exists_isStandardSmooth _).mpr
    exact fun x => isEmptyElim (show (∅ : Scheme) from x)

theorem represent [AlgebraicGeometry.Smooth (j ≫ f)] (b : Bool) :
    ∃ W : Member X, W.set = layers b (Set.range j) ∧ ∀ i, AlgebraicGeometry.Smooth (W.f i ≫ f) := by
  cases b with
  | false => exact ⟨bare j,bare_set j,bare_smooth f j⟩
  | true =>
    refine ⟨diagonal j,?_,fun _ => inferInstanceAs (AlgebraicGeometry.Smooth (j ≫ f))⟩
    ext x
    exact ⟨fun e => ⟨Or.inr rfl,e⟩,And.right⟩

end SharpPeriods.Reducible
