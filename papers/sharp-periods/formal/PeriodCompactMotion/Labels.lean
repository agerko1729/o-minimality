module

public import PeriodCompactMotion.Points
public import PeriodBettiModel.Transport

@[expose] public section

/-!
# Families mapped to a fixed space with a finite moving marking
-/

noncomputable section

namespace SharpPeriods.CompactMotion

open Set Filter CategoryTheory
open Cycles.Chains Cycles.Transport RelativeBetti PureCup PureDisk
open RelativePotential (RepresentsForm Potential)
open scoped Classical Topology
set_option autoImplicit false
variable {X Y : TopCat.{0}} {M : Set X} {N : Set Y}
open DeligneRational (dual)
open DelignePairWeights (forget)
open Function (Injective Surjective)
open unitInterval
variable {S A : Type} [TopologicalSpace S] [TopologicalSpace A] {G : Family S A}
  [T2Space X] {n : ℕ}


structure Marking (G : Family S A) (X : TopCat.{0}) (n : ℕ) where
  coord : C(A,X)
  mark : Fin n → C(S,X)
  distinct : ∀ s,Injective (fun j => mark j s)
  boundary : ∀ s z,z∈G.bundle.locus s → z∈G.bundle.boundary s → ∃ j,mark j s=coord z

namespace Marking
variable (L : Marking G X n) (x : S)

def marked := range (fun j => L.mark j x)
omit [T2Space X] in
theorem finite : (L.marked x).Finite := finite_range _

def map : G.bundle.fiber x ⟶ pair (L.marked x) :=
  DeligneExcision.move ⟨fun y => L.coord y.val,L.coord.continuous.comp continuous_subtype_val⟩
    (fun y hy => L.boundary x _ y.property hy)
def fiber := (G.iso x).hom ≫ L.map x

def value : (Fin n → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun p y := ∑ j,if y=L.mark j x then p j else 0
  map_add' p q := by
    funext y;simp only [Pi.add_apply,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp
  map_smul' c p := by
    funext y;simp only [Pi.smul_apply,Finset.smul_sum,RingHom.id_apply]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp

omit [T2Space X] in
theorem at_mark (p : Fin n → ℂ) (j : Fin n) : L.value x p (L.mark j x)=p j := by
  change (∑ i,if L.mark j x=L.mark i x then p i else 0)=_
  simp [(L.distinct x).eq_iff]

def label := (endpoint (L.finite x)).comp (L.value x)
def shift := (RelativeBetti.pull 1 (L.fiber x)).comp (L.label x)

theorem label_range : (L.label x).range=(DelignePairWeights.pull (L.marked x) 1).ker := by
  rw [kernel (L.finite x)]
  refine le_antisymm (fun _ ⟨v,t⟩ => ⟨_,t⟩) ?_
  rintro _ ⟨p,rfl⟩
  refine ⟨fun j => p (L.mark j x),change_equal (L.finite x) ?_⟩
  rintro _ ⟨j,rfl⟩
  exact L.at_mark _ _ _

def period (f : Raw X 1) (u : diff f=0) := RelativeBetti.pull 1 (L.fiber x) (cls (points (L.finite x) u))

end Marking


end SharpPeriods.CompactMotion
