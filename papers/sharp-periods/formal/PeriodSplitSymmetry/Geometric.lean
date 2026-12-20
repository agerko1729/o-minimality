module

public import PeriodSplitSymmetry.Forget
public import PeriodIntrinsicFibers

@[expose] public section

/-!
# Algebraic symmetries of pure pairs and arbitrary finite markings
-/

noncomputable section

namespace SharpPeriods.SplitSymmetry

open Function Set CategoryTheory AlgebraicGeometry
open WeightRetractions (Retracts Good Keeps Split)
open DeligneGeometry (Mixed)
open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K}

open Cycles.Transport (pair pair_ext)
open Schemes (Point along Space)
open DeligneTerms (Pure)
open DeligneMarked (Mark)
open RelativeBetti (pull Cohomology)
variable {X Y : Space} {A : Mark X} (n : ℕ)
def absoluteMap (f : X ⟶ X) := DeligneMarked.arrow f (M:=∅) (N:=∅) (by simp)
def NoInvariant (A : Mark X) (f : X ⟶ X) := ∀ v∈(DelignePairWeights.pull A n).range,pull n (absoluteMap f) v=v → v=0
def Symmetry (A : Mark X) := ∃ f : X ⟶ X,(∀x∈A,along f x=x) ∧ NoInvariant n A f

theorem marked [Pure X] (v : A.Finite) (t : Symmetry n A) (k : ℤ) :
    Split (DeligneMarked.mixed v n) ((DeligneMarked.mixed v n).W k) := by
  obtain ⟨f,h,u⟩ := t
  have p : MapsTo (along f) A A := fun x a => by rw [h _ a];exact a
  let g := DeligneMarked.arrow f p
  have b : absolute g=absoluteMap f := pair_ext rfl
  apply two g n ((DeligneMarked.present v).weights n) (DeligneMarked.natural v v f p n) h
  unfold NoFixed;rw [b];exact u

theorem ordinary [Pure X] [Pure Y] (i : Y ⟶ X) [IsClosedImmersion i.left]
    (f : X ⟶ X) (g : Y ⟶ Y) (e : g ≫ i=i ≫ f)
    (s : ∀x∈DelignePairs.mark i,along f x=x) (t : NoInvariant n (DelignePairs.mark i) f) (k : ℤ) :
    Split (DelignePairs.mixed i n) ((DelignePairs.mixed i n).W k) := by
  let a := DelignePairs.arrow i i f g e
  have b : absolute a=absoluteMap f := pair_ext rfl
  apply two a n (DelignePairWeights.computes i n) (DelignePairs.natural i i f g e n) s
  unfold NoFixed;rw [b];exact t


end SharpPeriods.SplitSymmetry
