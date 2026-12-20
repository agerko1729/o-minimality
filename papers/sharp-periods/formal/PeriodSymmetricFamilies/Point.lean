module

public import PeriodSymmetricFamilies.Transplant

@[expose] public section

/-!
# Symmetries of a single fiber force rational splitting in degree one
-/

noncomputable section

namespace SharpPeriods.SymmetricFamilies

open Set Function AlgebraicGeometry CategoryTheory
open Schemes (Space affine principal Away)
open GeometricStrata RelativeBetti.Geometric
open DeligneFamilyMap (Family)
open DeligneMarkedModel (Eligible mixed structureOn)
open WeightRetractions (Split)
open DeligneSubquotient (Has Both)
open IntrinsicFibers (start length)
open scoped Classical AlgebraicGeometry Schemes Topology
set_option autoImplicit false
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  (A : Family K)


open DeligneProfiles (Top)
def Covers := ∀x,((A.mark x).Subsingleton ∨ Subsingleton (PureCup.V (Top (A.top x)) 1)) ∨
  SplitSymmetry.Symmetry (X:=A.top x) 1 (A.mark x)

theorem simple {X : Space} [DeligneTerms.Pure X] {B : DeligneMarked.Mark X} (t : B.Finite)
    (s : B.Subsingleton ∨ Subsingleton (PureCup.V (Top X) 1)) (k : ℤ) :
    (DeligneMarked.mixed t 1).W k=⊥ ∨ (DeligneMarked.mixed t 1).W k=⊤ := by
  by_cases h : k=0
  · subst k
    have e : (DeligneMarked.mixed t 1).W 0=(DeligneRelativeCup.strip (X:=Top X) B 1).ker := DeligneProfiles.kernel X t 1
    rw [e]
    exact DeligneProjectiveCurves.either s
  have b := congrFun ((DeligneMarked.present t).weights 1) k
  change (DeligneMarked.mixed t 1).W k=_ at b
  simp only [DelignePairWeights.W,Nat.cast_one,sub_self,ite_eq_right h] at b
  split_ifs at b with g
  · exact Or.inr b
  exact Or.inl b

omit [Algebra.FiniteType ℂ K] in
theorem geometric [Eligible A] (h : Covers A) : SplitAt A 1 (mixed A 1) := by
  intro x k
  have t := Eligible.finite (A:=A) x
  rcases h x with e | e
  · rcases simple t e k with v | v
    · exact v.symm ▸ WeightRetractions.split_bot (mixed A 1 x)
    exact v.symm ▸ WeightRetractions.split_top (mixed A 1 x)
  exact SplitSymmetry.marked 1 t e k


end SharpPeriods.SymmetricFamilies
