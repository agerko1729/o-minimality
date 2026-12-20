module

public import PeriodSaitoPreimages.Lift
public import PeriodSaitoPreimages.Constancy

@[expose] public section

/-!
# Inverse images under a finite family of mixed maps are algebraic of locally constant rank
-/

noncomputable section

namespace SharpPeriods.SaitoPreimages

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open HodgeWeights (Flag)
open MixedFlags (rank sections read Constant Generated)
open KashiwaraNumbers (dim)
open BoundaryProjection (Map)
open DeligneInjection (pre)
open scoped BigOperators AlgebraicGeometry


open DeligneDescentFlags (Maps)
open SaitoPolarizations (Ordinary)
variable {κ : Type} {R : κ → Pair S} {H : ∀i,Structure (R i)} (g : ∀i,Map P (R i))
  (s : ∀i,Maps (g i) M (H i)) (h : ∀i,Ordinary (H i))
  (I : Finset κ) {r : ℤ} (D : PerversePeriods.Realization P r)

include s h in
theorem algebraic : ∀n p,HodgeFlags.Step D.image (parts g I H n p) := by
  induction I using Finset.induction_on with
  | empty =>
    intro n p
    have q : parts g ∅ H n p=weights' g ∅ H n := by
      funext x; ext z
      unfold parts weights'
      simp [mem]
    rw [q];exact weight g s h _ D n
  | insert i J b w =>
    let E := PerversePeriods.canonical (R i) 0
    have e (n p) : parts g (insert i J) H n p=source (g i) (parts g J H n p) (joint (H i) n p) :=
      insert_test g J _ i
    have t (n p x) : ∀ᶠ y in MixedFlags.near x,rank (parts g (insert i J) H n p) y≤rank (parts g (insert i J) H n p) x := by
      rw [e]
      exact upper _ _ _ D E (w n p) ((h i).joint _ E n p) x
    intro n p
    have u := stable g s h _ D t n p
    rw [e] at u ⊢
    exact step _ _ _ D E (w n p) ((h i).joint _ E n p) u

def Claims := ∀ {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P}
  {κ : Type} {R : κ → Pair S} {H : ∀i,Structure (R i)} (g : ∀i,Map P (R i)),
  (∀i,Maps (g i) M (H i)) → (∀i,Ordinary (H i)) → ∀ (I : Finset κ) {r : ℤ} (D : PerversePeriods.Realization P r)
    (n p : ℤ),HodgeFlags.Step D.image (parts g I H n p) ∧ Constant (parts g I H n p)

theorem verified : Claims := fun g s h I _ D n p =>
  let t := algebraic g s h I D n p
  ⟨t,MixedFlags.locally_constant _ _ t⟩


end SharpPeriods.SaitoPreimages
