module

public import PeriodSaitoPreimages.Balance

@[expose] public section

/-!
# Partial intersections of any finite array of horizontal comparisons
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

abbrev arrow (x : Point S) := MixedProducts.collect (fun i : I => (g i).field x)
abbrev result (H : ∀i,Structure (R i)) (x : Point S) := MixedProducts.mixed (fun i : I => H i x)
include s in
theorem acts (x : Point S) : (M x).Maps (result I H x) (arrow g I x) :=
  MixedProducts.out _ (fun i : I => s i x)

def test (X : ∀i,Flag (R i)) : Flag P := fun x => (MixedProducts.layers (fun i : I => X i x)).comap (arrow g I x)
abbrev weights' (H : ∀i,Structure (R i)) (k : ℤ) := test g I (fun i => W (H i) k)
abbrev parts (H : ∀i,Structure (R i)) (k p : ℤ) := test g I (fun i => joint (H i) k p)

theorem mem (X : ∀i,Flag (R i)) (x : Point S) (v : V P x) :
    v∈test g I X x ↔ ∀i∈I,(g i).field x v∈X i x :=
  ⟨fun e i t => e ⟨i,t⟩,fun e i => e i i.prop⟩

theorem insert_test (X : ∀i,Flag (R i)) (i : κ) :
    test g (insert i I) X=source (g i) (test g I X) (X i) := by
  funext x
  ext v
  change v∈test g (insert i I) X x ↔ v∈test g I X x ∧ (g i).field x v∈X i x
  rw [mem,mem]
  simp only [Finset.forall_mem_insert,and_comm]

theorem identify (H : ∀i,Structure (R i)) (n p : ℤ) (x : Point S) :
    parts g I H n p x=((result I H x).W n⊓(result I H x).F p).comap (arrow g I x) := by
  exact congrArg (Submodule.comap _) (MixedProducts.meet (fun i : I => (H i x).W n) (fun i => (H i x).F p))

include s in
theorem symmetry (n p : ℤ) (x : Point S) :
    rank (parts g I H n p) x+rank (parts g I H n (n+1-p)) x+rank (weights' g I H (n-1)) x=
    rank (parts g I H (n-1) p) x+rank (parts g I H (n-1) (n+1-p)) x+rank (weights' g I H n) x := by
  let _ := MixedFlags.finite P x
  let _ (i : I) := MixedFlags.finite (R i) x
  have w := balance (acts g s I x) n p
  simp only [←identify] at w
  change (rank (parts g I H n p) x:ℤ)+rank (parts g I H n (n+1-p)) x+rank (weights' g I H (n-1)) x=
    (rank (parts g I H (n-1) p) x:ℤ)+rank (parts g I H (n-1) (n+1-p)) x+rank (weights' g I H n) x at w
  omega


end SharpPeriods.SaitoPreimages
