module

public import PeriodSaitoPreimages.Array

@[expose] public section

/-!
# Hodge symmetry rules out rank jumps in every partial intersection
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

include h in
theorem parallel (n : ℤ) : Parallel (weights' g I H n) := by
  intro x t e
  have p (i : I) : ∀ᶠ y in 𝓝 x,(g i).field y (t y)∈(H i y).W n ↔ (g i).field x (t x)∈(H i x).W n :=
    (h i).parallel n x _ ((g i).germs t e)
  filter_upwards [eventually_all.mpr p] with y q
  exact forall_congr' q

include s h in
theorem weight (n : ℤ) : HodgeFlags.Step D.image (weights' g I H n) := by
  have q (x) : RationalHodge.Rational (P.lattice.carrier x) (weights' g I H n x) :=
    SaitoExact.RationalMap.pull (acts g s I x).rational (M x).full (result I H x).full ((result I H x).rational n)
  obtain ⟨Y,u,_⟩ := (HodgeWeights.correspondence D _ (fun x =>
    (RationalHodge.rational_iff _ _).mp (q x))).mp (parallel g h I n)
  exact (HodgeFlags.criterion _ _).mpr ⟨Y,u⟩

include h in
theorem negative {n : ℤ} (a : n≤ -1) (p : ℤ) : parts g I H n p=weights' g I H n := by
  have u (i) : joint (H i) n p=W (H i) n := by
    funext x
    change (H i x).W n ⊓ (H i x).F p=(H i x).W n
    rw [bot_unique (((H i x).up a).trans_eq ((h i).effective x).negative),bot_inf_eq]
  unfold parts weights'
  simp only [u]

include s h D in
theorem stable (t : ∀n p x,∀ᶠ y in MixedFlags.near x,rank (parts g I H n p) y≤rank (parts g I H n p) x)
    (n p : ℤ) : Constant (parts g I H n p) := by
  have w (k) := MixedFlags.locally_constant _ _ (weight g s h I D k)
  suffices b : ∀j:ℤ,∀l,Constant (parts g I H j l) from b n p
  intro j
  induction j using Int.inductionOn' (b:= -1) with
  | zero => intro l; rw [negative g h I le_rfl];exact w _
  | pred i e _ => intro l; rw [negative g h I (by omega)];exact w _
  | succ i e k =>
    intro u x
    filter_upwards [t (i+1) u x,t (i+1) (i+1+1-u) x,k u x,k (i+1+1-u) x,w i x,w (i+1) x] with y a b c d f l
    have p' := symmetry g s I (i+1) u x
    have q := symmetry g s I (i+1) u y
    rw [add_sub_cancel_right] at p' q
    omega


end SharpPeriods.SaitoPreimages
