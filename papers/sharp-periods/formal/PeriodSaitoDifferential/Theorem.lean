module

public import PeriodSaitoDifferential.Middle

@[expose] public section

/-!
# An exact boundary test for arbitrary differential extensions of the horizontal weight steps
-/

noncomputable section

namespace SharpPeriods.SaitoDifferential

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

variable {r : ℕ} {A : Sq K r} (h : Specializable A) {W : Submodule K (Row K r)}
  {U R : Submodule O (Row K r)}


open BoundaryFiltered (Cut term graded)
variable {l : ℕ} {F : ℤ → Submodule K (Row K r)} (g : BoundaryFiltered.Hodge A F)
  {W' : Fin (l+1) → Submodule K (Row K r)} {U' : Fin (l+1) → Submodule O (Row K r)}

include h in
theorem criterion (P : Submodule O (Row K r)) (c : Cut A P) (a : BoundaryFlag.Flags F W')
    (p : ∀ i,MapsTo (operator A) (W' i) (W' i)) (t : ∀ i,Stable A (U' i) ∧ Localizes (U' i) (W' i)) :
    BoundaryPull.Covered A F W' ↔ ∀ i,Compatible g P (U' i) := by
  constructor
  · intro v i
    exact compatible h g P c (p i) (t i).1 (t i).2 ((BoundaryCompatibility.active_iff h g P c a p).mp v i)
  intro v
  exact (BoundaryEigen.c1 h a).mpr fun b e i => restores h g P c (p i) (t i).1 (t i).2 (v i) e.1

structure Claims : Prop where
  classification : ∀ {r : ℕ} {A : Sq K r} (h : Specializable A) {W : Submodule K (Row K r)}
    {L : Submodule ℂ (Gr A 0)},MapsTo (operator A) W W →
    ((∃! U,Extends W L U) ↔ Between h W L) ∧
    (Between h W L → (∀ U,Extends W L U ↔ U=moduleStep h W L) ∧
      moduleStep h W (L⊓(backward h 0).range)=moduleStep h W L⊓middle A)
  joint : ∀ {r : ℕ} {A : Sq K r} (_ : Specializable A) {W : Submodule K (Row K r)}
    {U : Submodule O (Row K r)},MapsTo (operator A) W W → Stable A U → Localizes U W →
    ∀ {F : ℤ → Submodule K (Row K r)} (g : BoundaryFiltered.Hodge A F) (P : Submodule O (Row K r)),
      Cut A P → BoundaryCompatibility.Active g P W → ∀ a i,
      grade A a (term g P i⊓U)=graded a g P i⊓grade A a U ∧ BoundaryCompatibility.Exact (V A a) (term g P i) U
  test : ∀ {r : ℕ} {A : Sq K r} (_ : Specializable A) {l : ℕ} {F : ℤ → Submodule K (Row K r)}
    (g : BoundaryFiltered.Hodge A F) {W' : Fin (l+1) → Submodule K (Row K r)}
    {U' : Fin (l+1) → Submodule O (Row K r)} (P : Submodule O (Row K r)),Cut A P → BoundaryFlag.Flags F W' →
    (∀ i,MapsTo (operator A) (W' i) (W' i)) → (∀ i,Stable A (U' i) ∧ Localizes (U' i) (W' i)) →
    (BoundaryPull.Covered A F W' ↔ ∀ i,Compatible g P (U' i))

theorem verified : Claims where
  classification h _ _ p := ⟨classify h p,fun b => ⟨fun _ => iff_eq h p b,intermediate h p b⟩⟩
  joint h _ _ p t u _ g P c v a i := ⟨joint h p t u g P c v a i,exact h p t u g P c v a i⟩
  test := @criterion


end SharpPeriods.SaitoDifferential
