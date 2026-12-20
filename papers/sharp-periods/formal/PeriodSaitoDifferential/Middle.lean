module

public import PeriodSaitoDifferential.Lift

@[expose] public section

/-!
# Intersecting with the intermediate differential extension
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


open BoundaryFiltered (term graded Cut startFlag d_graded flag)
open BoundaryCompatibility (Active Exact)

include h in
theorem intersection (s : Stable A U) (t : Stable A R) (u : Localizes U W)
    (q : Nearby.Full X R) : Extends W (grade A 0 U ⊓ grade A 0 R) (U⊓R) := by
  refine ⟨fun _ a => ⟨s a.1,t a.2⟩,fun x => ?_,?_⟩
  · constructor
    · intro a
      obtain ⟨i,hi⟩ := (u x).mp a
      obtain ⟨j,hj⟩ := q (X^i • x)
      exact ⟨j+i,by rw [pow_add,mul_smul];exact ⟨U.smul_mem _ hi,hj⟩⟩
    rintro ⟨i,b,_⟩
    exact (u x).mpr ⟨i,b⟩
  refine le_antisymm (le_inf (grade_le _ inf_le_left) (grade_le _ inf_le_right)) ?_
  rintro _ ⟨⟨x,a,rfl⟩,y,b,e⟩
  have d : x.val-y.val∈R := BoundaryMinimal.positive h t q ((BoundaryV.represents x y).mp e.symm)
  exact in_grade _ ⟨a,(sub_add_cancel x.val y.val) ▸ R.add_mem d b⟩

theorem intermediate (p : MapsTo (operator A) W W) {L : Submodule ℂ (Gr A 0)}
    (b : Between h W L) :
    moduleStep h W (L⊓(backward h 0).range)=moduleStep h W L⊓middle A := by
  obtain ⟨s,u,z⟩ := constructs h p b
  have a := intersection h s (R:=middle A) (stable A _) u (full h)
  rw [z,BoundaryMinimal.vanishing h] at a
  exact ((iff_eq h p (necessary h p a)).mp a).symm

variable {F : ℤ → Submodule K (Row K r)} (g : BoundaryFiltered.Hodge A F) (P : Submodule O (Row K r))
  (c : Cut A P)

def Compatible (U : Submodule O (Row K r)) :=
  ∀ a i, Exact (V A a⊓(flag g P).total) (term g P i) (U⊓(flag g P).total)

variable (p : MapsTo (operator A) W W) (s : Stable A U) (u : Localizes U W)
include h c p s u
theorem compatible (v : Active g P W) : Compatible g P U := by
  intro a i
  apply (BoundaryCompatibility.exact_iff _ _ _).mpr
  exact BoundaryCompatibility.restrict _ _ _ _ (BoundaryCompatibility.included g P i)
    ((BoundaryCompatibility.exact_iff _ _ _).mp (exact h p s u g P c v a i))

theorem restores (v : Compatible g P U) {a : ℚ} (ha : 0<a) (i : ℤ) :
    BoundaryEigen.Compatible A a (F i) W := by
  have t := (nested h ha).trans (c.left h)
  have j (b : ℚ) (e : a≤b) : BoundaryCompatibility.Triple (V A b) (term g P i) U := by
    apply BoundaryCompatibility.restore _ _ _ (flag g P).total _ (BoundaryCompatibility.included g P i) (v _ _)
    rw [BoundaryFiltered.exhaust]
    exact ((properties h).decreasing e).trans (t.trans (generates _ _))
  have l : BoundaryCompatibility.Triple (higher A a) (term g P i) U := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨b,e,m⟩ := ((properties h).above a _).mp hx
    exact sup_le_sup (inf_le_inf_right _ (nested h e)) (inf_le_inf_right _ (nested h e)) (j b e.le ⟨m,hx'⟩)
  have z := BoundaryCompatibility.lift h a (term g P i) U l
  rw [BoundaryEigen.Compatible,← BoundaryCompatibility.initial a g P W t,
    ← BoundaryFiltered.logarithmic a g P t,← plus_grade h p s u ha,← z]
  refine le_antisymm ?_ (grade_le _ (inf_le_inf_left _ u.le))
  rintro _ ⟨x,hx,rfl⟩
  exact in_grade _ ⟨hx.1,positive h p s u ⟨nested h ha x.prop,hx.2⟩⟩


end SharpPeriods.SaitoDifferential
