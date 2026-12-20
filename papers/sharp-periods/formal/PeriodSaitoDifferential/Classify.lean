module

public import PeriodSaitoDifferential.Determine

@[expose] public section

/-!
# Classification of all horizontal differential submodules at a puncture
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


variable (W) (L : Submodule ℂ (Gr A 0))

/-- Values on the exceptional grade are constrained by the two arrows. -/
def Between := (induced A (0+1) W).map (backward h 0)≤L ∧ L≤ induced A 0 W
def moduleStep := generated A (meet (raw h L) W)
def Extends (U : Submodule O (Row K r)) := Stable A U ∧ Localizes U W ∧ grade A 0 U=L

variable {W L}
theorem inside {x : complex (V A 0)} (v : gr A 0 x∈L) : x.val∈raw h L :=
  ⟨⟨x.val,x.prop⟩,v,rfl⟩

variable (p : MapsTo (operator A) W W)
include h p
theorem located : Localizes (moduleStep h W L) W := by
  intro x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := ((properties h).strictWindow 0).full x
    exact ⟨j,generates A _ ⟨(raw_spec h L).1 hj,(W.restrictScalars O).smul_mem _ hx⟩⟩
  rintro ⟨j,hj⟩
  exact divides j (generates_le (horizontal p) inf_le_right hj)

theorem plus_grade (t : Stable A U) (v : Localizes U W) {b : ℚ} (u : 0<b) :
    grade A b U=induced A b W := by
  change grade A b U=grade A b (W.restrictScalars O)
  refine le_antisymm (grade_le (A:=A) b v.le) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact in_grade _ (positive h p t v ⟨nested h u x.prop,hx⟩)

theorem necessary (a : Extends W L U) : Between h W L := by
  have m : L≤grade A 0 (W.restrictScalars O) := a.2.2.ge.trans (grade_le (A:=A) 0 a.2.1.le)
  refine ⟨?_,m⟩
  rw [← a.2.2,← plus_grade h p a.1 a.2.1 (by norm_num : (0:ℚ)<0+1)]
  rintro _ ⟨x,hx,rfl⟩
  exact differentiate h 0 a.1 hx

theorem constructs (b : Between h W L) : Extends W L (moduleStep h W L) := by
  have q := located h (L:=L) p
  refine ⟨stable _ _,q,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,v,hv,e⟩ := expand (x:=x.val) hx
    let y : complex (V A 0) := ⟨u,(raw_spec h L).2.1 hu.1⟩
    have a : v∈V A (0+1) := reverse h 0 le_rfl (by
      rw [show derivation A v=x.val-u by rw [← e,add_sub_cancel_left]]
      exact (V A 0).sub_mem x.prop y.prop)
    let z : complex (V A (0+1)) := ⟨v,a⟩
    have j : gr A 0 y + backward h 0 (gr A (0+1) z)=gr A 0 x := by
      rw [backward_apply,← map_add]
      exact congrArg _ (Subtype.ext e)
    rw [← j]
    exact L.add_mem ((raw_spec h L).2.2.le (in_grade 0 hu.1)) (b.1 ⟨_,⟨z,q.le hv,rfl⟩,rfl⟩)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := b.2 hx
  exact in_grade _ (generates A _ ⟨inside h hx,hy⟩)

theorem iff_eq (b : Between h W L) : Extends W L U ↔ U=moduleStep h W L := by
  have v := constructs h p b
  refine ⟨fun t => le_antisymm ?_ ?_,fun e => e.symm ▸ v⟩
  · exact determines h p v.1 v.2.1 t.1 t.2.1.le (t.2.2.trans v.2.2.symm).le
  exact determines h p t.1 t.2.1 v.1 v.2.1.le (v.2.2.trans t.2.2.symm).le

theorem classify : (∃! U,Extends W L U) ↔ Between h W L :=
  ⟨fun a => necessary h p a.exists.choose_spec,
    fun b => ⟨_,constructs h p b,fun _ => (iff_eq h p b).mp⟩⟩


end SharpPeriods.SaitoDifferential
