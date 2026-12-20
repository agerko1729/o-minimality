module

public import PeriodBoundaryCompatibility.Theorem
public import PeriodBoundaryDual.Annihilator

@[expose] public section

/-!
# Duality of the connection and its filtered specialization
-/

namespace SharpPeriods.BoundaryDual

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## Duality of the exact boundary freeness criterion
-/

section d22compat

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

variable (H L:Submodule K (Row K r))
include h in
theorem sums (hf:∀b,BoundaryEigen.Compatible A b H L) :
    induced A a (H⊔L)=induced A a H ⊔ induced A a L := by
  have he := BoundaryCompatibility.divide h a (H.restrictScalars O) (L.restrictScalars O) (fun d=>(hf d).ge)
  refine le_antisymm ?_ (sup_le (BoundaryEigen.monotone _ _ le_sup_left) (BoundaryEigen.monotone _ _ le_sup_right))
  rintro _ ⟨x,hx,rfl⟩
  have ht : x.val∈H.restrictScalars O⊔L.restrictScalars O := by rw [←Submodule.restrictScalars_sup];exact hx
  obtain ⟨u,hu,v,hv,hz⟩ := Submodule.mem_sup.mp (he ⟨x.prop,ht⟩)
  let y:complex (V A a) := ⟨u,hu.1⟩
  let z:complex (V A a) := ⟨v,hv.1⟩
  exact Submodule.mem_sup.mpr ⟨gr A a y,⟨y,hu.2,rfl⟩,gr A a z,⟨z,hv.2,rfl⟩,
    (map_add (gr A a) y z).symm.trans (congrArg _ (Subtype.ext hz))⟩

include h in
theorem compatible (hf:∀b,BoundaryEigen.Compatible A b H L) :
    BoundaryEigen.Compatible (dual A) (1-a) (perp H) (perp L) := by
  apply Submodule.map_injective_of_injective (perfect h a).1
  rw [←perp_sup,Submodule.map_inf _ (perfect h a).1,annihilator,annihilator,annihilator,sums h a H L hf,
    Submodule.dualAnnihilator_sup_eq]

variable {l:ℕ} (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r))
def dualF (p:ℤ) := perp (F (1-p))
def dualW (i:Fin (l+1)) := perp (W i.rev)
theorem F_involution : dualF (dualF F)=F := by funext p;rw [dualF,dualF,involution,sub_sub_cancel]
theorem W_involution : dualW (dualW W)=W := by funext i;rw [dualW,dualW,involution,Fin.rev_rev]

theorem flags (hf:BoundaryFlag.Flags F W) : BoundaryFlag.Flags (dualF F) (dualW W) := by
  obtain ⟨ha,hm,⟨p,hp⟩,⟨q,hq⟩,h0,h1⟩ := hf
  refine ⟨fun _ _ he=>reverse (ha (by omega)),fun _ _ he=>reverse (hm (Fin.rev_le_rev.mpr he)),?_,?_,?_,?_⟩
  · exact ⟨1-q,by rw [dualF,sub_sub_cancel,hq,perp_bot]⟩
  · exact ⟨1-p,by rw [dualF,sub_sub_cancel,hp,perp_top]⟩
  · rw [dualW,Fin.rev_zero,h1,perp_top]
  rw [dualW,Fin.rev_last,h0,perp_bot]

include h in
theorem covers (hf:BoundaryFlag.Flags F W) (hc:BoundaryPull.Covered A F W) :
    BoundaryPull.Covered (dual A) (dualF F) (dualW W) := by
  apply (BoundaryEigen.c1 (spec h) (flags F W hf)).mpr
  intro b _ i p
  have he := (BoundaryEigen.all_grades h hf).mp ((BoundaryEigen.c1 h hf).mp hc)
  simpa only [sub_sub_cancel,dualF,dualW] using compatible h (1-b) _ _ (fun d=>he d i.rev (1-p))

include h in
theorem c1 (hf:BoundaryFlag.Flags F W) : BoundaryPull.Covered (dual A) (dualF F) (dualW W) ↔
    BoundaryPull.Covered A F W := by
  refine ⟨fun hg=>?_,covers h F W hf⟩
  simpa only [twice,F_involution,W_involution] using covers (spec h) _ _ (flags F W hf) hg

theorem hodge (hg:BoundaryFiltered.Hodge A F) : BoundaryFiltered.Hodge (dual A) (dualF F) := by
  obtain ⟨ha,⟨p,hp⟩,⟨q,hq⟩,ht⟩ := hg
  refine ⟨fun _ _ he=>reverse (ha (by omega)),⟨1-q,by rw [dualF,sub_sub_cancel,hq,perp_bot]⟩,
    ⟨1-p,by rw [dualF,sub_sub_cancel,hp,perp_top]⟩,fun z=>?_⟩
  rw [dualF,dualF,show 1-z=(1-(z+1))+1 by omega]
  exact lowers (ha (by omega)) (ht _)

end d22compat

/-!
## Duality of the connection and its filtered specialization
-/

section d22cert

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

structure Reflection : Prop where
  left : pairs (V A a)=higher (dual A) (1-a)
  right : pairs (higher A a)=V (dual A) (1-a)
  perfect : Bijective (residue h a)
  evaluates : ∀(x:complex (V A a))(y:complex (V (dual A) (1-a))),∃b:O,
    inc b=t*(y.val ⬝ᵥ x.val) ∧ residue h a (gr _ _ y) (gr _ _ x)=place.residue b
  operator : ∀x y,residue h a (N (spec h) (1-a) y) x= -residue h a y (N h a x)
  flags : ∀L:Submodule K (Row K r),
    (induced (dual A) (1-a) (perp L)).map (residue h a)=(induced A a L).dualAnnihilator

theorem reflection : Reflection h a := by
  refine ⟨left h a,right' h a,perfect h a,?_,adjoint_N h a,annihilator h a⟩
  intro x y
  obtain ⟨b,hb⟩ := paired (ordered h a).1 x.prop ((right' h a).ge y.prop)
  rw [dotProduct_comm] at hb
  exact ⟨b,hb,(congrArg eval hb.symm).trans (eval_inc b)⟩

def Claims := ∀(r:ℕ)(A:Sq K r),
  (Specializable (dual A) ↔ Specializable A) ∧
  (∀(x y:Row K r),euler.op (x ⬝ᵥ y)=operator A x ⬝ᵥ y + x ⬝ᵥ operator (dual A) y) ∧
  (∀(h:Specializable A)(a:ℚ),Reflection h a) ∧
  ∀(l:ℕ)(F:ℤ→Submodule K (Row K r))(W:Fin (l+1)→Submodule K (Row K r)),
    Specializable A → BoundaryFlag.Flags F W →
    BoundaryFlag.Flags (dualF F) (dualW W) ∧
    (BoundaryFiltered.Hodge A F → BoundaryFiltered.Hodge (dual A) (dualF F)) ∧
    (BoundaryPull.Covered (dual A) (dualF F) (dualW W) ↔ BoundaryPull.Covered A F W)
theorem verified : Claims :=
  fun _ A=>⟨spec_iff,connection_rule A,reflection,fun _ F W h hf=>⟨flags F W hf,hodge F,c1 h F W hf⟩⟩

end d22cert

end
end SharpPeriods.BoundaryDual
