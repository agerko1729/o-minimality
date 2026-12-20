module

public import PeriodBoundaryFiltered.Theorem

@[expose] public section

/-!
# Joint specialization is equivalent to distributivity of the three filtrations
-/

namespace SharpPeriods.BoundaryCompatibility

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal BoundaryFiltered

set_option autoImplicit false

noncomputable section

/-!
## Joint lifts of Hodge and horizontal subspaces through all normal grades
-/

section d21joint

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r)) (c:Cut A P)
  (W:Submodule K (Row K r)) (w:MapsTo (operator A) W W)

def Joint := ∀(p:ℤ),graded a g P p⊓induced A a W ≤ grade A a (meet (term g P p) W)
def Compatible := ∀(a:ℚ)(p:ℤ),BoundaryEigen.Compatible A a (F p) W
def Active := ∀(a:ℚ)(p:ℤ),grade A a (meet (term g P p) W) = graded a g P p⊓induced A a W

theorem initial (hb:V A a≤P) (p:ℤ) : grade A a (meet (term g P p) W)=induced A a (F p⊓W) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨generic g P p hx.1,hx.2⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨(startFlag g P).base A _ ⟨hb x.prop,hx.1⟩,hx.2⟩,rfl⟩

include h c in
theorem nonnegative (hf:Compatible (A:=A) (F:=F) W) (ha:0≤a) : Joint a g P W := by
  rintro p z ⟨⟨x,hx,rfl⟩,hw⟩
  have hm : gr A a x∈induced A a (F p⊓W) := (hf a p).ge ⟨⟨x,generic g P p hx,rfl⟩,hw⟩
  obtain ⟨y,hy,he⟩ := hm
  have hd := (BoundaryV.represents y x).mp he
  obtain ⟨b,hb,hv⟩ := ((properties h).above a _).mp hd
  have he' : y.val-x.val∈term g P p := (startFlag g P).base A p
    ⟨c.left h (nested h (ha.trans_lt hb) hv),(F p).sub_mem hy.1 (generic g P p hx)⟩
  have hy' : y.val∈term g P p := (sub_add_cancel y.val x.val) ▸ (term g P p).add_mem he' hx
  exact ⟨y,⟨hy',hy.2⟩,he⟩

include h c w in
theorem negative (ha:a<0) (hb:Joint (a+1) g P W) : Joint a g P W := by
  have hs : Stable A (W.restrictScalars O) := regular w
  have hw' := derivative_iso h a hs ha.ne
  have hF := d_graded h a g P ha.le ((c.right h).trans (nested h ha))
  rintro p z ⟨hz,hw⟩
  obtain ⟨x,hx,rfl⟩ := (hF p).ge hz
  obtain ⟨y,hy,he⟩ := hw'.ge hw
  have hl : y=x := (d_iso h a ha.ne).1 he
  subst y
  apply differentiate h a (U:=meet (term g P p) W) (P:=meet (term g P (p+1)) W) (fun v hv=>⟨(startFlag g P).filtered A p hv.1,hs hv.2⟩)
  exact hb _ ⟨hx,hy⟩

include h c w in
theorem active (hf:Compatible (A:=A) (F:=F) W) : Active g P W := by
  have aux (n:ℕ) (b:ℚ) (hb:0≤b+n) : Joint b g P W := by
    induction n generalizing b with
    | zero=>exact nonnegative h b g P c W hf (by simpa using hb)
    | succ n ih=>
      by_cases hl:b<0
      · exact negative h b g P c W w hl (ih (b+1) (by push_cast at hb;linarith))
      exact nonnegative h b g P c W hf (le_of_not_gt hl)
  intro b p
  obtain ⟨n,hn⟩ := exists_nat_gt (-b)
  refine le_antisymm ?_ (aux n b (by linarith) p)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩

include h c in
theorem from_active (hf:Active g P W) (ha:0<a) (p:ℤ) : BoundaryEigen.Compatible A a (F p) W := by
  have hb := (nested h ha).trans (c.left h)
  rw [BoundaryEigen.Compatible,←initial a g P W hb,←logarithmic a g P hb,hf]

end d21joint

/-!
## Joint specialization is equivalent to distributivity of the three filtrations
-/

section d21sums

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r)) (c:Cut A P)
  (W:Submodule K (Row K r)) (w:MapsTo (operator A) W W)

def Triple {R M:Type} [Ring R] [AddCommGroup M] [Module R M] (V F W:Submodule R M) :=
  V⊓(F⊔W)≤(V⊓F)⊔(V⊓W)

variable (L U:Submodule O (Row K r))

include h in
theorem divide (hf:∀b,grade A b L ⊓ grade A b U≤grade A b (L⊓U)) : Triple (V A a) L U := by
  rintro x ⟨hx,hh⟩
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨b,hb⟩ := (properties h).exhaustive v
  let K := fun Q:Submodule O (Row K r)=>
    (∃v∈Q⊓L,∃w∈Q⊓U,v+w=x) → x∈(V A a⊓L)⊔(V A a⊓U)
  have start : K (V A a) := Submodule.mem_sup.mpr
  have step (d:ℚ) (hd:d<a) (ih:K (higher A d)) : K (V A d) := by
    rintro ⟨y,⟨hy,hy'⟩,z,⟨hz,hz'⟩,ht⟩
    let y' : complex (V A d) := ⟨y,hy⟩
    let z' : complex (V A d) := ⟨-z,(V A d).neg_mem hz⟩
    have he' : gr A d y'=gr A d z' := (BoundaryV.represents y' z').mpr (by
      change y-(-z)∈higher A d;rw [sub_neg_eq_add,ht];exact nested h hd hx)
    obtain ⟨q,hq,hr⟩ := hf d ⟨in_grade d (x:=y') hy',he'.symm ▸ in_grade d (x:=z') (U.neg_mem hz')⟩
    refine ih ⟨y-q.val,⟨(BoundaryV.represents y' q).mp hr.symm,L.sub_mem hy' hq.1⟩,
      q.val+z,⟨?_,U.add_mem hq.2 hz'⟩,?_⟩
    · rw [←sub_neg_eq_add]
      exact (BoundaryV.represents q z').mp (hr.trans he')
    rw [←add_assoc,sub_add_cancel,ht]
  have hm : v∈V A (min b a) := (properties h).decreasing (min_le_left _ _) hb
  have hn : w∈V A (min b a) := by
    rw [show w=x-v by rw [←he,add_sub_cancel_left]]
    exact (V A _).sub_mem ((properties h).decreasing (min_le_right _ _) hx) hm
  exact BoundaryMinimal.descend h (U:=K) (min_le_right b a) start (fun d _=>step d) ⟨v,⟨hm,hv⟩,w,⟨hn,hw⟩,he⟩

include h in
theorem lift (hf:Triple (higher A a) L U) : grade A a (L⊓U)=grade A a L⊓grade A a U := by
  refine le_antisymm (le_inf (grade_le _ inf_le_left) (grade_le _ inf_le_right)) ?_
  rintro z ⟨⟨v,hv,rfl⟩,⟨w,hw,he⟩⟩
  have hh : v.val-w.val∈higher A a := (BoundaryV.represents v w).mp he.symm
  obtain ⟨l,hl,u,hu,hr⟩ := Submodule.mem_sup.mp (hf ⟨hh,(L⊔U).sub_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hw)⟩)
  have he' : v.val-l=w.val+u := by
    rw [←sub_add_cancel v.val w.val,←hr]
    abel
  let x:complex (V A a) := ⟨v.val-l,(V A a).sub_mem v.prop ((ordered h a).2 hl.1)⟩
  have hx : v.val-l∈U := by rw [he'];exact U.add_mem hw hu.2
  refine ⟨x,⟨L.sub_mem hv hl.2,hx⟩,?_⟩
  exact ((BoundaryV.represents v x).mpr (show v.val-(v.val-l)∈higher A a by rw [sub_sub_cancel];exact hl.1)).symm

include h in
theorem detects : (∀a,grade A a (L⊓U)=grade A a L⊓grade A a U) ↔ ∀a,Triple (V A a) L U := by
  refine ⟨fun hh b=>divide h b L U (fun d=>(hh d).ge),fun ht b=>lift h b L U ?_⟩
  obtain ⟨e,_,he⟩ := (properties h).discrete
  rw [(he b).2]
  exact ht _

end d21sums

end
end SharpPeriods.BoundaryCompatibility
