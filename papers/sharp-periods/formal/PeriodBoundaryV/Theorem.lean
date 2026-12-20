module

public import PeriodBoundaryV.Grades

@[expose] public section

/-!
# Specialization on a convergent meromorphic disc
-/

namespace SharpPeriods.BoundaryV

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Nearby coordinate and derivative arrows
-/

section d15timesf

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

theorem mem_times (U:Submodule O (Row K r)) (x:Row K r) :
    times r x∈lower U X ↔ x∈U := by
  rw [times_eq]
  refine ⟨?_,lower_mem _ _⟩
  rintro ⟨v,hv,he⟩
  change X • v = X • x at he
  exact (Nearby.punctured prime.ne_zero).1 he ▸ hv

include h in
theorem timesV (v:Row K r) : times r v∈V A (a+1) ↔ v∈V A a :=
  by rw [(properties h).shift,mem_times]
include h in
theorem timesHigher (v:Row K r) : times r v∈higher A (a+1) ↔ v∈higher A a :=
  by rw [(properties h).shift',mem_times]

def forward : Gr A a→ₗ[ℂ]Gr A (a+1) :=
  induce (times r) (fun x=>(timesV h a x).mpr) (fun x=>(timesHigher h a x).mpr)

theorem forward_apply (x:complex (V A a)) :
    forward h a (gr A a x)=gr A (a+1) ⟨times r x.val,(timesV h a _).mpr x.prop⟩ := rfl

theorem t_iso : Bijective (forward h a) := by
  constructor
  · rw [←LinearMap.ker_eq_bot]
    apply bot_unique
    rintro x hx
    obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
    change forward h a (gr A a v)=0 at hx
    rw [forward_apply,killed,timesHigher h a] at hx
    exact (killed _).mpr hx
  intro y
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective y
  obtain ⟨x,hx⟩ := (Nearby.punctured prime.ne_zero).2 v.val
  have he := (times_eq x).trans hx
  refine ⟨gr A a ⟨x,(timesV h a x).mp (he.symm ▸ v.prop)⟩,?_⟩
  rw [forward_apply]
  exact congrArg _ (Subtype.ext he)

include h in
theorem dV : MapsTo (derivation A) (V A (a+1)) (V A a) := by
  intro x hx
  apply (timesV h a _).mp
  rw [←Module.End.mul_apply,(commutator A).1]
  exact ((properties h).window _).tame.stable hx
include h in
theorem dHigher : MapsTo (derivation A) (higher A (a+1)) (higher A a) := by
  intro x hx
  apply (timesHigher h a _).mp
  rw [←Module.End.mul_apply,(commutator A).1]
  exact ((properties h).strictWindow _).tame.stable hx

def backward : Gr A (a+1)→ₗ[ℂ]Gr A a := induce (derivation A) (dV h a) (dHigher h a)
theorem backward_apply (x:complex (V A (a+1))) :
    backward h a (gr A (a+1) x)=gr A a ⟨derivation A x.val,dV h a x.prop⟩ := rfl

theorem N_apply (x:complex (V A a)) :
    N h a (gr A a x)=gr A a ⟨E A x.val,((properties h).window a).tame.stable x.prop⟩ -
      ((a-1:ℚ):ℂ) • gr A a x := rfl

end d15timesf

/-!
## The two compositions and differentiation away from the exceptional grade
-/

section d15normal

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

private theorem rearrange {Z:Type} [AddCommGroup Z] (x y z:Z) : x+y=y-(z-x)+z := by abel

set_option maxHeartbeats 1800000 in
theorem d_t (x:Gr A a) :
    backward h a (forward h a x)=N h a x+(a:ℂ) • x := by
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  change backward h a (forward h a (gr A a v))=N h a (gr A a v) + (a:ℂ) • gr A a v
  rw [forward_apply,backward_apply,N_apply,Rat.cast_sub,Rat.cast_one,sub_smul,one_smul]
  let w:complex (V A a) := ⟨E A v.val,((properties h).window a).tame.stable v.prop⟩
  have hp : (⟨derivation A (times r v.val),dV h a ((timesV h a _).mpr v.prop)⟩:complex (V A a))=v+w :=
    Subtype.ext (LinearMap.congr_fun (commutator A).2 _)
  rw [hp,map_add]
  exact rearrange _ _ _

theorem t_d (y:Gr A (a+1)) :
    forward h a (backward h a y)=N h (a+1) y+(a:ℂ) • y := by
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective y
  change forward h a (backward h a (gr A (a+1) v))=N h (a+1) (gr A (a+1) v) + (a:ℂ) • gr A (a+1) v
  rw [backward_apply,forward_apply,N_apply,show ((a+1-1:ℚ):ℂ)=(a:ℂ) by rw [add_sub_cancel_right],sub_add_cancel]
  exact congrArg _ (Subtype.ext (LinearMap.congr_fun (commutator A).1 _))

theorem shifts (x:Gr A a) : N h (a+1) (forward h a x)=forward h a (N h a x) := by
  have he := t_d h a (forward h a x)
  rw [d_t,map_add,map_smul] at he
  exact add_right_cancel he.symm
theorem shifts' (x:Gr A (a+1)) : N h a (backward h a x)=backward h a (N h (a+1) x) := by
  have he := d_t h a (backward h a x)
  rw [t_d,map_add,map_smul] at he
  exact add_right_cancel he.symm

theorem d_iso (ha:a≠0) : Bijective (backward h a) := by
  let _ := dimension h a
  let f := (backward h a).comp (forward h a)
  have he : Injective f := by
    rw [←LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    have hz : N h a x = -(a:ℂ) • x := by
      rw [neg_smul,eq_neg_iff_add_eq_zero,←d_t]
      exact hx
    obtain ⟨m,hm⟩ := nilpotent h a
    have hv (j:ℕ) : (N h a ^ j) x= (-(a:ℂ))^j • x := by
      induction j with
      | zero=>simp
      | succ j ih=>rw [pow_succ',Module.End.mul_apply,ih,map_smul,hz,smul_smul,pow_succ]
    have ht := hv m
    rw [hm,LinearMap.zero_apply] at ht
    exact (smul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero m (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr ha)))
  have hv := (LinearMap.injective_iff_surjective).mp he
  exact ⟨fun x y hxy=>by
    obtain ⟨a',rfl⟩ := (t_iso h a).2 x
    obtain ⟨b',rfl⟩ := (t_iso h a).2 y
    exact congrArg _ (he hxy),fun y=>by
    obtain ⟨x,hx⟩ := hv y
    exact ⟨forward h a x,hx⟩⟩

end d15normal

/-!
## Specialization on a convergent meromorphic disc
-/

section d15cert

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

include h in
theorem functorial (g:Specializable B) {U:Rect K r s} (hu:Horizontal A B U) :
    (V A a).map (U.vecMulLinear.restrictScalars O)=BoundaryCyclic.meet (V B a) U.vecMulLinear.range ∧
    (higher A a).map (U.vecMulLinear.restrictScalars O)=BoundaryCyclic.meet (higher B a) U.vecMulLinear.range :=
  ⟨strict (ico a) ((properties h).window a) ((properties g).window a) hu,
    strict (ioc a) ((properties h).strictWindow a) ((properties g).strictWindow a) hu⟩

structure Result : Prop where
  coherent : Properties A
  unique : ∀e:ℕ,∀[NeZero e],∀G:Grid A e,V A=G.V ∧ higher A=G.higher
  morphisms : ∀(s:ℕ)(B:Sq K s),Specializable B→∀U:Rect K r s,Horizontal A B U →
    (V A a).map (U.vecMulLinear.restrictScalars O)=BoundaryCyclic.meet (V B a) U.vecMulLinear.range ∧
    (higher A a).map (U.vecMulLinear.restrictScalars O)=BoundaryCyclic.meet (higher B a) U.vecMulLinear.range
  dimension : FiniteDimensional ℂ (Gr A a)
  nilpotent : IsNilpotent (N h a)
  unit : Bijective (forward h a) ∧ (a≠0 → Bijective (backward h a))
  coordinate : ∀x,backward h a (forward h a x)=N h a x+(a:ℂ) • x
  derivative : ∀y,forward h a (backward h a y)=N h (a+1) y+(a:ℂ) • y
  filtrations : ∀F H:Submodule K (Row K r),F≤H → MapsTo (operator A) F H →
    MapsTo (N h a) (induced A a F) (induced A a H)

theorem result : Result h a :=
  ⟨properties h,fun _ _=>canonical,fun _ _ g _=>functorial h a g,dimension h a,nilpotent h a,
    ⟨t_iso h a,d_iso h a⟩,d_t h a,t_d h a,fun _ _=>lowers h a⟩

def Claims : Prop := ∀(r:ℕ)(A:Sq K r),
  (Specializable A ↔ Nearby.Regular (connection A)) ∧
  times r * derivation A=E A ∧ derivation A * times r=1+E A ∧
  ∀(h:Specializable A)(a:ℚ),Result h a
theorem verified : Claims := fun _ A=>
  ⟨exists_iff,(commutator A).1,(commutator A).2,result⟩

end d15cert

end
end SharpPeriods.BoundaryV
