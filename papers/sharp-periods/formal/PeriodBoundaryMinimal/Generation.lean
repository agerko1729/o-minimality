module

public import PeriodBoundaryMinimal.Support

@[expose] public section

/-!
# The order filtration of the generated filtered module
-/

namespace SharpPeriods.BoundaryMinimal

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## Generation by the ordinary normal derivative
-/

section d19leib

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

theorem leibniz (b:O) (v:Row K r) : derivation A (b • v) = (derivative 0).op b • v + b • derivation A v := by
  change diff A (b • v) = _ • v + b • diff A v
  rw [diff,diff,←IsScalarTower.algebraMap_smul K b,product,smul_add,smul_smul]
  change (t⁻¹ * (t * differential.op (inc b))) • v + t⁻¹ • (inc b • operator A v) = _
  rw [inv_mul_cancel_left₀ nz,differential_inc,IsScalarTower.algebraMap_smul,smul_comm,IsScalarTower.algebraMap_smul]

/-- Add derivatives of a smaller space. Leibniz' rule absorbs the extra terms. -/
def plus (A:Sq K r) (P Q:Submodule O (Row K r)) (hq:Q≤P) : Submodule O (Row K r) where
  carrier := {z | ∃x∈P,∃y∈Q,x+derivation A y=z}
  zero_mem' := ⟨0,P.zero_mem,0,Q.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩
    refine ⟨_,P.add_mem hx hu,_,Q.add_mem hy hv,?_⟩
    rw [map_add,add_add_add_comm]
  smul_mem' := by
    rintro b _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨_,P.sub_mem (P.smul_mem b hx) (P.smul_mem ((derivative 0).op b) (hq hy)),_,Q.smul_mem b hy,?_⟩
    rw [leibniz,smul_add,←add_assoc,sub_add_cancel]

variable {Q:Submodule O (Row K r)} (hq:Q≤P)
theorem plus_left : P≤plus A P Q hq := fun x hx=>⟨x,hx,0,Q.zero_mem,by simp⟩
theorem plus_right : MapsTo (derivation A) Q (plus A P Q hq) := fun y hy=>⟨0,P.zero_mem,y,hy,zero_add _⟩
theorem plus_le {R:Submodule O (Row K r)} (hp:P≤R) (hr:MapsTo (derivation A) Q R) :
    plus A P Q hq≤R := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact R.add_mem (hp hx) (hr hy)

theorem commutes {U:Rect K r s} (hu:Horizontal A B U) :
    Semiconj U.vecMulLinear (derivation A) (derivation B) := by
  intro x
  change U.vecMulLinear (t⁻¹ • operator A x)=t⁻¹ • operator B (U.vecMulLinear x)
  rw [map_smul]
  exact congrArg _ (hu.commutes x)

theorem generate_map {U:Rect K r s} (hu:Horizontal A B U) (P:Submodule O (Row K r)) :
    (generated A P).map (U.vecMulLinear.restrictScalars O) =
    generated B (P.map (U.vecMulLinear.restrictScalars O)) := by
  let f := U.vecMulLinear.restrictScalars O
  have he : Semiconj f (derivation A) (derivation B) := commutes hu
  let Q := generated B (P.map f)
  have hc : Stable A (Q.comap f) := by
    intro x hx
    change f (derivation A x)∈Q
    rw [he]
    exact stable B _ hx
  have hd : Stable B ((generated A P).map f) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,stable A _ hx,he x⟩
  exact le_antisymm (Submodule.map_le_iff_le_comap.mpr (generates_le hc (Submodule.map_le_iff_le_comap.mp (generates B _))))
    (generates_le hd (Submodule.map_mono (generates A _)))

include h in
theorem morphism (g:Specializable B) {U:Rect K r s} (hu:Horizontal A B U) :
    (middle A).map (U.vecMulLinear.restrictScalars O) =
    generated B (BoundaryCyclic.meet (higher B 0) U.vecMulLinear.range) := by
  rw [middle,generate_map hu,(functorial h 0 g hu).2]

end d19leib

/-!
## The order filtration of the generated filtered module
-/

section d19iter

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

structure Seed (r:ℕ) where
  term : ℤ → Submodule O (Row K r)
  anti : Antitone term

namespace Seed
variable (L:Seed r) (A:Sq K r)
theorem smaller (p:ℤ) : L.term (p+1)≤L.term p := L.anti (by omega)
def next : Seed r where
  term p := plus A (L.term p) (L.term (p+1)) (L.smaller p)
  anti _ _ hle := plus_le _ ((L.anti hle).trans (plus_left _))
    (fun _ hx=>plus_right _ (L.anti (add_le_add_left hle 1) hx))

def level : ℕ→Seed r
  | 0 => L
  | n+1 => (level n).next A

theorem stages (p:ℤ) : Monotone (fun n=>(L.level A n).term p) :=
  monotone_nat_of_le_succ fun n=>plus_left ((L.level A n).smaller p)
theorem at_level (p:ℤ) (n:ℕ) : L.term p≤(L.level A n).term p :=
  L.stages A p (Nat.zero_le n)
theorem derivative (p:ℤ) (n:ℕ) :
    MapsTo (derivation A) ((L.level A n).term (p+1)) ((L.level A (n+1)).term p) := plus_right ((L.level A n).smaller p)

theorem level_step (n:ℕ) (p:ℤ) (x:Row K r) : x∈(L.level A (n+1)).term p ↔
    ∃u∈L.term p,∃v∈(L.level A n).term (p+1),u+derivation A v=x := by
  constructor
  · induction n generalizing x with
    | zero => exact id
    | succ n ih =>
      rintro ⟨y,hy,z,hz,rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := ih y hy
      refine ⟨u,hu,v+z, ((L.level A (n+1)).term (p+1)).add_mem (L.stages A _ (Nat.le_succ _) hv) hz,?_⟩
      rw [map_add,add_assoc]
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨u,L.at_level A p n hu,v,hv,rfl⟩

def generated : Seed r where
  term p := ⨆n,(L.level A n).term p
  anti _ _ hle := iSup_mono fun n=>(L.level A n).anti hle

theorem mem (p:ℤ) (x:Row K r) : x∈(L.generated A).term p ↔ ∃n:ℕ,x∈(L.level A n).term p :=
  Submodule.mem_iSup_of_directed _ (L.stages A p).directed_le
theorem base (p:ℤ) : L.term p≤(L.generated A).term p := fun x hx=>(L.mem A p x).mpr ⟨0,hx⟩
theorem step (p:ℤ) (x:Row K r) : x∈(L.generated A).term p ↔
    ∃u∈L.term p,∃v∈(L.generated A).term (p+1),u+derivation A v=x := by
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := (L.mem A p x).mp hx
    obtain ⟨u,hu,v,hv,he⟩ := (L.level_step A n p x).mp (L.stages A p (Nat.le_succ _) hn)
    exact ⟨u,hu,v,(L.mem A _ _).mpr ⟨n,hv⟩,he⟩
  rintro ⟨u,hu,v,hv,he⟩
  obtain ⟨n,hn⟩ := (L.mem A _ _).mp hv
  exact (L.mem A _ _).mpr ⟨n+1,(L.level_step A _ _ _).mpr ⟨u,hu,v,hn,he⟩⟩

theorem filtered (p:ℤ) :
    MapsTo (derivation A) ((L.generated A).term (p+1)) ((L.generated A).term p) :=
  fun y hy=>(L.step A p _).mpr ⟨_,(L.term p).zero_mem,y,hy,zero_add _⟩

theorem least (U:ℤ→Submodule O (Row K r)) (hb:∀p,L.term p≤U p)
    (hd:∀p,MapsTo (derivation A) (U (p+1)) (U p)) (p:ℤ) : (L.generated A).term p≤U p := by
  apply iSup_le
  intro n
  induction n generalizing p with
  | zero=>exact hb p
  | succ n ih=>exact plus_le ((L.level A n).smaller p) (ih p) (fun _ hy=>hd p (ih _ hy))

def total := ⨆p,L.term p
theorem union (x:Row K r) : x∈L.total ↔ ∃p,x∈L.term p :=
  Submodule.mem_iSup_of_directed _ L.anti.directed_le

theorem exhaust : (L.generated A).total=BoundaryMinimal.generated A L.total := by
  apply le_antisymm
  · exact iSup_le (L.least A _ (fun p=>(le_iSup L.term p).trans (generates A L.total))
      (fun _=>stable A _))
  apply generates_le
  · intro x hx
    obtain ⟨p,hp⟩ := ((L.generated A).union x).mp hx
    exact ((L.generated A).union _).mpr ⟨p-1,L.filtered A (p-1) (by rwa [sub_add_cancel])⟩
  exact iSup_mono (L.base A)
end Seed

end d19iter

end
end SharpPeriods.BoundaryMinimal
