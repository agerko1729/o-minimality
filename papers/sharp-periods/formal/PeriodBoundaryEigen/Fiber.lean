module

public import PeriodBoundaryEigen.Characters

@[expose] public section

/-!
# Reading meromorphic subspaces and the covered residue
-/

namespace SharpPeriods.BoundaryEigen

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Euler operators intertwine with the character maps
-/

section d16op

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

local notation "C" => (BoundaryPull.Change.apply (cover e) A)
local notation "α" => index e j

open BoundaryCyclic (Root rotate action cst val)
omit [NeZero e] in
theorem speed (u:Root e) : (rotate u).speed=1 := by
  change euler.op (action u t)/action u t=1
  rw [BoundaryCyclic.param,euler.product,show euler.op (cst u)=0 by rw [cst,DiscGerm.scalar,euler_const],
    euler_X,zero_mul,zero_add,div_self]
  exact mul_ne_zero ((map_ne_zero _).mpr (BoundaryCyclic.not_zero u)) nz

theorem rotate_op (u:Root e) (v:Row K r) : E C (move (rotate u) v)=move (rotate u) (E C v) := by
  have he := BoundaryCyclic.move_op (rotate u) C v
  rw [speed,one_smul,←BoundaryPull.Change.compose,BoundaryPull.Change.apply_eq _ _ (BoundaryCyclic.after u)] at he
  exact he

theorem component_op (v:Row K r) : E C (component e j v)=component e j (E C v) := by
  rw [acts,acts,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul,rotate_op]

def normal (e:ℕ) [NeZero e] (A:Sq K r) := (e:ℂ)⁻¹ • E ((cover e).apply A)
theorem lift_op (v:Row K r) : normal e A (lift e j v)=lift e j (nilpart A α v) := by
  have he := BoundaryCyclic.up_step e j A 0 v
  have ha : BoundaryCyclic.label e j 0=α-1 := by rw [BoundaryCyclic.label,zero_add,index,add_sub_cancel_left]
  have hb (x:Row K r) : (connection C).step 0 x=E C x := by
    rw [EulerOp.apply_step,map_zero,zero_smul,sub_zero]
    rfl
  rw [ha,←BoundaryV.cancels,hb] at he
  rw [normal,LinearMap.smul_apply,←IsScalarTower.algebraMap_smul O]
  have hg : (connection C).constants (e:ℚ)⁻¹ = algebraMap ℂ O (e:ℂ)⁻¹ := by
    change constant (((e:ℚ)⁻¹:ℚ):ℂ)=_
    rw [Rat.cast_inv,Rat.cast_natCast];rfl
  rw [hg] at he
  exact he.symm

theorem extract_op (v:Row K r) : nilpart A α (extract e j v)=extract e j (normal e A v) := by
  have hi : Injective (lift (r:=r) e j) := BoundaryCyclic.up_injective e j
  apply hi
  rw [←lift_op,returns,returns,normal,LinearMap.smul_apply,component_op,LinearMap.smul_apply,scales]

end d16op

/-!
## The nilpotent Euler operators of the specialization grades
-/

section d16center

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

local notation "C" => (BoundaryPull.Change.apply (cover e) A)
local notation "α" => index e j

include h
theorem preserves : MapsTo (normal e A) P P := by
  intro x hx
  exact (complex P).smul_mem _ (h.tame.stable hx)
theorem preserves_lower : MapsTo (normal e A) (lower P X) (lower P X) := by
  intro x hx
  exact (complex (lower P X)).smul_mem _ ((connection C).lower_stable h.tame.stable hx)

/-- The covered residue divided by the degree of the cover. -/
def L := induce (normal e A) (preserves e h) (preserves_lower e h)
theorem L_apply (v:complex P) : L e h (center P v)=center P ⟨normal e A v.val,preserves e h v.prop⟩ := rfl

omit h in
theorem raw (g:BoundaryV.Specializable A) (a:ℚ) (v:complex (V A a)) :
    ∃w:complex (V A a),w.val=nilpart A a v.val ∧ N g a (gr A a v)=gr A a w := by
  let w:complex (V A a) := ⟨_,(connection A).step_mem ((BoundaryV.properties g).window a).tame.stable (a-1) v.prop⟩
  exact ⟨w,(BoundaryV.cancels A a _).symm,BoundaryV.normalized_apply _ _ _ v⟩

theorem into_N (x:Gr A α) : L e h (into e j h x)=into e j h (N (spec e h) α x) := by
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  change L e h (into e j h (gr A α v))=into e j h (N (spec e h) α (gr A α v))
  obtain ⟨w,hw,hv⟩ := raw (spec e h) α v
  rw [hv,into_apply,into_apply,L_apply]
  exact congrArg _ (Subtype.ext ((lift_op e j v.val).trans (congrArg (lift e j) hw.symm)))

theorem out_N (x:Central P) : N (spec e h) α (out e j h x)=out e j h (L e h x) := by
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  change N (spec e h) α (out e j h (center P v))=out e j h (L e h (center P v))
  rw [out_apply,L_apply,out_apply]
  obtain ⟨w,hw,hv⟩ := raw (spec e h) α ⟨extract e j v.val,extract_mem _ _ h v.prop⟩
  exact hv.trans (congrArg _ (Subtype.ext (hw.trans (extract_op e j v.val))))

theorem gap (a:ℚ) : (∃j:ℤ,a=index e j) ∨ Subsingleton (Gr A a) := by
  rcases BoundaryV.gap (e:=e) a with eq|eq
  · exact Or.inl ⟨_,eq⟩
  right
  have hv : V A a=higher A a := by
    rw [(BoundaryV.canonical (BoundaryV.descend h)).1,(BoundaryV.canonical (BoundaryV.descend h)).2,
      BoundaryV.Grid.V,BoundaryV.Grid.higher,eq]
  have hz (x:Gr A a) : x=0 := by
    obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
    exact (BoundaryV.killed v).mpr (hv.le v.prop)
  exact ⟨fun x y=>(hz x).trans (hz y).symm⟩

end d16center

/-!
## The logarithmic frame gives an isomorphism on the central fiber
-/

section d16read

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable {U:Sq K r} (hu:IsUnit U)
open BoundaryFlag (Below act)

def frame : complex (domain U) →ₗ[ℂ] Row O r :=
  ((coordinates U hu).symm.toLinearMap.restrictScalars ℂ)
theorem frame_apply (x:complex (domain U)) : x.val ᵥ* U=embed r (frame hu x) := by
  change (x.val ᵥ* U)=embed r ((coordinates U hu).symm (⟨x.val,x.prop⟩:domain U))
  rw [←coordinates_apply U hu,LinearEquiv.apply_symm_apply]

def centralize (r:ℕ) : Row O r →ₗ[ℂ] Row ℂ r where
  toFun := red r
  map_add' := map_add _
  map_smul' a v := by
    rw [←IsScalarTower.algebraMap_smul O,(red r).map_smulₛₗ]
    rfl

def value := (centralize r).comp (frame hu)
theorem zero_iff (v:complex (domain U)) : value hu v=0 ↔ v.val∈lower (domain U) X := by
  change red r (frame hu v)=0 ↔ _
  rw [←reduced,←frame_apply]
  constructor
  · rintro ⟨w,hw,he⟩
    let y := (right U hu).symm w
    refine ⟨y,?_,(right U hu).injective ?_⟩
    · change right U hu y∈standard r
      rwa [LinearEquiv.apply_symm_apply]
    change right U hu (X • y)=right U hu v.val
    rw [←IsScalarTower.algebraMap_smul K,map_smul,LinearEquiv.apply_symm_apply,IsScalarTower.algebraMap_smul]
    exact he
  rintro ⟨x,hx,he⟩
  exact ⟨_,hx,(map_smul (U.vecMulLinear.restrictScalars O) X x).symm.trans (congrArg U.vecMulLinear he)⟩

def evalCentral : Central (domain U) →ₗ[ℂ] Row ℂ r :=
  (Below (complex (domain U)) (complex (lower (domain U) X))).liftQ (value hu) fun v hv=>(zero_iff hu v).mpr hv

theorem bijective : Bijective (evalCentral hu) := by
  constructor
  · rw [←LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    obtain ⟨v,rfl⟩ := (Below _ _).mkQ_surjective x
    exact (BoundaryV.killed v).mpr ((zero_iff hu v).mp hx)
  intro x
  let w:Row O r := fun i=>constant (x i)
  refine ⟨center _ ((coordinates U hu) w),?_⟩
  change red r ((coordinates U hu).symm ((coordinates U hu) w))=x
  rw [LinearEquiv.symm_apply_apply]
  rfl

def read := LinearEquiv.ofBijective (evalCentral hu) (bijective hu)
theorem read_apply (x:complex (domain U)) : read hu (center _ x)=red r (frame hu x) := rfl

end d16read

/-!
## Reading meromorphic subspaces and the covered residue
-/

section d16readings

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable {U:Sq K r} (hu:IsUnit U)
open BoundaryFlag (Below act)

variable (H:Submodule K (Row K r))
theorem interior (x:complex (domain U)) : embed r (frame hu x)∈act (right U hu) H ↔ x.val∈H := by
  rw [←frame_apply,act,Submodule.mem_map_equiv]
  change (right U hu).symm (right U hu x.val)∈H ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem read_mem (x:Central (domain U)) :
    read hu x∈place.limit (act (right U hu) H) ↔ x∈image (domain U) (lower (domain U) X) H := by
  constructor
  · rintro ⟨w,hw,he⟩
    let v : complex (domain U) := (coordinates U hu) w
    have hv : frame hu v=w := (coordinates U hu).symm_apply_apply w
    refine ⟨v,(interior hu H v).mp (hv.symm ▸ hw),(read hu).injective ?_⟩
    change read hu (center _ v)=_
    rwa [read_apply,hv]
  rintro ⟨v,hv,rfl⟩
  exact ⟨frame hu v,(interior hu H v).mpr hv,rfl⟩

theorem read_map : act (read hu) (image (domain U) (lower (domain U) X) H)=place.limit (act (right U hu) H) := by
  ext x
  rw [act,Submodule.mem_map_equiv,←read_mem,LinearEquiv.apply_symm_apply]

variable {B:Sq O r} (h:Nil ((cover e).apply A) (domain U)) (he:Horizontal ((cover e).apply A) (B.map inc) U)
include he
theorem equation (x y:complex (domain U)) (hg:y.val=normal e A x.val) :
    frame hu y=(e:ℂ)⁻¹ • BoundaryLattice.action B (frame hu x) := by
  apply BoundaryLattice.injective r
  rw [←frame_apply,←IsScalarTower.algebraMap_smul O,map_smul,←BoundaryLattice.acts,←frame_apply,hg]
  change U.vecMulLinear ((e:ℂ)⁻¹ • (connection _).op x.val) =
    (algebraMap ℂ O (e:ℂ)⁻¹) • (connection _).op (U.vecMulLinear x.val)
  rw [IsScalarTower.algebraMap_smul,←he.commutes x.val]
  exact map_smul (U.vecMulLinear.restrictScalars ℂ) _ _

theorem read_L (x:Central (domain U)) :
    read hu (L e h x)=(e:ℂ)⁻¹ • (read hu x ᵥ* B.map origin) := by
  obtain ⟨v,rfl⟩ := (Below _ _).mkQ_surjective x
  change read hu (L e h (center _ v))=(e:ℂ)⁻¹ • (read hu (center _ v) ᵥ* B.map origin)
  rw [L_apply,read_apply,read_apply,equation e hu he v _ rfl,←reduces]
  exact map_smul (centralize r) _ _

end d16readings

end
end SharpPeriods.BoundaryEigen
