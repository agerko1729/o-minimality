module

public import PeriodBoundaryDual.Residue

@[expose] public section

/-!
# Orthogonality, involution and transversality of the dual flags
-/

namespace SharpPeriods.BoundaryDual

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## Extension of an integral covector from a generic subspace
-/

section d22extend

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

def perp {R:Type} [Field R] (L:Submodule R (Row R r)) :=
  L.dualAnnihilator.comap (dotProductEquiv R (Fin r)).toLinearMap
theorem mem_perp {R:Type} [Field R] (L:Submodule R (Row R r)) (x:Row R r) :
    x∈perp L ↔ ∀y∈L,x ⬝ᵥ y=0 := Submodule.mem_dualAnnihilator _

theorem functional (f:Row O r→ₗ[O]K) : ∃v:Row K r,∀x:Row O r,v ⬝ᵥ embed r x = f x := by
  refine ⟨fun i=>f (Pi.single i 1),fun x=>?_⟩
  conv_rhs=>rw [←Finset.univ_sum_single x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f (Pi.single i 1)*inc (x i)=f (Pi.single i (x i))
  rw [show Pi.single i (x i)=x i • (Pi.single i 1:Row O r) by rw [←Pi.single_smul,smul_eq_mul,mul_one],
    map_smul,Algebra.smul_def,mul_comm]

theorem extend (U:Sq K r) (hu:IsUnit U) (f:domain U→ₗ[O]K) :
    ∃z:Row K r,∀x:domain U,z ⬝ᵥ x.val=f x := by
  let e := coordinates U hu
  obtain ⟨v,hv⟩ := functional (f.comp e.toLinearMap)
  refine ⟨v ᵥ* Uᵀ,fun x=>?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [adjoint,transpose_transpose]
  change v ⬝ᵥ right U hu (BoundaryLattice.lift U hu y)=_
  rw [cancel,hv]
  rfl

open BoundaryPull (inside)
theorem saturated (P:Submodule O (Row K r)) (L:Submodule K (Row K r)) :
    BoundaryFlag.Saturated (BoundaryPull.inside P L) := by
  intro a' ha x hx
  change a' • x.val∈L at hx
  rw [←IsScalarTower.algebraMap_smul K] at hx
  exact (L.smul_mem_iff (IsFractionRing.to_map_eq_zero_iff.not.mpr ha)).mp hx

theorem adjust {I:Set ℚ} (hi:Separate I) (hp:Normal (connection A) I P) (L:Submodule K (Row K r))
    (y:Row K r) (hy:y∈pairs (meet P L)) : ∃z∈pairs P,y-z∈perp L := by
  obtain ⟨U,C,hu,_,_,rfl⟩ := BoundaryPull.normal_frame hi hp
  let M := domain U
  let _ : Module.Finite O M := Module.Finite.of_fg hp.finite
  let H := BoundaryPull.inside M L
  obtain ⟨b,hb⟩ := BoundaryFlag.retraction H (saturated _ _)
  let f := ((dotProductEquiv K (Fin r) y).restrictScalars O).comp (M.subtype.comp (H.subtype.comp b))
  obtain ⟨z,hz⟩ := extend U hu f
  refine ⟨z,fun x hx=>?_,(mem_perp _ _).mpr ?_⟩
  · rw [show z ⬝ᵥ x=y ⬝ᵥ (b ⟨x,hx⟩).val.val from hz ⟨x,hx⟩]
    exact hy _ ⟨(b ⟨x,hx⟩).val.prop,(b ⟨x,hx⟩).prop⟩
  intro v hv
  obtain ⟨n,hn⟩ := hp.full v
  let x:H := ⟨⟨X^n • v,hn⟩,(L.restrictScalars O).smul_mem _ hv⟩
  have he : z ⬝ᵥ x.val.val=y ⬝ᵥ (b x.val).val.val := hz x.val
  rw [hb] at he
  change z ⬝ᵥ X^n • v=y ⬝ᵥ X^n • v at he
  rw [←IsScalarTower.algebraMap_smul K,map_pow,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at he
  rw [sub_dotProduct,mul_left_cancel₀ (pow_ne_zero n nz) he,sub_self]

end d22extend

/-!
## Specialization of an arbitrary meromorphic annihilator
-/

section d22ann

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

local notation "D" => dual A
local notation "β" => 1-a

theorem annihilator (L:Submodule K (Row K r)) :
    (induced D β (perp L)).map (residue h a)=(induced A a L).dualAnnihilator := by
  apply le_antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨x,hx,rfl⟩
    change form r y.val x.val=0
    exact integrable _ _ (by rw [(mem_perp L y.val).mp hy x.val hx];exact hol.zero_mem)
  intro f hf
  obtain ⟨v,rfl⟩ := (perfect h a).2 f
  obtain ⟨y,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective v
  have hz : y.val∈pairs (meet (V A a) L) := by
    rintro x ⟨hx,hx'⟩
    rw [dotProduct_comm]
    apply (simple_pole (paired (ordered h a).1 hx ((right' h a).ge y.prop))).mp
    change form r x y.val=0
    rw [form_comm]
    exact (Submodule.mem_dualAnnihilator _).mp hf (gr A a ⟨x,hx⟩) ⟨_,hx',rfl⟩
  obtain ⟨z,hz,hz'⟩ := adjust (ico a) ((properties h).window a) L _ hz
  rw [left h a] at hz
  let w:complex (V D β) := ⟨y.val-z,(V D β).sub_mem y.prop ((ordered (spec h) _).2 hz)⟩
  refine ⟨gr D β y,⟨w,hz',?_⟩,rfl⟩
  exact ((BoundaryV.represents y w).mpr (show y.val-(y.val-z)∈higher D β by rw [sub_sub_cancel];exact hz)).symm

end d22ann

/-!
## Orthogonality, involution and transversality of the dual flags
-/

section d22perp

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

section Algebra
variable {R:Type} [Field R] (L S:Submodule R (Row R r))
theorem reverse {L S:Submodule R (Row R r)} (he:L≤S) : perp S≤perp L :=
  fun x hx=>(mem_perp _ x).mpr (fun v hv=>(mem_perp _ x).mp hx v (he hv))
theorem perp_sup : perp (L⊔S)=perp L⊓perp S := by
  simp only [perp,Submodule.dualAnnihilator_sup_eq,Submodule.comap_inf]
theorem involution : perp (perp L)=L := by
  apply le_antisymm
  · intro x hx
    rw [←Subspace.dualAnnihilator_dualCoannihilator_eq (W:=L)]
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    obtain ⟨y,rfl⟩ := (dotProductEquiv R (Fin r)).surjective f
    change y ⬝ᵥ x=0
    rw [dotProduct_comm]
    exact (mem_perp _ x).mp hx y hf
  intro x hx
  apply (mem_perp _ _).mpr
  intro y hy
  rw [dotProduct_comm]
  exact (mem_perp _ _).mp hy _ hx
theorem perp_inf : perp (L⊓S)=perp L⊔perp S := by
  rw [←involution (perp L⊔perp S),perp_sup,involution,involution]
theorem perp_bot : perp (⊥:Submodule R (Row R r))=⊤ := by
  apply top_unique
  exact fun x _=>(mem_perp _ x).mpr (fun y hy=>by rw [show y=0 from hy,dotProduct_zero])
theorem perp_top : perp (⊤:Submodule R (Row R r))=⊥ := by rw [←perp_bot,involution]
end Algebra

theorem lowers {F G:Submodule K (Row K r)} (hl:F≤G) (hc:MapsTo (operator A) F G) :
    MapsTo (operator (dual A)) (perp G) (perp F) := by
  intro y hy
  apply (mem_perp F _).mpr
  intro x hx
  have hh (z) (hz:z∈G) : z ⬝ᵥ y=0 := by rw [dotProduct_comm];exact (mem_perp _ _).mp hy _ hz
  rw [dotProduct_comm]
  have ht := connection_rule A x y
  rw [hh x (hl hx),hh (operator A x) (hc hx),map_zero,zero_add] at ht
  exact ht.symm

end d22perp

end
end SharpPeriods.BoundaryDual
