module

public import PeriodBoundaryV.Theorem

@[expose] public section

/-!
# Exact duality and the reflected normal index
-/

namespace SharpPeriods.BoundaryDual

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## The dual meromorphic connection and the reflected residual spectrum
-/

section d22op

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

def dual {R:Type} [CommRing R] (A:Sq R r) : Sq R r := -Aᵀ
theorem twice {R:Type} [CommRing R] (A:Sq R r) : dual (dual A)=A := by simp [dual]
theorem send {R S:Type} [CommRing R] [CommRing S] (f:R→+*S) (U:Sq R r) :
    (dual U).map f=dual (U.map f) := by ext i j;exact map_neg f _
theorem transpose {U:Rect K r s} (hu:Horizontal A B U) : Horizontal (dual B) (dual A) Uᵀ := by
  have he := congrArg Matrix.transpose hu
  rw [transpose_add,transpose_mul,transpose_mul] at he
  rw [Horizontal,dual,dual,transpose_map,Matrix.mul_neg,Matrix.neg_mul]
  rw [←he];abel
theorem connection_rule (A:Sq K r) (x y:Row K r) :
    euler.op (x ⬝ᵥ y)=operator A x ⬝ᵥ y + x ⬝ᵥ operator (dual A) y := by
  change _ = ((fun i=>euler.op (x i)) + x ᵥ* A) ⬝ᵥ y + x ⬝ᵥ ((fun i=>euler.op (y i)) + y ᵥ* (-Aᵀ))
  rw [add_dotProduct,dotProduct_add,vecMul_neg,dotProduct_neg,vecMul_transpose,dotProduct_mulVec]
  rw [show euler.op (x ⬝ᵥ y)=(fun i=>euler.op (x i)) ⬝ᵥ y + x ⬝ᵥ (fun i=>euler.op (y i)) by
    simp only [dotProduct,map_sum,euler.product,Finset.sum_add_distrib]]
  abel

theorem labels {I J:Set ℚ} {C:Sq ℂ r} (hc:Labels I C) (hi:∀b∈I,-b∈J) : Labels J (dual C) := by
  apply Spectrum.labels
  intro a' ha
  obtain ⟨x,hx,hx'⟩ := ha.exists_hasEigenvector
  have he : -Cᵀ *ᵥ x = a' • x := Module.End.mem_eigenspace_iff.mp hx
  have hg : (Exponential.endo Cᵀ).HasEigenvalue (-a') := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx'⟩
    change Cᵀ *ᵥ x = -a' • x
    rw [neg_smul,←he,neg_mulVec,neg_neg]
  rw [Disc.eigenvalue_iff_root,charpoly_transpose,←Disc.eigenvalue_iff_root] at hg
  obtain ⟨b,hb,he⟩ := hc.spectrum _ hg
  exact ⟨-b,hi b hb,by rw [Rat.cast_neg,he,neg_neg]⟩

end d22op

/-!
## Dual holomorphic lattices in the meromorphic space
-/

section d22latt

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

abbrev hol := inc.range
theorem includes (x:O) : inc x∈hol := ⟨x,rfl⟩
def pairs (P:Submodule O (Row K r)) : Submodule O (Row K r) where
  carrier := {x | ∀y∈P,x ⬝ᵥ y∈hol}
  zero_mem' := fun y _=>by simp
  add_mem' hx hy z hz := by rw [add_dotProduct];exact hol.add_mem (hx z hz) (hy z hz)
  smul_mem' b x hx y hy := by
    rw [←IsScalarTower.algebraMap_smul K,smul_dotProduct]
    exact hol.mul_mem (includes b) (hx y hy)

theorem dot (x y:Row O r) : embed r x ⬝ᵥ embed r y=inc (x ⬝ᵥ y) := by
  simp only [dotProduct,map_sum,map_mul];rfl

theorem standard_pairs : pairs (standard r)=standard r := by
  apply le_antisymm
  · intro x hx
    have he (i:Fin r) : x i∈hol := by
      rw [←dotProduct_single_one x i]
      apply hx
      refine ⟨Pi.single i 1,?_⟩
      ext j
      change inc ((Pi.single i 1: Row O r) j)=_
      simp [Pi.single_apply]
    choose a ha using he
    exact ⟨a,funext ha⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [dot]
  exact includes _

theorem adjoint {R:Type} [CommRing R] (U:Rect R r s) (x:Row R r) (y:Row R s) :
    (x ᵥ* U) ⬝ᵥ y=x ⬝ᵥ (y ᵥ* Uᵀ) := by rw [vecMul_transpose,dotProduct_mulVec]
theorem in_frame (U:Sq K r) (hu:IsUnit U) : pairs (domain U)=domain U⁻¹ᵀ := by
  have he (x y:Row K r) : (x ᵥ* U⁻¹ᵀ) ⬝ᵥ y=x ⬝ᵥ ((right U hu).symm y) := by rw [adjoint,transpose_transpose];rfl
  ext x
  change (∀y∈domain U,x ⬝ᵥ y∈hol) ↔ x ᵥ* U⁻¹ᵀ∈standard r
  rw [←standard_pairs]
  refine ⟨fun ha y hy=>?_,fun ha y hy=>?_⟩
  · rw [he]
    apply ha
    change right U hu ((right U hu).symm y)∈standard r
    rwa [LinearEquiv.apply_symm_apply]
  have hv := ha (right U hu y) hy
  rwa [he,LinearEquiv.symm_apply_apply] at hv

theorem unit {U:Sq K r} (hu:IsUnit U) : IsUnit U⁻¹ᵀ :=
  (isUnit_transpose _).mpr (isUnit_of_mul_isUnit_left
    ((nonsing_inv_mul U ((isUnit_iff_isUnit_det _).mp hu)).symm ▸ isUnit_one))

theorem normal {I J:Set ℚ} (hi:Separate I) (hf:Normal (connection A) I P) (hg:∀b∈I,-b∈J) :
    Normal (connection (dual A)) J (pairs P) := by
  obtain ⟨U,C,hu,he,hl,rfl⟩ := BoundaryPull.normal_frame hi hf
  rw [in_frame U hu]
  apply domain_normal (H:=dual C) (unit hu)
  · rw [send]
    exact transpose (he.inv hu)
  rw [send]
  exact labels hl hg

end d22latt

/-!
## Exact duality and the reflected normal index
-/

section d22ref

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

theorem change (f:BoundaryPull.Change) (A:Sq K r) : f.apply (dual A)=dual (f.apply A) := by
  ext i j
  change f.speed*f.field (-(A j i))= -(f.speed*f.field (A j i))
  rw [map_neg,mul_neg]

theorem nil (hp:Nil A P) : Nil (dual A) (pairs P) :=
  normal zero_separate hp (fun _ hx=>by rw [mem_singleton_iff] at *;rw [hx,neg_zero])

include h
theorem flip : Normal (connection (dual A)) (Ioc (1-a-1) (1-a)) (pairs (V A a)) := by
  apply normal (ico a) ((properties h).window a)
  rintro b ⟨hb,hb'⟩
  constructor <;> linarith
theorem spec : Specializable (dual A) := by
  have hp := flip h 1
  exact exists_iff.mpr ⟨_,_,hp.finite,hp.full,hp.tame.choose_spec.2⟩
theorem left : pairs (V A a)=higher (dual A) (1-a) :=
  (flip h a).unique ((properties (spec h)).strictWindow _) (ioc _) (Nearby.punctured prime.ne_zero).1
theorem right' : pairs (higher A a)=V (dual A) (1-a) := by
  have he : Normal (connection (dual A)) (Ico (1-a-1) (1-a)) (pairs (higher A a)) := by
    apply normal (ioc a) ((properties h).strictWindow a)
    rintro b ⟨hb,hb'⟩
    constructor <;> linarith
  exact he.unique ((properties (spec h)).window _) (ico _) (Nearby.punctured prime.ne_zero).1

theorem bidual : pairs (pairs (V A a))=V A a ∧ pairs (pairs (higher A a))=higher A a := by
  rw [left h,right' (spec h),right' h,left (spec h),twice,sub_sub_cancel]
  exact ⟨rfl,rfl⟩
omit h
theorem spec_iff : Specializable (dual A) ↔ Specializable A :=
  ⟨fun hg=>twice A ▸ spec hg,spec⟩

end d22ref

end
end SharpPeriods.BoundaryDual
