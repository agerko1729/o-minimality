module

public import PeriodBoundaryV.Theorem

@[expose] public section

/-!
# Reconstruction over one full interval of specialization indices
-/

namespace SharpPeriods.BoundaryEigen

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Character lifts and projections on analytic sections
-/

section d16char

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
def lift : Row K r→ₗ[ℂ]Row K r where
  toFun := up e j
  map_add' := map_add _
  map_smul' a x := by
    ext b
    change t^(-j) * (cover e).field (a • x b)=a • (t^(-j)*(cover e).field (x b))
    rw [map_smul,Algebra.mul_smul_comm]

noncomputable local instance : Fintype (BoundaryCyclic.Root e) := Fintype.ofFinite _
theorem acts (x:Row K r) : component e j x=
    ∑u:BoundaryCyclic.Root e,((e:ℂ)⁻¹*BoundaryCyclic.val u^j) • move (BoundaryCyclic.rotate u) x := by
  rw [BoundaryCyclic.project_formula]
  exact Finset.sum_congr rfl fun _ _=>IsScalarTower.algebraMap_smul O _ _

theorem scales (a:ℂ) (x:Row K r) : component e j (a • x)=a • component e j x := by
  rw [acts,acts,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have h : move (BoundaryCyclic.rotate u) (a • x)=a • move (BoundaryCyclic.rotate u) x :=
    funext fun b=>map_smul (BoundaryCyclic.action u) a (x b)
  rw [h,smul_comm]

def extract : Row K r→ₗ[ℂ]Row K r where
  toFun x := (BoundaryCyclic.piece e j x).choose
  map_add' x y := by
    apply BoundaryCyclic.up_injective e j
    rw [(up e j).map_add,(BoundaryCyclic.piece _ _ _).choose_spec,(BoundaryCyclic.piece _ _ _).choose_spec,
      (BoundaryCyclic.piece _ _ _).choose_spec,map_add]
  map_smul' a x := by
    apply BoundaryCyclic.up_injective e j
    rw [(BoundaryCyclic.piece _ _ _).choose_spec,scales,RingHom.id_apply]
    exact ((lift e j).map_smul a _).trans (congrArg (a • ·) (BoundaryCyclic.piece e j x).choose_spec) |>.symm

theorem returns (x:Row K r) : lift e j (extract e j x)=component e j x :=
  (BoundaryCyclic.piece e j x).choose_spec
theorem inverse (x:Row K r) : extract e j (lift e j x)=x :=
  BoundaryCyclic.up_injective e j ((returns e j _).trans (BoundaryCyclic.fix e j x))
theorem maps {L:Submodule K (Row K r)} : MapsTo (extract (r:=r) e j) ((cover e).space L) L := by
  intro x hx
  apply (BoundaryCyclic.up_mem e j L _).mp
  change lift e j _ ∈ _
  rw [returns]
  exact BoundaryCyclic.keep_space _ _ hx

omit [NeZero e] in
theorem lower_stable (h:BoundaryCyclic.Stable e P) : BoundaryCyclic.Stable e (lower P X) := by
  rintro u _ ⟨x,hx,rfl⟩
  have he : move (BoundaryCyclic.rotate u) (X • x) =
      X • (constant (BoundaryCyclic.val u):O) • move (BoundaryCyclic.rotate u) x := by
    ext i
    change BoundaryCyclic.action u (X • x i) = X • (constant (BoundaryCyclic.val u):O) • BoundaryCyclic.action u (x i)
    rw [Algebra.smul_def,map_mul,BoundaryCyclic.param,Algebra.smul_def,Algebra.smul_def,←DiscGerm.scalar,mul_comm (BoundaryCyclic.cst u),mul_assoc]
  change move _ (X • x)∈_
  rw [he]
  exact lower_mem _ _ (P.smul_mem _ (h u x hx))

end d16char

/-!
## Specialization quotients as summands of the ramified central fiber
-/

section d16graded

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

abbrev Central (P:Submodule O (Row K r)) := Layer P (lower P X)
abbrev center (P:Submodule O (Row K r)) := projection P (lower P X)
abbrev space (P:Submodule O (Row K r)) (F:Submodule K (Row K r)) := image P (lower P X) ((cover e).space F)

include h
theorem spec : BoundaryV.Specializable A := ⟨e,NeZero.pos e,⟨BoundaryV.descend h⟩⟩
theorem term : V A (index e j)=down e j P := by
  rw [(BoundaryV.canonical (BoundaryV.descend h)).1,BoundaryV.Grid.at_index]
  rfl
theorem next : higher A (index e j)=(lower P X).comap (up e j) := by
  rw [(BoundaryV.canonical (BoundaryV.descend h)).2,BoundaryV.Grid.after_index]
  exact BoundaryCyclic.next e j P

theorem lift_mem (v:Row K r) : lift e j v∈P ↔ v∈V A (index e j) := by rw [term e j h];rfl
theorem lift_after (v:Row K r) : lift e j v∈lower P X ↔ v∈higher A (index e j) := by rw [next e j h];rfl
theorem extract_mem : MapsTo (extract (r:=r) e j) P (V A (index e j)) := by
  intro x hx
  apply (lift_mem e j h _).mp
  rw [returns]
  exact BoundaryCyclic.keeps _ _ (BoundaryCyclic.stable e h) hx
theorem extract_after : MapsTo (extract (r:=r) e j) (lower P X) (higher A (index e j)) := by
  intro x hx
  apply (lift_after e j h _).mp
  rw [returns]
  exact BoundaryCyclic.keeps _ _ (lower_stable e (BoundaryCyclic.stable e h)) hx

def into : Gr A (index e j)→ₗ[ℂ]Central P :=
  induce (lift e j) (fun x=>(lift_mem e j h x).mpr) (fun x=>(lift_after e j h x).mpr)
def out : Central P→ₗ[ℂ]Gr A (index e j) := induce (extract e j) (extract_mem e j h) (extract_after e j h)

theorem into_apply (v:complex (V A (index e j))) : into e j h (gr _ _ v)=center P ⟨lift e j v.val,(lift_mem _ _ h _).mpr v.prop⟩ := rfl
theorem out_apply (v:complex P) : out e j h (center P v)=gr _ _ ⟨extract e j v.val,extract_mem _ _ h v.prop⟩ := rfl

theorem retract : LeftInverse (out e j h) (into e j h) := by
  intro x
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  change out e j h (into e j h (gr A _ v))=_
  rw [into_apply,out_apply]
  exact congrArg _ (Subtype.ext (inverse e j v.val))

theorem include_space (F:Submodule K (Row K r)) : MapsTo (into e j h) (induced A (index e j) F) (space e P F) :=
  BoundaryV.maps _ _ _ fun v hv=>(BoundaryCyclic.up_mem e j F v).mpr hv
theorem project_space (F:Submodule K (Row K r)) : MapsTo (out e j h) (space e P F) (induced A (index e j) F) :=
  BoundaryV.maps _ _ _ (maps e j)
theorem into_space (F:Submodule K (Row K r)) (x:Gr A (index e j)) : into e j h x∈space e P F ↔ x∈induced A (index e j) F :=
  ⟨fun hh=>retract e j h x ▸ project_space e j h F hh,fun hx=>include_space e j h F hx⟩

end d16graded

/-!
## Reconstruction over one full interval of specialization indices
-/

section d16sum

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

noncomputable local instance : Fintype (BoundaryCyclic.Root e) := Fintype.ofFinite _
open BoundaryCyclic (project action param cst)
theorem shift (i:ℤ) (x:K) : project e i (t^j*x)=t^j*project e (j+i) x := by
  rw [project,project,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hu : cst u≠0 := (map_ne_zero _).mpr (BoundaryCyclic.not_zero u)
  rw [map_mul,map_zpow₀,param,mul_zpow,zpow_add₀ hu]
  ring

theorem period (x:Row K r) : ∑i∈Finset.range e, component e (j+i) x=x := by
  ext a
  rw [Finset.sum_apply]
  apply mul_left_cancel₀ (zpow_ne_zero j nz)
  change t^j*(∑i∈Finset.range e,project e (j+i) (x a))=t^j*x a
  simp only [Finset.mul_sum,←shift,BoundaryCyclic.expansion]

def rep (e i:ℕ) : ℤ := 1-(e:ℤ)+i
theorem inside (i:ℕ) (hi:i<e) : index e (rep e i)∈Ioc 0 1 := by
  have hn : -(e:ℤ)<rep e i ∧ rep e i≤0 := by unfold rep;omega
  have hg : (-1:ℚ)<(rep e i:ℚ)/e := by
    rw [lt_div_iff₀ BoundaryV.positive,neg_one_mul]
    exact_mod_cast hn.1
  have hh : (rep e i:ℚ)/e≤0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn.2) (Nat.cast_nonneg _)
  constructor <;> unfold index <;> linarith

theorem reconstruct (x:Central P) : ∑i∈Finset.range e,into e (j+i) h (out e (j+i) h x)=x := by
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  let w (i:ℕ) : complex P := ⟨component e (j+i) v.val,BoundaryCyclic.keeps _ _ (BoundaryCyclic.stable e h) v.prop⟩
  have he (i:ℕ) : into e (j+i) h (out e (j+i) h (center P v))=center P (w i) := by
    rw [out_apply,into_apply]
    exact congrArg _ (Subtype.ext (returns e (j+i) v.val))
  change (∑i∈Finset.range e,into e (j+i) h (out e (j+i) h (center P v)))=center P v
  simp only [he,←map_sum]
  congr 1
  apply Subtype.ext
  change (complex P).subtype (∑i∈Finset.range e,w i)=_
  rw [map_sum]
  exact period e j v.val

theorem expansion (x:Central P) : ∑i∈Finset.range e,into e (rep e i) h (out e (rep e i) h x)=x :=
  reconstruct e (1-e) h x

end d16sum

end
end SharpPeriods.BoundaryEigen
