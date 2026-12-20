module

public import PeriodBoundaryEigen.Fiber

@[expose] public section

/-!
# The freeness test on the V-graded meromorphic module
-/

namespace SharpPeriods.BoundaryEigen

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Commutation of joint filtration steps with specialization
-/

section d16compare

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

open BoundaryFlag (act)
variable {l:ℕ} {H L':Submodule K (Row K r)}
  {F:ℤ→Submodule K (Row K r)} {W:Fin (l+1)→Submodule K (Row K r)}

def Good (e:ℕ) [NeZero e] (P:Submodule O (Row K r)) (H L':Submodule K (Row K r)) :=
  space e P (H⊓L')=space e P H ⊓ space e P L'
def Compatible (A:Sq K r) (a:ℚ) (H L':Submodule K (Row K r)) :=
  induced A a (H⊓L')=induced A a H⊓induced A a L'

theorem monotone (P Q:Submodule O (Row K r)) : Monotone (image P Q) :=
  fun _ _ hv=>Submodule.map_mono (Submodule.comap_mono hv)
theorem regular (a:ℚ) : Monotone (induced A a) := monotone _ _
theorem inclusion (P:Submodule O (Row K r)) : Monotone (space e P) :=
  (monotone _ _).comp (BoundaryFlag.extends_le _)

include h
theorem graded (hc:Good e P H L') (a:ℚ) : Compatible A a H L' := by
  rcases gap e h a with ⟨j,rfl⟩|v
  · refine le_antisymm (le_inf (regular _ inf_le_left) (regular _ inf_le_right)) fun x hx=>?_
    apply (into_space e j h _ x).mp
    rw [hc]
    exact ⟨include_space _ _ h H hx.1,include_space _ _ h L' hx.2⟩
  let _ := v
  exact Subsingleton.elim _ _

theorem combined (hc:∀i:ℕ,i<e→Compatible A (index e (rep e i)) H L') : Good e P H L' := by
  refine le_antisymm (le_inf (inclusion _ _ inf_le_left) (inclusion _ _ inf_le_right)) fun x hx=>?_
  rw [←expansion e h x]
  refine Submodule.sum_mem _ fun i hi=>?_
  apply include_space e _ h
  rw [hc _ (Finset.mem_range.mp hi)]
  exact ⟨project_space _ _ h H hx.1,project_space _ _ h L' hx.2⟩

theorem pieces : Good e P H L' ↔ ∀a∈Ioc (0:ℚ) 1,Compatible A a H L' :=
  ⟨fun hv a _=>graded e h hv a,fun hc=>combined e h fun i hi=>hc _ (inside e i hi)⟩

end d16compare

/-!
## Equivalence with freeness of the Hodge and weight double grades
-/

section d16dim

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

open BoundaryFlag (act)
variable {l:ℕ} {H L':Submodule K (Row K r)}
  {F:ℤ→Submodule K (Row K r)} {W:Fin (l+1)→Submodule K (Row K r)}

theorem fixed_dimension {U:Sq K r} (hu:IsUnit U) (B C:Submodule K (Row K r)) :
    image (domain U) (lower (domain U) X) (B⊓C) =
      image (domain U) (lower (domain U) X) B ⊓ image (domain U) (lower (domain U) X) C ↔
    Module.finrank ℂ ↥(place.limit (act (right U hu) B)⊓place.limit (act (right U hu) C))=
      Module.finrank K ↥(act (right U hu) B⊓act (right U hu) C) := by
  let R := image (domain U) (lower (domain U) X)
  let _ : FiniteDimensional ℂ (Central (domain U)) := (read hu).symm.finiteDimensional
  have hi : R (B⊓C)≤R B⊓R C := le_inf (monotone _ _ inf_le_left) (monotone _ _ inf_le_right)
  have ha : Module.finrank ℂ ↥(R B⊓R C)=
      Module.finrank ℂ ↥(place.limit (act (right U hu) B)⊓place.limit (act (right U hu) C)) := by
    rw [←read_map hu B,←read_map hu C,act,act,←Submodule.map_inf _ (read hu).injective,LinearEquiv.finrank_map_eq]
  have hb : Module.finrank ℂ ↥(R (B⊓C))=Module.finrank K ↥(act (right U hu) B⊓act (right U hu) C) := by
    rw [act,act,←Submodule.map_inf _ (right U hu).injective,←place.rank,←read_map hu (B⊓C),
      act,LinearEquiv.finrank_map_eq]
  rw [←ha,←hb]
  exact ⟨fun ht=>congrArg (fun W:Submodule ℂ (Central (domain U))=>Module.finrank ℂ W) ht.symm,
    fun ht=>Submodule.eq_of_le_of_finrank_eq hi ht.symm⟩

include h in
theorem criterion (hg:BoundaryFlag.Flags F W) :
    BoundaryPull.Covered A F W ↔ ∀i p,Good e P (F p) (W i) := by
  have g := (cover e).flags hg
  rw [BoundaryPull.covers hg (NeZero.pos e) ⟨P,h⟩,BoundaryPull.check_iff h]
  obtain ⟨U,_,hu,_,_,rfl⟩ := BoundaryPull.normal_frame zero_separate h
  obtain ⟨ha,hb,hf,_,_,hw⟩ := BoundaryPull.flags (right U hu) g
  rw [BoundaryPull.strict_iff hu g,place.criterion _ _ ha hb hf hw]
  refine forall_congr' fun i=>forall_congr' fun p=>?_
  rw [Good,space,space,space,show (cover e).space (F p⊓W i)=(cover e).space (F p)⊓(cover e).space (W i)
    from BoundaryFlag.extend_inf _ _ _]
  exact (fixed_dimension hu _ _).symm

end d16dim

/-!
## The freeness test on the V-graded meromorphic module
-/

section d16cert

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down move component)
open BoundaryV (V higher index Gr gr complex Layer E N nilpart induce projection image induced)
variable {r:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (j:ℤ)
variable (h:Nil ((cover e).apply A) P)

open BoundaryFlag (act)
variable {l:ℕ} {H L':Submodule K (Row K r)}
  {F:ℤ→Submodule K (Row K r)} {W:Fin (l+1)→Submodule K (Row K r)}

def C1 (A:Sq K r) (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)) :=
  ∀(a:ℚ),a∈Ioc 0 1→∀i p,Compatible A a (F p) (W i)

include h in
theorem free (hf:BoundaryFlag.Flags F W) : BoundaryPull.Covered A F W ↔ C1 A F W := by
  rw [criterion e h hf]
  exact ⟨fun g a ha i p=>(pieces e h).mp (g i p) a ha,fun g i p=>(pieces e h).mpr (fun a ha=>g a ha i p)⟩
theorem c1 (hg:BoundaryV.Specializable A) (hf:BoundaryFlag.Flags F W) :
    BoundaryPull.Covered A F W ↔ C1 A F W := by
  obtain ⟨d,hd,Q,hQ⟩ := BoundaryPull.accessible (BoundaryV.exists_iff.mp hg)
  let _ : NeZero d := ⟨hd.ne'⟩
  exact free d hQ hf

theorem all_grades (hg:BoundaryV.Specializable A) (hf:BoundaryFlag.Flags F W) :
    C1 A F W ↔ ∀a i p,Compatible A a (F p) (W i) := by
  refine ⟨fun v a i p=>?_,fun h a _=>h a⟩
  obtain ⟨d,hd,Q,hQ⟩ := BoundaryPull.accessible (BoundaryV.exists_iff.mp hg)
  let _ : NeZero d := ⟨hd.ne'⟩
  exact graded d hQ ((criterion d hQ hf).mp ((free d hQ hf).mpr v) i p) a

structure Result : Prop where
  reconstruction : ∀x:Central P,∑i∈Finset.range e,into e (rep e i) h (out e (rep e i) h x)=x
  inverse : ∀j,LeftInverse (out e j h) (into e j h)
  intertwining : ∀j,(∀x,L e h (into e j h x)=into e j h (N (spec e h) (index e j) x)) ∧
    (∀v,N (spec e h) (index e j) (out e j h v)=out e j h (L e h v))
  steps : ∀j H,(∀x,into e j h x∈space e P H ↔ x∈induced A (index e j) H) ∧
    MapsTo (out e j h) (space e P H) (induced A (index e j) H)
  support : ∀a:ℚ,(∃j:ℤ,a=index e j) ∨ Subsingleton (Gr A a)

theorem result : Result e h := ⟨expansion e h,fun j=>retract e j h,fun j=>⟨into_N e j h,out_N e j h⟩,
  fun j H=>⟨into_space e j h H,project_space e j h H⟩,gap e h⟩

def Claims : Prop :=
  (∀(r:ℕ)(A:Sq K r)(e:ℕ)[NeZero e](P:Submodule O (Row K r))(h:Nil ((cover e).apply A) P),Result e h) ∧
  (∀(r:ℕ)(A U:Sq K r)(B:Sq O r)(hu:IsUnit U)(e:ℕ)[NeZero e](h:Nil ((cover e).apply A) (domain U)),
    Horizontal ((cover e).apply A) (B.map inc) U →
      (∀x,read hu (L e h x)=(e:ℂ)⁻¹ • (read hu x ᵥ* B.map origin)) ∧
      ∀H,act (read hu) (image (domain U) (lower (domain U) X) H)=place.limit (act (right U hu) H)) ∧
  (∀(r l:ℕ)(A:Sq K r)(F:ℤ→Submodule K (Row K r))(W:Fin (l+1)→Submodule K (Row K r)),
    BoundaryV.Specializable A → BoundaryFlag.Flags F W →
    (BoundaryPull.Covered A F W ↔ C1 A F W) ∧ (C1 A F W ↔ ∀a i p,Compatible A a (F p) (W i)))

theorem verified : Claims :=
  ⟨fun _ _ e _ _ h=>result e h,fun _ _ _ _ hu e _ h he=>⟨read_L e hu h he,read_map hu⟩,
   fun _ _ _ _ _ g f=>⟨c1 g f,all_grades g f⟩⟩

end d16cert

end
end SharpPeriods.BoundaryEigen
