module

public import PeriodBoundaryMinimal.Generation

@[expose] public section

/-!
# The intermediate differential extension on the germ
-/

namespace SharpPeriods.BoundaryMinimal

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## The exceptional zero grade controls extension
-/

section d19basis

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

theorem expand {x:Row K r} (hx:x∈generated A P) : ∃u∈P,∃v∈generated A P,u+derivation A v=x := by
  let L : Seed r := ⟨fun _=>P,fun _ _ _=>le_rfl⟩
  have he : (L.generated A).total=generated A P := by rw [Seed.exhaust];simp [Seed.total,L]
  rw [←he] at hx ⊢
  obtain ⟨p,hp⟩ := ((L.generated A).union x).mp hx
  obtain ⟨u,hu,v,hv,hr⟩ := (L.step A p x).mp hp
  exact ⟨u,hu,v,((L.generated A).union v).mpr ⟨_,hv⟩,hr⟩

/-- Realize the induced specialization quotient inside its meromorphic counterpart. -/
abbrev grade (A:Sq K r) (a:ℚ) (U:Submodule O (Row K r)) :=
  BoundaryFlag.image (complex (V A a)) (complex (higher A a)) (complex U)
theorem grade_le {U:Submodule O (Row K r)} (hu:P≤U) : grade A a P≤ grade A a U := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hu hx,rfl⟩
theorem in_grade {x:complex (V A a)} (hx:x.val∈P) : gr A a x∈grade A a P := ⟨x,hx,rfl⟩

theorem coordinate (P:Submodule O (Row K r)) :
    MapsTo (forward h a) (grade A a P) (grade A (a+1) P) := by
  rintro _ ⟨x,hx,rfl⟩
  exact in_grade _ (by change times r x.val∈P; rw [times_eq];exact P.smul_mem _ hx)
theorem differentiate {U:Submodule O (Row K r)} (hu:MapsTo (derivation A) P U) :
    MapsTo (backward h a) (grade A (a+1) P) (grade A a U) := by
  rintro _ ⟨x,hx,rfl⟩
  exact in_grade _ (hu hx)

theorem grade_top {U:Submodule O (Row K r)} (hu:V A a≤U) : grade A a U=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  exact in_grade _ (hu v.prop)

theorem exceptional (hp:higher A 0≤P) (hq:P≤V A 0) :
    grade A 0 (generated A P) = grade A 0 P ⊔ (backward h 0).range := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,v,_,he⟩ := expand (x:=x.val) hx
    have hv : v∈V A (0+1) := reverse h 0 le_rfl (by
      rw [show derivation A v=x.val-u by rw [←he,add_sub_cancel_left]]
      exact (V A 0).sub_mem x.prop (hq hu))
    let y : complex (V A 0) := ⟨u,hq hu⟩
    let z : complex (V A (0+1)) := ⟨v,hv⟩
    refine Submodule.mem_sup.mpr ⟨gr A 0 y,in_grade _ hu,backward h 0 (gr A _ z),⟨_,rfl⟩,?_⟩
    rw [backward_apply,←map_add]
    exact congrArg _ (Subtype.ext he)
  refine sup_le (grade_le _ (generates _ _)) ?_
  rintro _ ⟨v,rfl⟩
  exact differentiate h 0 (stable A P) (by
    rw [grade_top _ ((nested h (by norm_num)).trans (hp.trans (generates _ _)))]; exact Submodule.mem_top)

theorem vanishing : grade A 0 (middle A)=(backward h 0).range := by
  rw [middle,exceptional h le_rfl (ordered h 0).2,sup_eq_right]
  rintro _ ⟨x,hx,rfl⟩
  change gr A 0 x∈_
  rw [(killed x).mpr hx]
  exact Submodule.zero_mem _

theorem image_N : (grade A 0 (middle A)).map (forward h 0)=(N h (0+1)).range := by
  rw [vanishing h,←LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,t_d,Rat.cast_zero,zero_smul,add_zero]

end d19basis

/-!
## Classification of full differential extensions by their vanishing cycles
-/

section d19determ

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

theorem derivative_iso {U:Submodule O (Row K r)} (hu:Stable A U) (ha:a≠0) :
    (grade A (a+1) U).map (backward h a)=grade A a U := by
  let _ := dimension h a
  let Z := grade A a U
  let f := (backward h a).comp (forward h a)
  have hf : MapsTo f Z Z := (differentiate h a hu).comp (coordinate h a U)
  let g : Module.End ℂ Z := f.restrict hf
  have hi : Injective g := fun _ _ he=>Subtype.ext ((t_iso h a).1 ((d_iso h a ha).1 (congrArg Subtype.val he)))
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact differentiate h a hu hx
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi ⟨x,hx⟩
  exact ⟨_,coordinate h a U y.prop,congrArg Subtype.val hy⟩

include h in
theorem determines {U Q:Submodule O (Row K r)} (hu:Stable A U) (hq:Stable A Q) (hf:Nearby.Full X Q)
    (hz:grade A 0 U≤grade A 0 Q) : U≤Q := by
  have hp := positive h hq hf
  have step (b:ℚ) (hi:U⊓higher A b≤Q) (hg:grade A b U≤grade A b (Q⊓U)) : U⊓V A b≤Q := by
    rintro x ⟨hx,hv⟩
    let y:complex (V A b) := ⟨x,hv⟩
    obtain ⟨w,hw,he⟩ := hg (in_grade b (x:=y) hx)
    have ht := (BoundaryV.represents y w).mp he.symm
    exact (sub_add_cancel x w.val) ▸ Q.add_mem (hi ⟨U.sub_mem hx hw.2,ht⟩) hw.1
  have zero : U⊓V A 0≤Q := by
    rintro x ⟨hx,hv⟩
    let y:complex (V A 0) := ⟨x,hv⟩
    obtain ⟨w,hw,he⟩ := hz (in_grade 0 (x:=y) hx)
    have ht := (BoundaryV.represents y w).mp he.symm
    exact (sub_add_cancel x w.val) ▸ Q.add_mem (hp ht) hw
  intro x hx
  obtain ⟨b,hb⟩ := (properties h).exhaustive x
  rcases le_total 0 b with hl|hl
  · exact zero ⟨hx,(properties h).decreasing hl hb⟩
  apply descend h (U:=fun R=> U⊓R≤Q) hl zero _ ⟨hx,hb⟩
  intro c _ hc ih
  apply step c ih
  rw [←derivative_iso h c hu hc.ne]
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact in_grade _ ⟨hq (ih ⟨hv,nested h (by linarith) v.prop⟩),hu hv⟩

def raw (L:Submodule ℂ (Gr A 0)) : Submodule O (Row K r) :=
  (L.comap (project (ordered h 0).1)).map (V A 0).subtype
theorem raw_spec (L:Submodule ℂ (Gr A 0)) :
    higher A 0≤raw h L ∧ raw h L≤V A 0 ∧ grade A 0 (raw h L)=L := by
  refine ⟨?_,?_,le_antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨⟨_,(ordered h 0).2 hx⟩,?_,rfl⟩
    let v:complex (V A 0) := ⟨x,(ordered h 0).2 hx⟩
    change gr A 0 v∈L
    rw [(killed v).mpr hx]
    exact L.zero_mem
  · rintro _ ⟨v,_,rfl⟩; exact v.prop
  · rintro _ ⟨x,⟨v,hv,he⟩,rfl⟩
    change gr A 0 ⟨v.val,v.prop⟩∈L at hv
    exact (show (⟨v.val,v.prop⟩:complex (V A 0))=x from Subtype.ext he) ▸ hv
  intro y hy
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective y
  exact in_grade _ ⟨⟨v.val,v.prop⟩,hy,rfl⟩

theorem classify (L:Submodule ℂ (Gr A 0)) : (backward h 0).range ≤ L ↔
    ∃!U:Submodule O (Row K r),Stable A U ∧ Nearby.Full X U ∧ grade A 0 U=L := by
  constructor
  · intro hL
    obtain ⟨hv,hl,he⟩ := raw_spec h L
    let U := generated A (raw h L)
    have hs := stable A (raw h L)
    have hf : Nearby.Full X U := fun v=>by
      obtain ⟨j,hj⟩ := ((properties h).strictWindow 0).full v
      exact ⟨j,generates A _ (hv hj)⟩
    have hU : grade A 0 U=L := by unfold U;rw [exceptional h hv hl,he,sup_eq_left.mpr hL]
    exact ⟨U,⟨hs,hf,hU⟩,fun Q ⟨hq,hf',hh⟩=>le_antisymm (determines h hq hs hf (hh.trans hU.symm).le)
      (determines h hs hq hf' (hU.trans hh.symm).le)⟩
  rintro ⟨U,⟨hs,hf,he⟩,_⟩
  rw [←he,←vanishing h]
  exact grade_le _ (minimal h hs hf)

end d19determ

/-!
## The intermediate differential extension on the germ
-/

section d19cert

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

structure Result : Prop where
  order : ∀x:Row K r,x≠0 → ∃b:ℚ,x∈V A b ∧ x∉higher A b
  localized : generated A (V A 0)=⊤
  intermediate : ∀U:Submodule O (Row K r), Stable A U ∧ Nearby.Full X U ∧ NoQuotients A U ↔ U=middle A
  smallest : ∀U:Submodule O (Row K r),Stable A U → Nearby.Full X U → middle A≤U
  subobjects : ∀U:Submodule O (Row K r),(∀x∈U,∃n:ℕ,X^n • x=0) → U=⊥
  classified : ∀L:Submodule ℂ (Gr A 0), (backward h 0).range ≤ L ↔
    ∃!U:Submodule O (Row K r),Stable A U ∧ Nearby.Full X U ∧ grade A 0 U=L
  vanishing : grade A 0 (middle A)=(backward h 0).range
  nearby : (grade A 0 (middle A)).map (forward h 0)=(N h (0+1)).range
  morphism : ∀(s:ℕ)(B:Sq K s),Specializable B → ∀U:Rect K r s,Horizontal A B U →
    (middle A).map (U.vecMulLinear.restrictScalars O) =
      generated B (BoundaryCyclic.meet (higher B 0) U.vecMulLinear.range)

theorem result : Result h := ⟨fun _=>order h, localized h,intermediate h,fun _=>minimal h,no_supported,
  classify h,vanishing h,image_N h,fun _ _ g _=>morphism h g⟩
def Claims : Prop := ∀(r:ℕ)(A:Sq K r)(h:Specializable A),Result h
theorem verified : Claims := fun _ _=>result

end d19cert

end
end SharpPeriods.BoundaryMinimal
