module

public import PeriodDeligneComplex.Band

@[expose] public section

/-! # Strictness of the differential on a weight grade -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable (F : Filtration P)

/-- Strictness of the graded differential for the filtration induced by F. -/
def Band.Strict (B : Band P) (F : Filtration P) :=
  ∀ k p x, x ∈ B.hi.v → proj P k x=x → C.d x ∈ F.sub p ⊔ B.lo.v →
    ∃ y∈B.hi.v, y∈F.sub p ∧ proj P k y=y ∧ C.d x-C.d y∈B.lo.v

theorem Face.strict_iff (H : Face P) : H.base.Strict F ↔
    ∀ k p x, x ∈ H.v → DeligneComplex.proj P k x=x → C.d x∈F.sub p →
      ∃ y∈H.v, y∈F.sub p ∧ DeligneComplex.proj P k y=y ∧ C.d y=C.d x := by
  constructor
  · intro h k p x hx he hd
    obtain ⟨y,hy,hf,hh,ht⟩ := h k p x hx he (Submodule.mem_sup_left hd)
    exact ⟨y,hy,hf,hh,(sub_eq_zero.mp ht).symm⟩
  intro h k p x hx he hd
  change C.d x ∈ F.sub p ⊔ ⊥ at hd
  rw [sup_bot_eq] at hd
  obtain ⟨y,hy,hf,hh,ht⟩ := h k p x hx he hd
  exact ⟨y,hy,hf,hh,sub_eq_zero.mpr ht.symm⟩

theorem strict_iff : (Face.top P).base.Strict F ↔ F.Strict := by
  rw [Face.strict_iff]
  constructor
  · intro h p k x hx he
    obtain ⟨y,_,hy,_,hd⟩ := h k p x Submodule.mem_top hx he
    exact ⟨y,hy,hd⟩
  intro h k p x _ hx he
  cases k with
  | negSucc n =>
    exact ⟨x,Submodule.mem_top,by rw [← hx]; exact (F.sub p).zero_mem,hx,rfl⟩
  | ofNat k =>
    obtain ⟨y,hy,hd⟩ := h p k x hx he
    exact ⟨P.part k y,Submodule.mem_top,F.part k p hy,P.idem k y,by
      change P.part k x=x at hx
      rw [P.succ,hd,← P.succ,hx]⟩

variable {L H : Face P} (e : L.v ≤ H.v)

theorem inc_strict (h : (H.grade L).Strict F) (k p : ℤ) (x : L.base.coh k)
    (hx : inc e k x ∈ H.base.Hodge k F p) :
    ∃ y ∈ L.base.Hodge k F p, inc e k y=inc e k x := by
  obtain ⟨w,hw,ew⟩ := hx
  change w.val ∈ F.sub p at hw
  have hh : (H.grade L).cls k ((restriction L H k).z w)=0 := by
    change res L H k (H.base.cls k w)=0
    rw [ew,← LinearMap.mem_ker,center_exact e k]
    exact ⟨x,rfl⟩
  obtain ⟨v,hv,hg,hd⟩ := (H.grade L).exact_hom (k-1) k (by omega) _ hh
  change w.val-C.d v ∈ L.v at hd
  have hd' : C.d v ∈ F.sub p ⊔ L.v := by
    rw [show C.d v=w.val-(w.val-C.d v) by abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hd)
  obtain ⟨t,ht,hf,hu,et⟩ := h _ _ _ hv hg hd'
  have hv' : w.val-C.d t ∈ L.v := by
    rw [show w.val-C.d t=(w.val-C.d v)+(C.d v-C.d t) by abel]
    exact L.v.add_mem hd et
  have eq := up P (k-1) t
  rw [hu,sub_add_cancel] at eq
  let b := L.base.lift k (w.val-C.d t) hv'
    (by rw [map_sub,H.closed,C.square,sub_self]; exact Submodule.zero_mem _)
    (by rw [map_sub,H.base.degree,← eq])
  refine ⟨_,⟨b,(F.sub p).sub_mem hw (F.diff p hf),rfl⟩,?_⟩
  rw [← ew]
  exact ((H.equal k _ _).mpr ⟨t,ht,show w.val-(w.val-C.d t)=_ by abel⟩).symm

include e in
theorem res_strict (h : L.base.Strict F) (k p : ℤ) (x : H.base.coh k)
    (hx : res L H k x ∈ (H.grade L).Hodge k F p) :
    ∃ y ∈ H.base.Hodge k F p, res L H k y=res L H k x := by
  obtain ⟨w,hw,ew⟩ := hx
  have hh : L.base.cls (k+1) ((connecting L H k (k+1) rfl).z w)=0 := by
    change conn L H k (k+1) rfl ((H.grade L).cls k w)=0
    rw [ew,← LinearMap.mem_ker,right_exact e k (k+1) rfl]
    exact ⟨x,rfl⟩
  obtain ⟨z,hz,hg,hd⟩ := L.primitive (k+1) _ rfl hh
  change C.d z=C.d w.val at hd
  obtain ⟨t,ht,hf,hu,et⟩ := (Face.strict_iff F L).mp h k p z hz hg (by rw [hd]; exact F.diff p hw)
  let b := H.base.lift k (w.val-t) (H.v.sub_mem ((H.grade L).high k w) (e ht))
    (by rw [map_sub,et,hd,sub_self];exact Submodule.zero_mem _) (by rw [map_sub,(H.grade L).degree,hu])
  refine ⟨_,⟨b,(F.sub p).sub_mem hw hf,rfl⟩,?_⟩
  rw [← ew]
  exact (((H.grade L).equal k _ _).mpr ⟨0,H.v.zero_mem,by
    change w.val-(w.val-t)-C.d 0 ∈ L.v
    rw [map_zero,sub_zero,sub_sub_cancel]; exact ht⟩).symm

end SharpPeriods.DeligneComplex


end

/-! ## Strictness propagates from the weight grades -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

variable (F : Filtration P) {H L : Face P}

theorem induct_strict (e : L.v ≤ H.v) (lo : L.base.Strict F) (hi : (H.grade L).Strict F)
    (hc : ∀ k p v, conn L H k (k+1) rfl v ∈ L.base.Hodge (k+1) F p →
      ∃ u∈(H.grade L).Hodge k F p, conn L H k (k+1) rfl u = conn L H k (k+1) rfl v) :
    H.base.Strict F := by
  apply (Face.strict_iff F H).mpr
  intro k p x hx ex hd
  obtain ⟨y,hy,fy,ey,dy⟩ := hi k p x hx ex (Submodule.mem_sup_left hd)
  let z := (H.grade L).lift k (x-y) (H.v.sub_mem hx hy)
    (by rw [map_sub];exact dy) (by rw [map_sub,ex,ey])
  let c := connecting L H k (k+1) rfl
  have hf : (c.z z).val∈F.sub p := by
    change C.d (x-y) ∈ F.sub p
    rw [map_sub]; exact (F.sub p).sub_mem hd (F.diff p fy)
  obtain ⟨_,⟨w,fw,rfl⟩,ew⟩ := hc k p ((H.grade L).cls k z) ⟨c.z z,hf,rfl⟩
  have ev : L.base.cls (k+1) (c.z z - c.z w) = 0 := by
    rw [map_sub,sub_eq_zero]; exact ew.symm
  obtain ⟨v,hv,gv,dv⟩ := L.primitive (k+1) _ rfl ev
  change C.d v = C.d (x-y) - C.d w.val at dv
  obtain ⟨u,hu,fu,gu,du⟩ := (Face.strict_iff F L).mp lo k p v hv gv
    (by rw [dv]; exact (F.sub p).sub_mem hf (F.diff p fw))
  refine ⟨y+w.val+u,H.v.add_mem (H.v.add_mem hy ((H.grade L).high k w)) (e hu),
    (F.sub p).add_mem ((F.sub p).add_mem fy fw) fu,?_,?_⟩
  · rw [map_add,map_add,ey,(H.grade L).degree,gu]
  rw [map_add,map_add,du,dv,map_sub]
  abel

end SharpPeriods.DeligneComplex
