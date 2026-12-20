module

public import PeriodPureGraded
public import PeriodRelativeBetti.Split

@[expose] public section

/-! # The subquotient of the first page surviving in cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureRank
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration PureGraded
attribute [local instance] stepsAdd stepsModule
variable {C : System} {P : Grade C} (F : Filtration P) (k : ℕ) (p : ℤ)

def LiftAt := ∀x,Closed F k p x → ∃y:C.Z,P.part k y.val=y.val ∧ x-y.val∈F.sub (p+1)

theorem lifting : LiftAt F k p ↔ Surjective (edge F k p) := by
  constructor
  · intro h z
    obtain ⟨x,rfl⟩ := (boundaries F k p).mkQ_surjective z
    have hx : Closed F k p x.val := x.prop
    obtain ⟨w,hw,he⟩ := h x.val hx
    have g : w.val ∈ F.sub p := by
      rw [←sub_sub_self x.val w.val]
      exact (F.sub p).sub_mem hx.step (F.down (by omega) he)
    let y : cycles F k p := ⟨w,hw,g⟩
    have eq : x-forget F k p y ∈ boundaries F k p :=
      (boundary ..).mpr ⟨0,Submodule.zero_mem _,by rw [map_zero,sub_zero];exact he⟩
    refine ⟨y,Eq.symm (sub_eq_zero.mp ?_)⟩
    change (boundaries F k p).mkQ _ - (boundaries F k p).mkQ _ = 0
    rw [←map_sub,←LinearMap.mem_ker,Submodule.ker_mkQ]
    exact eq
  intro h x hx
  let a:cocycles F k p:=⟨x,hx⟩
  obtain ⟨y,hy⟩:=h ((boundaries F k p).mkQ a)
  have t:a-forget F k p y∈boundaries F k p:=by
    rw [←Submodule.ker_mkQ (boundaries F k p),LinearMap.mem_ker,map_sub,←hy];exact sub_self _
  obtain ⟨b,_,hb⟩:=(boundary F k p _).mp t
  let z:C.Z:=⟨C.d b,C.square b⟩
  refine ⟨P.z k (y.val+z),P.idem _ _,?_⟩
  change x-P.part k (y.val.val+C.d b)∈_
  rw [←hx.degree,←map_sub,sub_add_eq_sub_sub]
  exact F.part _ _ hb

theorem factors : (edge F k p).ker≤(leading F k p).ker:=by
  intro x hx
  obtain ⟨y,_,e⟩:=(edge_zero F k p _).mp hx
  let z : C.Z := ⟨x.val.val-C.d y, by change C.d _=0;rw [map_sub,C.square,sub_zero];exact x.val.prop⟩
  have g : C.cls x.val = C.cls z := (C.equality _ _).mpr ⟨y,(sub_sub_self ..).symm⟩
  change (next F k p).mkQ _=0
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨z,e,congrArg (P.at' k) g.symm⟩

abbrev surviving := (edge F k p).range

theorem quotient : ∃g:surviving F k p →ₗ[ℂ] Piece F k p,Surjective g ∧
    g.comp (edge F k p).rangeRestrict=leading F k p := by
  obtain ⟨g,hg⟩:=RelativeBetti.Principal.through _ _ (factors F k p)
  refine ⟨g,fun x=>?_,hg⟩
  obtain ⟨y,rfl⟩:= all_leading F k p x
  exact ⟨_,DFunLike.congr_fun hg y⟩

variable [FiniteDimensional ℂ (Page F k p)]

theorem finite : FiniteDimensional ℂ (Piece F k p) := by
  obtain ⟨g,hg,_⟩:=quotient F k p
  exact Module.Finite.of_surjective g hg

theorem lower : Module.finrank ℂ (Piece F k p) ≤ Module.finrank ℂ (surviving F k p) := by
  obtain ⟨g,hg,_⟩:=quotient F k p
  exact LinearMap.finrank_le_finrank_of_surjective hg

theorem bound : Module.finrank ℂ (Piece F k p) ≤ Module.finrank ℂ (Page F k p) :=
  (lower F k p).trans (Submodule.finrank_le _)

theorem enough (h : Module.finrank ℂ (Page F k p) ≤ Module.finrank ℂ (Piece F k p)) : LiftAt F k p := by
  apply (lifting F k p).mpr
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le _).antisymm (h.trans (lower F k p))))

end SharpPeriods.PureRank
