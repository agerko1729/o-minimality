module

public import PeriodPureReality.Overlap

@[expose] public section

/-! # No nonzero closed holomorphic one-form has entirely real periods on a compact atlas. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PureReality
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram

open AlgebraicBundleSheet
open scoped AffineRings
variable {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
    {Y : Type} [TopologicalSpace Y] {U : Cech.Cover Y m} {A : Set Y}
    (T : U.Atlas A S.space)

abbrev real := starSite (AlgebraicBundleDiagram.full S.space) S.square (DeligneCech.defined m).real 1
def Smooth := ∀i : Cech.Index m,Cech.level i=0 → Algebra.Smooth ℂ (S.R i)

include T in
theorem detect [CompactSpace Y] (hs : Smooth S)
    (z : S.absolute.Z) (p : S.abs.grade.part 1 z.val=z.val) (d : z.val∈PureForms.forms S.abs 1)
    (x : S.abs.H 1) (hx : S.absolute.cls z=x.val)
    (hr : (real S).bar (S.graded E 1 x)=S.graded E 1 x) : z=0 := by
  obtain ⟨v,hv⟩ := primitive S E (DeligneCech.defined m).real 1 x z hx hr
  have h : Compatible (node S E v) := by
    intro j y
    rw [←point]
    change ((complex S E).d v j 0 _).im=0
    rw [←hv,d j 0 (by norm_num),AlgebraicBundleCompare.zero,Complex.zero_im]
  obtain ⟨u,hu⟩ := glue T _ h
  have c (i : Cech.Index m) (hi : Cech.level i=0) :
      (∀t,PurePotential.Regular (u ∘ T.map i) t) ∧ (IsLocallyConstant u → z.val i 1=0) := by
    have := hs i hi
    have q : PurePeriods.Potential (E i) (z.val i 1) (u ∘ T.map i) := by
      intro σ
      rw [hv,edge S E v i hi,Complex.sub_im,←hu i hi,←hu i hi]
      rfl
    have a := PurePeriods.affine (E i) _ _ (closed S z i hi) q
    exact ⟨a.1,fun h' => a.2 (h'.comp_continuous (T.map i).continuous)⟩
  have k : IsLocallyConstant u := by
    refine PurePotential.Regular.constant fun y => ?_
    obtain ⟨i,hi,w,rfl⟩ := lift T y
    exact ((c i hi).1 w).map (T.map i).continuous (embedding T hi).isOpenMap
  apply Subtype.ext
  funext i n
  change Cech.Index m at i
  have a := congrFun (congrFun p i) n
  change (if n+Cech.level i=1 then z.val i n else 0)=z.val i n at a
  change z.val i n=0
  by_cases b : n=0
  · subst n; exact d i 0 (by norm_num)
  by_cases e : n+Cech.level i=1
  · have g : n=1 := by omega
    subst n
    exact (c i (by omega)).2 k
  exact a.symm.trans (ite_eq_right e)

include T in
theorem vanish [CompactSpace Y] (hs : Smooth S) (x : S.abs.H 1) (h : x∈PureForms.F S.abs 1 1)
    (hr : (real S).bar (S.graded E 1 x)=S.graded E 1 x) : x=0 := by
  obtain ⟨z,p,d,hz⟩ := ((PureForms.filtration S.abs).mem 1 1 x).mp h
  rw [detect S E T hs z p d x hz hr,map_zero] at hz
  exact Subtype.ext hz.symm


theorem disjoint_of_real {V : Type} [AddCommGroup V] [Module ℂ V] (c : Conjugation V)
    (M : Submodule ℂ V) (h : ∀x∈M,c.bar x=x → x=0) : Disjoint M (M.comap c.bar) := by
  refine Submodule.disjoint_def.mpr fun x hx hy => ?_
  have e := h (x+c.bar x) (M.add_mem hx hy) (by rw [map_add,c.invol,add_comm])
  have n : c.bar x = -x := eq_neg_of_add_eq_zero_right e
  have a := h (Complex.I • x) (M.smul_mem _ hx) (by rw [map_smulₛₗ,n]; simp)
  exact (smul_eq_zero.mp a).resolve_left Complex.I_ne_zero

abbrev step := (PureForms.F S.abs 1 1).map (S.graded E 1)

include T in
theorem disjoint [CompactSpace Y] (hs : Smooth S) :
    Disjoint (step S E) ((step S E).comap (real S).bar) := by
  refine disjoint_of_real _ _ ?_
  rintro _ ⟨x,hx,rfl⟩ hr
  rw [vanish S E T hs x hx hr,map_zero]

end SharpPeriods.PureReality
