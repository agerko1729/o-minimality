module

public import PeriodPureTwoRows.Coordinates

@[expose] public section

/-! # A strictness criterion for two affine charts on a curve -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureTwoRows PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule

variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)

open PureForms
abbrev deriv (i : PureSpan.I) := DeRham.d K (A.ring i) 0

structure Degenerate : Prop where
  absolute : Absolute A
  curve : Curve A
  constants : ∀ z : Pair A 0,diff A 0 z = 0 → deriv A west z.1 = 0 ∧ deriv A east z.2 = 0
  exacts : ∀ z,∃w,diff A 1 w = deriv A joint z

theorem vert (x : (S A).rel.E) (i) :
    (S A).block.d x i 1 = (Cech.shape 2).sign i • deriv A i (x i 0) := by
  rw [Block.vert,Pi.smul_apply];rfl

variable {A} (H : Degenerate A)
include H

theorem row_primitive (x : (S A).rel.E) (h : (S A).rel.d x ∈ forms (S A) 1) :
    ∃v,drow (S A) 1 v = row (S A) 1 ((S A).block.d x) := by
  have eq : (S A).block.d x joint 0 + (S A).block.h x joint 0 = 0 := h joint 0 (by omega)
  have hz : x ∈ forms (S A) 0 := by rw [full _ le_rfl];trivial
  rw [vertical _ _ hz joint 0 (by omega),zero_add,PureSpan.horizontal] at eq
  obtain ⟨a,b⟩ := H.constants (x west 0,x east 0) eq
  obtain ⟨t,e⟩ := H.exacts (x joint 0)
  let s := (Cech.shape 2).sign joint
  refine ⟨s • pack A 1 t 0,ext_row A 1 H.absolute ?_ ?_⟩
  · rw [start]
    change 0 = ((S A).block.d x west 1,(S A).block.d x east 1)
    rw [vert,vert,a,b,smul_zero,smul_zero];rfl
  rw [map_smul,map_smul,finish,PureTwoRows.first,e]
  exact (vert A x joint).symm

theorem Degenerate.strict : (filtration (S A)).Strict := by
  intro j k x _ h
  change (S A).rel.d x ∈ forms (S A) j at h
  by_cases a : j ≤ 0
  · exact ⟨x,show x ∈ forms (S A) j by rw [full _ a];trivial,rfl⟩
  by_cases b : 1<j
  · refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [map_zero]
    funext i n
    by_cases t : 1<n
    · exact (H.curve i n t).elim _ _
    exact (h i n (by omega)).symm
  have : j=1 := by omega
  subst j
  obtain ⟨v,e⟩ := row_primitive H x h
  let y := place (S A) 1 (v + row (S A) 1 x)
  have hy : y ∈ forms (S A) 1 := PureGraded.high (S A) 1 _
  refine ⟨y,hy,?_⟩
  have t : row (S A) 1 ((S A).rel.d y) = row (S A) 1 ((S A).rel.d x) := by
    rw [row_diff _ hy,←drow_eq,read_place,map_add,e,drow_eq,←map_add];rfl
  funext i n
  rcases n with _ | _ | n
  · exact (differential _ _ _ hy i 0 (by omega)).trans (h i 0 (by omega)).symm
  · exact congrFun t i
  exact (H.curve i _ (by omega)).elim _ _

end SharpPeriods.PureHyperelliptic
end

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureTwoRows PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule

variable {K : Type} [CommRing K] (A : Covering 2 K)


variable {R L : Type} [CommRing R] [CommRing L] [Algebra K R] [Algebra K L]
  {f g : R →ₐ[K] L} (B : Charts A f g)

include B in
theorem of_charts
    (h : ∀n,1<n → Subsingleton (Omega K R n) ∧ Subsingleton (Omega K L n))
    (c : ∀ x y,pull f 0 x = pull g 0 y → DeRham.d K R 0 x = 0 ∧ DeRham.d K R 0 y = 0)
    (t : ∀ z,∃ x y,pull g 1 y-pull f 1 x = DeRham.d K L 0 z) : Degenerate A := by
  refine ⟨B.absolute,B.curve h,?_,?_⟩
  · rintro ⟨x,y⟩ e
    have a : pull (u A) 0 x = pull (v A) 0 y := Eq.symm (sub_eq_zero.mp e)
    obtain ⟨w,l⟩ := c (pullIso B.w 0 x) (pullIso B.e 0 y) (by rw [←B.uw,←B.ve,a])
    have ew := pull_d B.w.toAlgHom 0 x
    have ee := pull_d B.e.toAlgHom 0 y
    exact ⟨(pullIso B.w 1).injective (ew.trans (w.trans (map_zero _).symm)),
      (pullIso B.e 1).injective (ee.trans (l.trans (map_zero _).symm))⟩
  intro z
  obtain ⟨x,y,e⟩ := t (pullIso B.j 0 z)
  refine ⟨((pullIso B.w 1).symm x,(pullIso B.e 1).symm y),(pullIso B.j 1).injective ?_⟩
  rw [PureTwoRows.diff,map_sub,B.uw,B.ve,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,e]
  exact (pull_d B.j.toAlgHom 0 z).symm

end SharpPeriods.PureHyperelliptic
