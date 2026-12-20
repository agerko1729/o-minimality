module

public import PeriodPureTwoRows.Pair

@[expose] public section

/-! # Kernels and cokernels on the two charts -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwoRows
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]

local instance overlapAdd : AddCommGroup (Overlap A n) := inferInstance
local instance overlapModule : Module ℂ (Overlap A n) := inferInstance
local instance pairAdd : AddCommGroup (Pair A n) := inferInstance
local instance pairModule : Module ℂ (Pair A n) := inferInstance
local instance lowAdd (k) : AddCommGroup (kernel (S A) k n) := kernelAdd (S A) k n
local instance lowModule (k) : Module ℂ (kernel (S A) k n) := kernelModule (S A) k n

/-- Coordinates in which the row differential is a specified linear map. -/
structure Model (f : U →ₗ[ℂ] V) where
  absolute : Absolute A
  charts : Pair A n ≃ₗ[ℂ] U
  overlap : Overlap A n ≃ₗ[ℂ] V
  natural : ∀x,overlap (diff A n x) = f (charts x)

namespace Model
variable {A n} {f : U →ₗ[ℂ] V} (M : Model A n f)

def left : kernel (S A) n n →ₗ[ℂ] f.ker :=
  (M.charts.toLinearMap.comp ((pair A n).comp (kernel (S A) n n).subtype)).codRestrict _ fun x => by
    change f (M.charts (pair A n x.val)) = 0
    rw [←M.natural,((low A n M.absolute x.val).mp x.prop).2,map_zero]

theorem onto_left : Surjective M.left := by
  intro x
  let z := M.charts.symm x.val
  have eq : diff A n z = 0 := M.overlap.injective (by
    rw [M.natural,LinearEquiv.apply_symm_apply,map_zero]; exact x.prop)
  have h : pack A n z 0 ∈ kernel (S A) n n :=
    (low A n M.absolute _).mpr ⟨last A n _ _,by rw [first,eq]⟩
  refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
  change M.charts (pair A n (pack A n z 0)) = x.val
  rw [first,LinearEquiv.apply_symm_apply]

theorem ker_left : (image (S A) n n).mkQ.ker = M.left.ker := by
  rw [Submodule.ker_mkQ]
  apply Submodule.ext
  intro x
  change (∃ z,drow (S A) n z = x.val) ↔ M.left x = 0
  constructor
  · rintro ⟨z,h⟩;apply Subtype.ext
    change M.charts (pair A n x.val) = 0
    rw [←h,start,map_zero]
  intro hx
  have e : M.charts (pair A n x.val) = 0 := congrArg Subtype.val hx
  refine ⟨0,?_⟩
  rw [map_zero]
  apply ext_row A n M.absolute
  · apply M.charts.injective;rw [e,map_zero,map_zero]
  rw [((low A n M.absolute _).mp x.prop).1,map_zero]

def sections : Horizontal (S A) n n ≃ₗ[ℂ] f.ker :=
  identify _ _ (image (S A) n n).mkQ_surjective M.onto_left M.ker_left

theorem sections_eq (x) : M.sections ((image (S A) n n).mkQ x) = M.left x :=
  identify_eq ..

def right : kernel (S A) (n+1) n →ₗ[ℂ] (V ⧸ f.range) :=
  f.range.mkQ.comp (M.overlap.toLinearMap.comp ((meet A n).comp (kernel (S A) (n+1) n).subtype))

theorem onto_right : Surjective M.right := by
  intro x
  obtain ⟨v,rfl⟩ := f.range.mkQ_surjective x
  let t := M.overlap.symm v
  have h : pack A n 0 t ∈ kernel (S A) (n+1) n := (high A n M.absolute _).mpr (first ..)
  refine ⟨⟨_,h⟩,?_⟩
  change f.range.mkQ (M.overlap (meet A n (pack A n 0 t))) = f.range.mkQ v
  rw [last,LinearEquiv.apply_symm_apply]

theorem ker_right : (image (S A) (n+1) n).mkQ.ker = M.right.ker := by
  rw [Submodule.ker_mkQ,right,LinearMap.ker_comp,Submodule.ker_mkQ]
  apply Submodule.ext
  intro x
  change (∃ z,drow (S A) n z = x.val) ↔ ∃u,f u=M.overlap (meet A n x.val)
  constructor
  · rintro ⟨z,h⟩
    exact ⟨M.charts (pair A n z),by rw [←h,finish,M.natural]⟩
  rintro ⟨u,h⟩
  refine ⟨pack A n (M.charts.symm u) 0,ext_row A n M.absolute ?_ ?_⟩
  · rw [start,(high A n M.absolute _).mp x.prop]
  apply M.overlap.injective
  rw [finish,first,M.natural,LinearEquiv.apply_symm_apply,h]

def obstruction : Horizontal (S A) (n+1) n ≃ₗ[ℂ] (V ⧸ f.range) :=
  identify _ _ (image (S A) (n+1) n).mkQ_surjective M.onto_right M.ker_right

theorem obstruction_eq (x) : M.obstruction ((image (S A) (n+1) n).mkQ x) = M.right x :=
  identify_eq ..

end Model
end SharpPeriods.PureTwoRows
