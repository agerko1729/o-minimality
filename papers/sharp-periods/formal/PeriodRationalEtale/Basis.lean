module

public import Mathlib.RingTheory.Etale.Field
public import PeriodSpecializationFree.Theorem

@[expose] public section

/-!
# Bases specialize away from the generic denominator
-/

namespace SharpPeriods.RationalEtale

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Generic bases of an unramified finite type algebra
-/

section eBasis

open scoped Classical TensorProduct
open SpecializationFree
variable (A R : Type) [CommRing A] [CommRing R] [Algebra A R]

theorem rank [IsDomain A] [Algebra.FiniteType A R] [Algebra.FormallyUnramified A R] : BoundedRank A R := by
  let L := FractionRing A
  let T := L ⊗[A] R
  have : Module.Finite L T := Algebra.FormallyUnramified.finite_of_free L T
  exact generic_rank L T ((TensorProduct.mk A L R) 1)

theorem generators [Algebra.FiniteType A R] : ∃ (k : ℕ) (d : Fin k → R →+ R), Leibniz A d ∧ Generated A d := by
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp (inferInstance : Algebra.FiniteType A R)
  let e := Fintype.equivFin ↥s
  let d := fun i => AddMonoidHom.mulLeft (f (MvPolynomial.X (e.symm i)))
  refine ⟨_,d,fun _ _ _ => ⟨0,?_⟩,1,fun _ => 1,fun P h hp => ?_⟩
  · rw [zero_smul,zero_add]
    exact Algebra.mul_smul_comm _ _ _
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := hf x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq,f.commutes,Algebra.algebraMap_eq_smul_one]
    exact P.smul_mem _ (h 0)
  | add p q hp hq => rw [map_add]; exact P.add_mem hp hq
  | mul_X p i ih =>
    rw [map_mul,mul_comm]
    simpa [d] using hp (e i) ih

structure Basis where
  degree : ℕ
  elem : Fin degree → R
  det : A
  ne : det ≠ 0
  li : LinearIndependent A elem
  clear : ∀ x : R, ∃ (k : ℕ) (v : Fin degree → A), det^k • x = ∑ i, v i • elem i

theorem basis [IsDomain A] [Algebra.FiniteType A R] [Algebra.FormallyUnramified A R] : Nonempty (Basis A R) := by
  obtain ⟨_,_,hd,hg⟩ := generators A R
  obtain ⟨a,ha,k,v,hv,he⟩ := generic_basis hd hg (rank A R)
  refine ⟨⟨k,v,a,ha,hv,fun x => ?_⟩⟩
  obtain ⟨l,hl⟩ := he x
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hl
  exact ⟨l,u,hu.symm⟩

end eBasis

/-!
## Bases specialize away from the generic denominator
-/

section eSpec

open scoped Classical TensorProduct
namespace Basis
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (B : Basis A R)
  (K : Type) [Field K] [Algebra A K]

abbrev sum := Fintype.linearCombination A B.elem
def coord (x : R) (i : Fin B.degree) : K :=
  algebraMap A K ((B.clear x).choose_spec.choose i) / algebraMap A K B.det ^ (B.clear x).choose

variable {K} (h : algebraMap A K B.det ≠ 0)
include h

theorem spec {x : R} {k : ℕ} {u : Fin B.degree → A} (hx : B.det^k • x = B.sum u) (i) :
    algebraMap A K B.det ^ k * B.coord K x i = algebraMap A K (u i) := by
  let l := (B.clear x).choose
  let v := (B.clear x).choose_spec.choose
  have hy : B.det^l • x = B.sum v := (B.clear x).choose_spec.choose_spec
  have he : B.det^k • v = B.det^l • u := by
    apply B.li.fintypeLinearCombination_injective
    change B.sum _ = B.sum _
    rw [map_smul,map_smul,← hx,← hy,smul_comm]
  have hh := congrArg (algebraMap A K) (congrFun he i)
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_pow] at hh
  rw [coord,← mul_div_assoc,hh,mul_div_cancel_left₀ _ (pow_ne_zero l h)]

theorem coord_add (x y : R) : B.coord K (x+y) = B.coord K x + B.coord K y := by
  obtain ⟨k,u,hx⟩ := B.clear x
  obtain ⟨l,v,hy⟩ := B.clear y
  change _ = B.sum u at hx
  change _ = B.sum v at hy
  have he : B.det^(k+l) • (x+y) = B.sum (B.det^l • u + B.det^k • v) := by
    rw [map_add,map_smul,map_smul,← hx,← hy,smul_add,pow_add,mul_smul,mul_smul,smul_comm (B.det^k)]
  funext i
  apply mul_left_cancel₀ (pow_ne_zero (k+l) h)
  rw [B.spec h he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow,← B.spec h hx,← B.spec h hy,pow_add]
  ring

theorem coord_smul (a : A) (x : R) : B.coord K (a • x) = a • B.coord K x := by
  obtain ⟨k,u,hx⟩ := B.clear x
  change _ = B.sum u at hx
  have he : B.det^k • a • x = B.sum (a • u) := by rw [map_smul,← hx,smul_comm]
  funext i
  apply mul_left_cancel₀ (pow_ne_zero k h)
  rw [B.spec h he,Pi.smul_apply,smul_eq_mul,map_mul,← B.spec h hx,Pi.smul_apply,Algebra.smul_def,mul_left_comm]

def linear : R →ₗ[A] (Fin B.degree → K) where
  toFun := B.coord K
  map_add' := B.coord_add h
  map_smul' := B.coord_smul h

theorem coord_elem (i : Fin B.degree) : B.linear h (B.elem i) = Pi.single i 1 := by
  have he : B.det^0 • B.elem i = B.sum (Pi.single i 1) := by
    simp [sum,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  funext j
  have hj := B.spec h he j
  change B.coord K (B.elem i) j = _
  simpa [Pi.single_apply,apply_ite] using hj

theorem change {T : Type} [AddCommGroup T] [Module A T] [Module K T] [IsScalarTower A K T]
    (f : R →ₗ[A] T) (hf : IsBaseChange K f) : Bijective (Fintype.linearCombination K (f ∘ B.elem)) := by
  let p := Fintype.linearCombination K (f ∘ B.elem)
  let g := hf.lift (B.linear h)
  have ge (i) : g (f (B.elem i)) = Pi.single i 1 :=
    (DFunLike.congr_fun (hf.lift_comp _) _).trans (B.coord_elem h i)
  have hg : LeftInverse g p := by
    intro x
    simp only [p,Fintype.linearCombination_apply,comp_apply,map_sum,map_smul,ge,← Pi.single_smul,smul_eq_mul,mul_one,
      Finset.univ_sum_single]
  refine ⟨hg.injective, LinearMap.range_eq_top.mp (top_unique fun x _ => ?_)⟩
  change x ∈ p.range
  refine hf.inductionOn x (fun y => ?_) (fun a _ ha => p.range.smul_mem a ha) (fun _ _ => p.range.add_mem)
  obtain ⟨k,u,he⟩ := B.clear y
  have he' := congrArg f he
  simp only [map_sum,map_smul,← IsScalarTower.algebraMap_smul (R := A) K,map_pow] at he'
  have hs : algebraMap A K B.det ^ k • f y ∈ p.range := ⟨fun i => algebraMap A K (u i),he'.symm⟩
  simpa [pow_ne_zero _ h] using p.range.smul_mem (algebraMap A K B.det ^ k)⁻¹ hs

end Basis

end eSpec

end
end SharpPeriods.RationalEtale
