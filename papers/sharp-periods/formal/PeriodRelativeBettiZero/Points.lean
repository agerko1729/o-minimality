module

public import PeriodRelativeBettiScalar

@[expose] public section

/-!
# Vertices and edges in ordinary relative singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Set
open Relative (points generator)
open scoped Simplicial Classical

variable (P : SSetPair.{0}) (R : Type) [CommRing R]
abbrev vertex := points P 0
abbrev edge := points P 1
abbrev endAt (i : Fin 2) (a : edge P) : vertex P := P.right.δ i a
abbrev marked := range (P.hom.app (op ⦋0⦌))
abbrev complex := Relative.complex P R
abbrev part := (complex P R).sc 0
abbrev zeroth := (complex P R).homology 0
abbrev spot (n : ℕ) (x : points P n) := generator P R n x (1:R)

theorem ext {M : Type} [AddCommGroup M] [Module R M] (n : ℕ)
    {f g : (complex P R).X n →ₗ[R] M} (h : ∀ x, f (spot P R n x) = g (spot P R n x)) : f = g := by
  let e := Relative.equivalence P R n
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := by
    refine Finsupp.lhom_ext fun x c => ?_
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    congr 1
    change f (Relative.encode P R n _) = g (Relative.encode P R n _)
    rw [Relative.encoded]
    exact h x.val
  refine LinearMap.ext fun a => ?_
  obtain ⟨b,rfl⟩ := e.surjective a
  exact LinearMap.congr_fun he b

def close : (complex P R).X 0 →ₗ[R] Kronecker.Closed (part P R) :=
  LinearMap.codRestrict _ LinearMap.id fun x => by
    change (complex P R).d 0 _ x = 0
    rw [(complex P R).shape _ _ (by simp)]
    rfl

def cls : (complex P R).X 0 →ₗ[R] zeroth P R := (Kronecker.cls (part P R)).comp (close P R)

theorem onto : Function.Surjective (cls P R) := by
  intro x
  obtain ⟨a,rfl⟩ := Kronecker.onto (part P R) x
  exact ⟨a.val,rfl⟩

theorem zero_iff (x : (complex P R).X 0) : cls P R x = 0 ↔ x ∈ ((complex P R).d 1 0).hom.range := by
  refine (Kronecker.cls_zero (part P R) (close P R x)).trans ?_
  change x ∈ ((complex P R).d ((ComplexShape.down ℕ).prev 0) 0).hom.range ↔ _
  rw [show (ComplexShape.down ℕ).prev 0 = 1 from ComplexShape.prev_eq' _ (by simp)]

def point (x : vertex P) := cls P R (spot P R 0 x)

theorem dies {x : vertex P} (hx : x ∈ marked P) : point P R x = 0 := by
  rw [point,spot,Relative.killed _ _ _ hx]
  exact map_zero _

theorem border (x : edge P) :
    (complex P R).d 1 0 (spot P R 1 x) = spot P R 0 (endAt P 0 x) - spot P R 0 (endAt P 1 x) := by
  have h : generator P R 1 x ≫ (complex P R).d 1 0 =
      generator P R 0 (endAt P 0 x) - generator P R 0 (endAt P 1 x) := by
    unfold generator Relative.project
    rw [Category.assoc,(P.chainComplexπ _).comm,← Category.assoc,SSet.ιChainComplex_d,Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  exact ConcreteCategory.congr_hom h (1:R)

theorem ends (x : edge P) : point P R (endAt P 0 x) = point P R (endAt P 1 x) := by
  apply sub_eq_zero.mp
  rw [point,point,← map_sub,← border]
  exact (zero_iff P R _).mpr ⟨_,rfl⟩

end SharpPeriods.RelativeBetti.Zero
