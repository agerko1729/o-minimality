module

public import PeriodCartan.Coherent
public import PeriodSheaves.Grading

@[expose] public section

/-!
# Finiteness on algebraic affine charts of projective space
-/

namespace SharpPeriods.Sheaves

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Surjectivity of the projective section map
-/

section Reach

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Sheaf.Graded

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)]
  [∀ i, IsScalarTower A (Poly ι A) (V i)] {F : Sheaf A V} (W : F.Graded) (i : Face ι)

theorem mem_read (x : V i) : x ∈ (W.read i).range ↔
    ∃ k : ℕ, ∃ z ∈ W.parts.piece (k*i.val.card : ℕ), z i = prod A i ^ k • x := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨k,z,hz,rfl⟩ := W.represent i y
    exact ⟨k,z,hz,(W.clear i k z hz).symm⟩
  · rintro ⟨k,z,hz,he⟩
    exact ⟨W.fraction i k z hz,(F.product_bijective (le_refl i) k).1 ((W.clear i k z hz).trans he)⟩

theorem next {x y : V i} (hx : x ∈ (W.read i).range) {p : Poly ι A} (hp : p ∈ Coherent.forms ι A i.val.card)
    (he : p • x = prod A i • y) : y ∈ (W.read i).range := by
  obtain ⟨k,z,hz,heq⟩ := (W.mem_read i x).mp hx
  refine (W.mem_read i y).mpr ⟨k+1,p • z,?_,?_⟩
  · rw [add_mul,one_mul,Nat.cast_add,add_comm]
    exact W.parts.mul hp hz
  · rw [Pi.smul_apply,heq,smul_comm,he,pow_succ,mul_smul]

theorem unscale (x : V i) (hx : prod A i • x ∈ (W.read i).range) : x ∈ (W.read i).range :=
  W.next i hx (var_forms _ _) (F.norm_pow i _ _)

theorem divide (x : V i) (n : ℕ) (hx : prod A i ^ n • x ∈ (W.read i).range) : x ∈ (W.read i).range := by
  induction n with
  | zero => simpa using hx
  | succ n h =>
    rw [pow_succ',mul_smul] at hx
    exact h (W.unscale i _ hx)

theorem variable_mem (x : V i) (hx : x ∈ (W.read i).range) (a : ι) :
    (X a : Poly ι A) • x ∈ (W.read i).range := by
  let t := i.val.erase (pivot i)
  have he : mon A t * axis A i = prod A i := Finset.prod_erase_mul _ _ (pivot_mem i)
  have hc : t.card + 1 = i.val.card := Finset.card_erase_add_one (pivot_mem i)
  have hm : mon A t ∈ Coherent.forms ι A t.card := by simpa using prod_forms (A := A) t 1
  have ha : X a ∈ Coherent.forms ι A 1 := by simpa using var_forms (A := A) a 1
  have hp : mon A t * X a ∈ Coherent.forms ι A i.val.card := by
    rw [← hc,Nat.cast_add,Nat.cast_one]
    exact forms_mul hm ha
  refine W.next i hx hp ?_
  rw [← he,mul_smul,mul_smul,F.norm]

theorem smul_mem (x : V i) (hx : x ∈ (W.read i).range) (p : Poly ι A) : p • x ∈ (W.read i).range := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change algebraMap A (Poly ι A) a • x ∈ _
    rw [IsScalarTower.algebraMap_smul]
    exact (W.read i).range.smul_mem a hx
  | add a b ha hb => rw [add_smul]; exact (W.read i).range.add_mem ha hb
  | mul_X p j hp => rw [mul_comm,mul_smul]; exact W.variable_mem i _ hp j

theorem read_surjective : Function.Surjective (W.read i) := by
  obtain ⟨s,hs,hl⟩ := W.lifts i
  intro x
  obtain ⟨k,hk⟩ := hs x
  apply W.divide i x k
  generalize prod A i ^ k • x = y at hk ⊢
  induction hk using Submodule.span_induction with
  | mem x hx => exact (W.mem_read i _).mpr (hl x hx)
  | zero => exact (W.read i).range.zero_mem
  | add _ _ _ _ a b => exact (W.read i).range.add_mem a b
  | smul p x _ hx => exact W.smul_mem i x hx p

end Sheaf.Graded

end Reach

/-!
## Identification of the projective Čech complexes
-/

section Natural

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Sheaf

variable {ι A : Type*} [LinearOrder ι] [Fintype ι] [CommRing A] {V : Face ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)] (F : Sheaf A V)

def diagram : Cartan.Diagram (index ι) V where
  map h := (F.res h).toAddMonoidHom
  comp h g x := F.comp h g x

def cech : Array V →ₗ[A] Array V where
  toFun := F.diagram.boundary
  map_add' := map_add _
  map_smul' a x := by
    funext i
    change ∑ j : Face ι, incidence i.val j.val • F.diagram.send i j (a • x j) =
      a • ∑ j, incidence i.val j.val • F.diagram.send i j (x j)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm a]
    unfold Cartan.Diagram.send
    split
    · rename_i h
      exact congrArg (incidence i.val j.val • ·) (map_smul (F.res h) a (x j))
    · simp

namespace Graded

variable [∀ i, IsScalarTower A (Poly ι A) (V i)] {F} (W : F.Graded)

omit [Fintype ι] in
theorem natural {i j : Face ι} (h : i ≤ j) (x : W.Piece i) :
    W.read j (W.parts.res 0 h x) = F.res h (W.read i x) := by
  obtain ⟨k,z,hz,rfl⟩ := W.represent i x
  have ha := W.agrees _ z hz i j h
  rw [← W.clear i k z hz,F.translate_prod_zero] at ha
  apply (F.product_bijective h k).1
  change prod A i ^ k • F.evaluate j (Away.restrict _ (prod_sub (vars ι A) h) (Away.fraction _ (prod A i) k z)) =
    prod A i ^ k • F.res h (W.read i (W.fraction i k z hz))
  rw [← map_smul,← map_smul,Away.clear,Away.restrict_unit,F.evaluate_unit,ha]

def equivalence : W.parts.OpenRow 0 ≃ₗ[A] Array V :=
  LinearEquiv.piCongrRight (fun i => LinearEquiv.ofBijective (W.read i) ⟨W.read_injective i,W.read_surjective i⟩)

theorem commutes (x : W.parts.OpenRow 0) : W.equivalence (W.parts.cech 0 x) = F.cech (W.equivalence x) := by
  funext i
  change W.read i (∑ j : Face ι, incidence i.val j.val • (W.parts.diagram 0).send i j (x j)) =
    ∑ j : Face ι, incidence i.val j.val • F.diagram.send i j (W.read j (x j))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  unfold Cartan.Diagram.send
  split
  · rename_i h
    exact congrArg (incidence i.val j.val • ·) (W.natural h (x j))
  · simp

end Graded
end Sheaf

end Natural

/-!
## Finiteness on algebraic affine charts of projective space
-/

section Theorem

open Koszul Coherent
open scoped Classical

variable (ι A : Type) [LinearOrder ι] [Fintype ι] [CommRing A]

/-- The graded form of projective coherent finiteness. -/
def GradedFinite := ∀ (M : Type) [AddCommGroup M] [Module A M] [Module (Poly ι A) M]
  [IsScalarTower A (Poly ι A) M] (W : Pieces ι A M), W.Generated → Gauss.finiteCohomology (W.cech 0)

variable {ι A} [IsNoetherianRing A] {V : Face ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)] [∀ i, Module (Poly ι A) (V i)]
  [∀ i, IsScalarTower A (Poly ι A) (V i)] (F : Sheaf A V)

theorem Sheaf.cohomology (h : GradedFinite ι A) (hv : Sheaf.FiniteType (A := A) (V := V)) :
    Gauss.finiteCohomology F.cech := by
  obtain ⟨W⟩ := F.graded hv
  exact Cartan.finite_equiv _ _ (h _ W.parts W.finite) W.equivalence W.commutes

end Theorem

end
end SharpPeriods.Sheaves
