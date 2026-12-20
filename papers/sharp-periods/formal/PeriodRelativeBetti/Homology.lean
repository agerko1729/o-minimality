module

public import PeriodRelativeBetti.Subdivision
public import PeriodRelativeBetti.Singular
public import PeriodRelativeBetti.Functorial

@[expose] public section

/-!
# Integral homology classes, cycles and boundaries in free coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory AlgebraicTopology Cycles
open scoped Classical

namespace IntegralChains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)

theorem next : (ComplexShape.down ℕ).next n = n.pred := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ n => exact ComplexShape.next_eq' _ (by simp)

theorem prev : (ComplexShape.down ℕ).prev n = n+1 := ComplexShape.prev_eq' _ (by simp)

theorem encode_down (c : Chain X n) :
    (complex X).d n n.pred (encode X n c) = encode X n.pred (down X n c) := by
  cases n with
  | zero =>
    rw [(complex X).shape _ _ (by simp)]
    exact (map_zero _).symm
  | succ n => exact (encode_boundary c).symm

theorem cycle_iff (c : Chain X n) :
    encode X n c ∈ Kronecker.Closed ((complex X).sc n) ↔ c ∈ closed X n := by
  change (complex X).d n ((ComplexShape.down ℕ).next n) (encode X n c) = 0 ↔ down X n c = 0
  rw [next,encode_down,← (encode X _).map_zero,(encode_bijective X _).1.eq_iff]

local instance (X : Type) [TopologicalSpace X] (k : ℕ) :
    Module ℤ (Kronecker.Closed ((complex X).sc k)) := Submodule.module _

def cycleMap (X : Type) [TopologicalSpace X] (n : ℕ) : closed X n →ₗ[ℤ] Kronecker.Closed ((complex X).sc n) :=
  (encode X n).restrict (fun c hc => (cycle_iff n c).mpr hc)

theorem cycleMap_surj : Function.Surjective (cycleMap X n) := by
  rintro ⟨x,hx⟩
  obtain ⟨c,rfl⟩ := (encode_bijective X n).2 x
  exact ⟨⟨c,(cycle_iff n c).mp hx⟩,rfl⟩

def cls (X : Type) [TopologicalSpace X] (n : ℕ) : closed X n →ₗ[ℤ] H X n :=
  (Kronecker.cls ((complex X).sc n)).comp (cycleMap X n)

theorem onto : Function.Surjective (cls X n) := (Kronecker.onto _).comp (cycleMap_surj n)

theorem cls_zero (c : closed X n) : cls X n c = 0 ↔ c.val ∈ (boundary X n).range := by
  refine (Kronecker.cls_zero _ (cycleMap X n c)).trans ?_
  change encode X n c.val ∈ ((complex X).d ((ComplexShape.down ℕ).prev n) n).hom.range ↔ _
  rw [prev]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨v,rfl⟩ := (encode_bijective X (n+1)).2 u
    exact ⟨v,(encode_bijective X n).1 ((encode_boundary v).trans h)⟩
  · rintro ⟨v,hv⟩
    exact ⟨encode X (n+1) v,(encode_boundary v).symm.trans (congrArg _ hv)⟩

theorem cls_eq (a b : closed X n) : cls X n a = cls X n b ↔ a.val - b.val ∈ (boundary X n).range := by
  rw [← sub_eq_zero,← map_sub,cls_zero]
  rfl

theorem mapping_down (f : C(X,Y)) (c : Chain X n) :
    down Y n (mapping f n c) = mapping f n.pred (down X n c) := by
  cases n with
  | zero => exact (map_zero _).symm
  | succ n => exact bdry_map f c

def mapped (f : C(X,Y)) (c : closed X n) : closed Y n := ⟨mapping f n c.val,by
  change down Y n _ = 0
  rw [mapping_down,show down X n c.val = 0 from c.2,map_zero]⟩

theorem cls_map (f : C(X,Y)) (c : closed X n) :
    cls Y n (mapped n f c) = (singular n).map (TopCat.ofHom f) (cls X n c) := by
  let g := (HomologicalComplex.shortComplexFunctor _ _ n).map (integralFunctor.map (TopCat.ofHom f))
  have he : cycleMap Y n (mapped n f c) = Kronecker.mapped g (cycleMap X n c) := Subtype.ext (encode_map f c.val)
  exact (congrArg (Kronecker.cls _) he).trans (Kronecker.class_map g (cycleMap X n c)).symm

end IntegralChains

end SharpPeriods.RelativeBetti
