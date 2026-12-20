module

public import PeriodAlgebraicBundleNode.Model
public import PeriodWeylKatz.Criterion
public import PeriodSpecializationImage.Theorem

@[expose] public section

/-! # A horizontal comparison on actual affine de Rham classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms

variable {K L R I N : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R] [Algebra L R]
    [IsScalarTower K L R] [AddCommGroup N] [Module L N] {n : ℕ} {D : Lattice.Calculus L (Fin n)}
    (X : Coframe.Coordinates K R (Fin n ⊕ I)) (B : Descent.Connection D N)

/-- A quotient evaluated on vertical cycles. -/
structure Readout where
  map : Alt.Space I R →ₗ[L] N
  exact : ∀ w, map (Alt.delta (fun i => X.frame (.inr i)) w) = 0
  horizontal : ∀ i w, Alt.delta (fun i => X.frame (.inr i)) w = 0 →
    B.op i (map w) = map (along (Affine.field X (.inl i)) w)
  onto : ∀ v, ∃ w, Alt.delta (fun i => X.frame (.inr i)) w = 0 ∧ map w = v

namespace Readout
variable {X B} (f : Readout X B) {u : Fin n → L}
    {C : AlgebraicBundlePush.Complex K n} (E : Model X u (m := 0) C)

def lift : C.Z →ₛₗ[algebraMap K L] N where
  toFun v := f.map (E.finish v.val)
  map_add' _ _ := by rw [Submodule.coe_add,map_add,map_add]
  map_smul' a v := by rw [Submodule.coe_smul,map_smul,← IsScalarTower.algebraMap_smul L,map_smul]

theorem annihilate : C.B ≤ (f.lift E).ker := by
  rintro v ⟨w,hw⟩
  change C.d w = v.val at hw
  change f.map (E.finish v.val) = 0
  rw [← hw,E.finish_delta,f.exact]

def quotient := C.B.liftQ (f.lift E) (f.annihilate E)

theorem class_eq (v : C.Z) : f.quotient E (C.cls v) = f.map (E.finish v.val) := rfl

omit [IsScalarTower K L R] in
theorem closed (v : C.Z) : Alt.delta (fun i => X.frame (.inr i)) (E.finish v.val) = 0 := by
  rw [← E.finish_delta,show C.d v.val = 0 from v.property,map_zero]

def compare : WeylKatz.Map B C.op (algebraMap K L) u where
  hom := (f.quotient E).toAddMonoidHom
  scalar a v := (f.quotient E).map_smulₛₗ a v
  coord i v := by
    obtain ⟨w,rfl⟩ := C.onto v
    change f.map (E.finish (C.ops.x i w.val)) = _ • f.map (E.finish w.val)
    rw [E.finish_x,map_smul]
  deriv i v := by
    obtain ⟨w,rfl⟩ := C.onto v
    change f.map (E.finish (C.ops.d i w.val)) = B.op i (f.map (E.finish w.val))
    rw [E.finish_d,f.horizontal i _ (closed E w)]

theorem generates (hc : ∀ i a, (X.frame (.inr i)).op (algebraMap L R a) = 0) :
    (f.compare E).Generates := by
  apply top_unique
  intro v _
  obtain ⟨w,hw,rfl⟩ := f.onto v
  obtain ⟨b,hb,x,hx⟩ := E.finish_dense w
  have hz : C.d x = 0 := by
    apply E.injective
    rw [E.finish_delta,hx,map_zero,← IsScalarTower.algebraMap_smul R]
    have he : Alt.delta (fun i => X.frame (.inr i)) (algebraMap L R b • w) =
        algebraMap L R b • Alt.delta (fun i => X.frame (.inr i)) w :=
      Subtype.ext (Cartan.exterior_const _ (fun i => hc i b) w.val)
    rw [he,hw,smul_zero]
  apply (Submodule.smul_mem_iff _ hb).mp
  apply Submodule.subset_span
  refine ⟨C.cls ⟨x,hz⟩,?_⟩
  change f.map (E.finish x) = b • f.map w
  rw [hx,map_smul]

end Readout

end SharpPeriods.AlgebraicBundleNode


end

/-! ## The relative de Rham representation for an ordinary node -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms

variable {K L F R I N : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing R] [Algebra K R] [Algebra L R]
    [IsScalarTower K L R] [AddCommGroup N] [Module L N] {n : ℕ} {D : Lattice.Calculus L (Fin n)}

structure Presentation (X : Coframe.Coordinates K R (Fin n ⊕ I)) (u : Fin n → L) where
  C : AlgebraicBundlePush.Complex K n
  model : Model X u (m := 0) C
  regular : Regular C.op

theorem terminal (X : Coframe.Coordinates K R (Fin n ⊕ I)) (u : Fin n → L) (m : ℕ)
    (C : AlgebraicBundlePush.Complex K (n+m)) (E : Model X u C) (hc : Regular C.op) :
    Nonempty (Presentation X u) := by
  induction m with
  | zero => exact ⟨⟨C,E,hc⟩⟩
  | succ m ih => exact ih C.cone E.step ⟨SpecializationImage.projection C hc.criterion,C.projection hc.holonomic⟩

variable [Field F] [Algebra F L] [Module.Finite F L] [Algebra.IsSeparable F L]
    (Q : Coframe.Coordinates K L (Fin n)) (hf : Coefficient.Dense (K := K) (F := F) Q.x)
    (P : Spread.Smooth L R) (o : P.logarithmic = ∅)

include hf in
theorem model : Nonempty (Presentation (Q.absolute P o) Q.x) := by
  obtain ⟨I,_,A,ha⟩ := AlgebraicBundleResidue.ordinary Q P o hf
  obtain ⟨m,e,he⟩ := order (Embedding.inl : Fin n ↪ Fin n ⊕ P.Index)
  have hg (i) : e.symm (skip n m i) = .inl i := by rw [← he,e.symm_apply_apply]; rfl
  obtain ⟨W,hw⟩ := residue A e.symm
  have ht : AlgebraicBundleResidue.Dense (K := K) Q.x (W.space : Set R) := by
    intro v
    obtain ⟨b,hb,hb',hu⟩ := ha v
    exact ⟨b,hb,hb',hw hu⟩
  let V := start e.symm hg (fun i => rfl) W ht
  exact terminal _ _ m _ V ⟨SpecializationImage.initial W.weyl W.regular.criterion,
    (AlgebraicBundlePush.Complex.zero W.weyl).of_terms W.regular.holonomic⟩

include hf in
theorem origin {B : Descent.Connection D N} (f : Readout (Q.absolute P o) B) :
    ∃ (C : AlgebraicBundlePush.Complex K n) (g : WeylKatz.Map B C.op (algebraMap K L) Q.x),
      Regular C.op ∧ g.Generates := by
  obtain ⟨A⟩ := model Q hf P o
  exact ⟨_,f.compare A.model,A.regular,f.generates A.model (P.frame_const Q.calculus)⟩


end SharpPeriods.AlgebraicBundleNode


end

/-! ## Global nilpotence of the horizontal affine node -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms
open Horizontal.Principal Descent

variable {L R N : Type} [Field L] [Algebra ℂ L] {n d r : ℕ} [Algebra (FunctionField n) L]
  (Q : Coframe.Coordinates ℂ L (Fin n)) (hx : Q.x = WeylKatz.position)
  (hs : ∀ c, algebraMap ℂ L c = algebraMap (FunctionField n) L (coefficients c))

include hx hs in
theorem polynomial (p : Boxes.CPoly n) :
    MvPolynomial.aeval Q.x p = algebraMap (FunctionField n) L (polyMap n p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact hs c
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.aeval_X,hx]; rfl

include hx hs in
theorem dense : Coefficient.Dense (K := ℂ) (F := FunctionField n) Q.x := by
  intro a
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Boxes.CPoly n) a
  have he : polyMap n q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hq)
  refine ⟨q,p,?_,?_⟩
  · rw [polynomial Q hx hs]; exact (map_ne_zero _).mpr he
  rw [polynomial Q hx hs,polynomial Q hx hs,← map_mul]
  exact congrArg (algebraMap (FunctionField n) L) (mul_div_cancel₀ (polyMap n p) he).symm

variable [CommRing R] [Algebra ℂ R] [Algebra L R] [IsScalarTower ℂ L R] [AddCommGroup N] [Module L N]
    (V : Descent.Basis (FunctionField n) L d)
    (P : Spread.Smooth L R) (o : P.logarithmic = ∅)
    {D : Lattice.Calculus L (Fin n)} {B : Descent.Connection D N}
    (f : Readout (Q.absolute P o) B)

include hx hs f V in
theorem generic : ∃ (C : AlgebraicBundlePush.Complex ℂ n)
    (g : WeylKatz.Map B C.op (WeylKatz.scalar (n := n)) WeylKatz.position),
    Regular C.op ∧ g.Generates := by
  let _ : Module.Finite (FunctionField n) L := V.symm.finiteDimensional
  have he : algebraMap ℂ L = WeylKatz.scalar (n := n) := RingHom.ext hs
  rw [← he,← hx]
  exact origin Q (dense Q hx hs) P o f

include hx hs f V in
theorem arithmetic (hD : Extends D ordinary) (E : Descent.Basis L N r) : B.Arithmetic E := by
  obtain ⟨C,g,hC,hg⟩ := generic Q hx hs V P o f
  exact g.arithmetic E V hD hC.criterion WeylKatz.eval_injective hg

end SharpPeriods.AlgebraicBundleNode
