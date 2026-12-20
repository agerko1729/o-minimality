module

public import PeriodAlgebraicBundleDiagram
public import PeriodBaseChange.Compose
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

/-! # Change of base for a finite diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
variable (p : K →ₐ[ℂ] L) (S : Rings K G) (U : Rings L G)

structure Morphism where
  map : ∀ i, S.R i →ₐ[ℂ] U.R i
  base : ∀ i b,map i (algebraMap K (S.R i) b) = algebraMap L (U.R i) (p b)
  square : ∀ i j e a,map j (S.map i j e a) = U.map i j e (map i a)

namespace Morphism
variable {p S U} (v : Morphism p S U) {q : L →ₐ[ℂ] M} {W : Rings M G} (w : Morphism q U W)
abbrev comp : Morphism (q.comp p) S W where
  map i := (w.map i).comp (v.map i)
  base i r := (congrArg (w.map i) (v.base i r)).trans (w.base i (p r))
  square i j e a := (congrArg (w.map j) (v.square i j e a)).trans (w.square i j e _)

def lift (i) : RelativeBase.Lift p.toRingHom (S.R i) (U.R i) := ⟨(v.map i).toRingHom,v.base i⟩
abbrev pull (i) := (v.lift i).pull
theorem pull_scale (i k a b) : v.pull i k (a • b) = v.map i a • v.pull i k b := (v.lift i).pull_smul k a b
theorem pull_base (i k) (a : K) (b) : v.pull i k (algebraMap K (S.R i) a • b) =
    algebraMap L (U.R i) (p a) • v.pull i k b := by rw [pull_scale,v.base]
theorem pull_comp (i k x) : (v.comp w).pull i k x = w.pull i k (v.pull i k x) :=
  (v.lift i).pull_comp (w.lift i) x

attribute [local instance] AlgebraicBundleRelative.scalar
def row (i) : Map (S.block.X i) (U.block.X i) where
  f := {
    toFun x k := v.pull i k (x k)
    map_add' x y := funext fun k => map_add (v.pull i k) (x k) (y k)
    map_smul' c x := by
      funext k
      change v.pull i k (c • x k) = c • v.pull i k (x k)
      rw [← IsScalarTower.algebraMap_smul (S.R i) c,pull_scale,AlgHom.commutes,IsScalarTower.algebraMap_smul] }
  chain x := by
    funext k;cases k with
    | zero => exact (map_zero (v.pull i 0)).symm
    | succ n => exact ((v.lift i).pull_d _ _).symm
theorem forms (i j e k x) :
    v.pull j k (DeRham.pull (S.map i j e) k x) = DeRham.pull (U.map i j e) k (v.pull i k x) := by
  obtain ⟨y,rfl⟩ := DeRham.symbol_surj K x
  simp only [DeRham.project_sum,map_sum,DeRham.pull_smul,DeRham.pull_symbol,pull_scale,
    RelativeBase.Lift.pull_symbol,v.square]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : (v.lift j).map ∘ (S.map i j e) ∘ b = (U.map i j e) ∘ (v.lift i).map ∘ b :=
    funext fun _ => v.square i j e _
  rw [he]

abbrev block : S.block.Morphism U.block where
  map := v.row
  commutes i j e x := funext fun k => v.forms i j e k (x k)
abbrev rel : Map S.rel U.rel := v.block.total
theorem relative (x i k) : v.rel.f x i k = v.pull i k (x i k) := rfl
theorem grade : S.grade.Preserves U.grade v.rel :=
  Partition.preserves _ _ _ fun i k x => (Series.diagonal (V := DeRham.Omega K (S.R i))
    (W := DeRham.Omega L (U.R i)) (v.row i).f (fun _ _ m e => congrArg (v.pull i m) e) (G.level i) k x).symm
abbrev coho (k : ℕ) : S.H k →ₗ[ℂ] U.H k := v.grade.map k

theorem step (x) : (v.comp w).rel.f x = w.rel.f (v.rel.f x) := funext fun i => funext fun k => v.pull_comp w i k _
theorem compose (x) : (v.comp w).rel.h x = w.rel.h (v.rel.h x) := by
  obtain ⟨y,rfl⟩ := S.rel.onto x
  exact congrArg W.rel.cls (Subtype.ext (v.step w y.val))
theorem homology (k x) : (v.comp w).coho k x = w.coho k (v.coho k x) := Subtype.ext (v.compose w x.val)
end Morphism

end SharpPeriods.AlgebraicBundleBase


end

/-! ## The module structure before choosing coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
attribute [local instance] AlgebraicBundleRelative.scalar
variable (S : Rings K G)

abbrev act : Act K S.rel := S.block.layers.act (fun i => AlgebraicBundleRelative.act (S.R i) K)
theorem apply (a v i n) : act S a v i n = algebraMap K (S.R i) a • v i n := rfl
def scale (a : K) : S.block.Morphism S.block where
  map i := ⟨AlgebraicBundleRelative.act (S.R i) K a,by
    intro v;funext j;cases j with
    | zero => exact (smul_zero (algebraMap K (S.R i) a)).symm
    | succ j =>
      change DeRham.d K (S.R i) j (algebraMap K (S.R i) a • v j) = algebraMap K (S.R i) a • DeRham.d K (S.R i) j (v j)
      rw [DeRham.leibniz,DeRham.wedge_base,LinearMap.zero_apply,add_zero]⟩
  commutes i j e v := funext fun n => by
    change algebraMap K (S.R j) a • DeRham.pull (S.map i j e) n (v n) =
      DeRham.pull (S.map i j e) n (algebraMap K (S.R i) a • v n)
    rw [DeRham.pull_smul,AlgHom.commutes]

def times (a : K) : Map S.rel S.rel := ⟨act S a,(scale S a).total.chain⟩
theorem homogeneous (a : K) : S.grade.Preserves S.grade (times S a) := by
  intro k v;funext i n
  change S.grade.part k (act S a v) i n = act S a (S.grade.part k v) i n
  rw [Rings.part,apply,apply,Rings.part];split <;> simp

def action : K →ₐ[ℂ] Module.End ℂ S.rel.H where
  toFun b := (times S b).h
  map_one' := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := S.rel.onto x
    exact congrArg S.rel.cls (Subtype.ext (DFunLike.congr_fun (map_one (act S)) v.val))
  map_mul' b t := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := S.rel.onto x
    exact congrArg S.rel.cls (Subtype.ext (DFunLike.congr_fun (map_mul (act S) b t) v.val))
  map_zero' := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := S.rel.onto x
    have e : (times S 0).z v = 0 := Subtype.ext (DFunLike.congr_fun (map_zero (act S)) v.val)
    rw [Map.cls,e,map_zero];rfl
  map_add' b t := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := S.rel.onto x
    have e : (times S (b+t)).z v = (times S b).z v + (times S t).z v :=
      Subtype.ext (DFunLike.congr_fun (map_add (act S) b t) v.val)
    rw [Map.cls,e,map_add];rfl
  commutes' c := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := S.rel.onto x
    have e : (times S (algebraMap ℂ K c)).z v = c • v := by
      apply Subtype.ext;funext i n
      change algebraMap K (S.R i) (algebraMap ℂ K c) • v.val i n = c • v.val i n
      rw [← IsScalarTower.algebraMap_apply ℂ K,IsScalarTower.algebraMap_smul]
    rw [Map.cls,e,map_smul];rfl

theorem mark (b k x) : S.grade.mark k (action S b x) = action S b (S.grade.mark k x) :=
  (homogeneous S b).commutes k x
def restricted (k : ℕ) : K →ₐ[ℂ] Module.End ℂ (S.H k) where
  toFun b := (homogeneous S b).map k
  map_one' := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one (action S)) x.val)
  map_mul' b t := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_mul (action S) b t) x.val)
  map_zero' := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_zero (action S)) x.val)
  map_add' b t := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_add (action S) b t) x.val)
  commutes' c := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun ((action S).commutes c) x.val)
abbrev baseModule (k : ℕ) : Module K (S.H k) := Module.compHom _ (restricted S k).toRingHom
abbrev module' : Module K S.rel.H := Module.compHom _ (action S).toRingHom

theorem acts {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n)) (h : S.Sub T) :
    (S.family T h).action = action S := rfl
theorem restrict_apply (k b x) : (restricted S k b x).val = action S b x.val := rfl

namespace Morphism
variable {S} {U : Rings L G} {p : K →ₐ[ℂ] L} (v : Morphism p S U)
theorem scale (b : K) : Map.Commutes (times S b) (times U (p b)) v.rel v.rel :=
  fun x => funext fun i => funext fun n => v.pull_base i n b (x i n)
theorem linear (b x) : v.rel.h (action S b x) = action U (p b) (v.rel.h x) := (v.scale b).classes x
theorem graded (k b x) : v.coho k (restricted S k b x) = restricted U k (p b) (v.coho k x) :=
  Subtype.ext (v.linear b x.val)
end Morphism

end SharpPeriods.AlgebraicBundleBase


end

/-! ## The base change of a finite diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open scoped TensorProduct
open Cycles.Chains Algebra.TensorProduct
section Tensor
variable (L) [Algebra K L] [IsScalarTower ℂ K L] (S : Rings K G)
abbrev entry (i) := L ⊗[K] S.R i
abbrev transfer {i j} (f : S.R i →ₐ[K] S.R j) : entry L S i →ₐ[L] entry L S j :=
  Algebra.TensorProduct.map (AlgHom.id L L) f
omit [Algebra ℂ L] [IsScalarTower ℂ K L] in
theorem commutation {i j m} (f : S.R i →ₐ[K] S.R j) (g : S.R j →ₐ[K] S.R m) :
    transfer L S (g.comp f) = (transfer L S g).comp (transfer L S f) := by
  ext z;simp [transfer]
abbrev tensor : Rings L G where
  R := entry L S
  map i j e := transfer L S (S.map i j e)
  cancel i j := by
    have e := S.through i j (fun f => atom (transfer L S f))
    simpa only [commutation] using e
abbrev incl : Morphism (IsScalarTower.toAlgHom ℂ K L) S (tensor L S) where
  map i := (includeRight (R := K) (A := L) (B := S.R i)).restrictScalars ℂ
  base i b := by
    change includeRight (R := K) (A := L) (algebraMap K (S.R i) b) = _
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply K L];rfl
  square i j e a := by
    change 1 ⊗ₜ[K] S.map i j e a = transfer L S (S.map i j e) (1 ⊗ₜ[K] a)
    rw [Algebra.TensorProduct.map_tmul];rfl
theorem smooth [∀ i,Algebra.Smooth K (S.R i)] (i) : Algebra.Smooth L ((tensor L S).R i) := by
  change Algebra.Smooth L (L ⊗[K] S.R i)
  infer_instance
end Tensor

end SharpPeriods.AlgebraicBundleBase
