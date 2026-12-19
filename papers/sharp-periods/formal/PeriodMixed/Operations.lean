module

public import PeriodMixed.Origin

@[expose] public section

/-!
# Invariant subspaces and cohomological subquotients
-/

namespace SharpPeriods.Mixed

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Connections on spaces of linear maps
-/

section Hom

open Descent SharpPeriods.Lattice

variable {K L M : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  {n : ℕ} {D : Calculus K (Fin n)} (A : Connection D L) (B : Connection D M)

def commutator (i : Fin n) (f : L →ₗ[K] M) : L →ₗ[K] M where
  toFun x := B.op i (f x) - f (A.op i x)
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' a x := by
    change B.op i (f (a • x)) - f (A.op i (a • x)) = a • (B.op i (f x) - f (A.op i x))
    rw [map_smul,B.product,A.product,map_add,map_smul,map_smul,smul_sub]
    abel

def internal : Connection D (L →ₗ[K] M) where
  op i :=
    { toFun := commutator A B i
      map_zero' := by ext; simp [commutator]
      map_add' f g := by
        refine LinearMap.ext fun x => ?_
        change B.op i (f x + g x) - (f (A.op i x) + g (A.op i x)) =
          (B.op i (f x) - f (A.op i x)) + (B.op i (g x) - g (A.op i x))
        rw [map_add]; abel }
  product i a f := by
    refine LinearMap.ext fun x => ?_
    change B.op i (a • f x) - a • f (A.op i x) = D.diff i a • f x + a • (B.op i (f x) - f (A.op i x))
    rw [B.product,smul_sub]; abel
  commute i j f := by
    refine LinearMap.ext fun x => ?_
    change B.op i (B.op j (f x) - f (A.op j x)) - (B.op j (f (A.op i x)) - f (A.op j (A.op i x))) =
      B.op j (B.op i (f x) - f (A.op i x)) - (B.op i (f (A.op j x)) - f (A.op i (A.op j x)))
    rw [map_sub,map_sub,B.commute,A.commute]
    abel

def evaluation : Pair A (internal A B) B where
  map := (LinearMap.id : (L →ₗ[K] M) →ₗ[K] L →ₗ[K] M).flip
  rule i x f := by
    change B.op i (f x) = f (A.op i x) + (B.op i (f x) - f (A.op i x))
    abel

theorem internal_origin (ha : Origin A) (hb : Origin B) : Origin (internal A B) :=
  .pairing (evaluation A B) (fun _ _ h => h) ha hb

end Hom

/-!
## Tensor products of flat connections
-/

section Tensor

open Descent SharpPeriods.Lattice TensorProduct
open scoped TensorProduct

variable {K L M : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  {n : ℕ} {D : Calculus K (Fin n)} (A : Connection D L) (B : Connection D M)

def rule (i : Fin n) : L →+ M →+ (L ⊗[K] M) where
  toFun x :=
    { toFun y := A.op i x ⊗ₜ[K] y + x ⊗ₜ[K] B.op i y
      map_zero' := by simp
      map_add' _ _ := by simp only [map_add,tmul_add]; abel }
  map_zero' := by ext; simp
  map_add' x y := by
    refine AddMonoidHom.ext fun z => ?_
    change A.op i (x+y) ⊗ₜ[K] z + (x+y) ⊗ₜ[K] B.op i z =
      (A.op i x ⊗ₜ[K] z + x ⊗ₜ[K] B.op i z) + (A.op i y ⊗ₜ[K] z + y ⊗ₜ[K] B.op i z)
    simp only [map_add,add_tmul]; abel

theorem balanced (i : Fin n) (c : K) (x : L) (y : M) :
    rule A B i (c • x) y = rule A B i x (c • y) := by
  change A.op i (c • x) ⊗ₜ[K] y + (c • x) ⊗ₜ[K] B.op i y =
    A.op i x ⊗ₜ[K] (c • y) + x ⊗ₜ[K] B.op i (c • y)
  simp only [A.product,B.product,add_tmul,tmul_add,smul_tmul]; abel

def tensorOp (i : Fin n) := liftAddHom (rule A B i) (balanced A B i)

theorem tensor_apply (i : Fin n) (x : L) (y : M) :
    tensorOp A B i (x ⊗ₜ[K] y) = A.op i x ⊗ₜ[K] y + x ⊗ₜ[K] B.op i y :=
  liftAddHom_tmul _ _ _ _

def tensor : Connection D (L ⊗[K] M) where
  op := tensorOp A B
  product i c z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp only [smul_add,map_add,hu,hv]; abel
    | tmul x y => rw [smul_tmul',tensor_apply,A.product,add_tmul,tensor_apply,smul_add]
                  simp only [smul_tmul']; abel
  commute i j z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul x y =>
      simp only [tensor_apply,map_add]
      rw [A.commute,B.commute]; abel

def multiplication : Pair A B (tensor A B) where
  map := TensorProduct.mk K L M
  rule := tensor_apply A B

theorem multiplication_generates : (multiplication A B).Generates := by
  unfold Pair.Generates
  rw [← TensorProduct.span_tmul_eq_top K L M]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,y,rfl⟩
  exact ⟨(x,y),rfl⟩

theorem tensor_origin (ha : Origin A) (hb : Origin B) : Origin (tensor A B) :=
  .product (multiplication A B) (multiplication_generates A B) ha hb

end Tensor

/-!
## Duals and direct sums
-/

section Unit

open Descent SharpPeriods.Lattice

variable {K L M : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  {n : ℕ} {D : Calculus K (Fin n)} (h : Spread.Commuting D) (A : Connection D L) (B : Connection D M)

def unit : Connection D K := ⟨D.diff,D.product,h⟩

theorem unit_constant : Constant (unit h) := by
  let F := (LinearEquiv.funUnique (Fin 1) K K).symm
  refine ⟨1,F,fun i j => ?_⟩
  change D.diff i ((Pi.single j 1 : Row K 1) default) = 0
  rw [Subsingleton.elim (default : Fin 1) j,Pi.single_eq_same,D.one]

def dual : Connection D (Module.Dual K L) := internal A (unit h)

theorem dual_origin (ha : Origin A) : Origin (dual h A) :=
  internal_origin _ _ ha (.constant (unit_constant h))

def sum : Connection D (L × M) where
  op i :=
    { toFun v := (A.op i v.1,B.op i v.2)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _) }
  product i a v := Prod.ext (A.product i a v.1) (B.product i a v.2)
  commute i j v := Prod.ext (A.commute i j v.1) (B.commute i j v.2)

def split : Sequence A (sum A B) B where
  left := ⟨LinearMap.inl K L M,fun i _ => Prod.ext rfl (map_zero (B.op i)).symm⟩
  right := ⟨LinearMap.snd K L M,fun _ _ => rfl⟩
  le := fun x hx => ⟨x.1,Prod.ext rfl (show x.2 = 0 from hx).symm⟩

theorem sum_origin (ha : Origin A) (hb : Origin B) : Origin (sum A B) :=
  .sequence (split A B) ha hb

end Unit

/-!
## Invariant subspaces and cohomological subquotients
-/

section Sub

open Descent SharpPeriods.Lattice

variable {K L M : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  {n : ℕ} {D : Calculus K (Fin n)} {A : Connection D L} {B : Connection D M}

theorem Hom.image (f : Hom A B) (hf : Function.Surjective f.map) (h : Origin A) : Origin B := by
  refine .subquotient ⟨⊤,f.map,fun y => ?_,fun _ _ _ => Submodule.mem_top,fun i x _ => f.rule i x⟩ h
  obtain ⟨x,hx⟩ := hf y
  exact ⟨x,Submodule.mem_top,hx⟩

theorem Hom.subspace (f : Hom A B) (hf : Function.Injective f.map) (h : Origin B) : Origin A := by
  obtain ⟨g,hg⟩ := f.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have he (x) : g (f.map x) = x := DFunLike.congr_fun hg x
  refine .subquotient ⟨f.map.range,g,fun x => ⟨_,⟨x,rfl⟩,he x⟩,?_,?_⟩ h
  · rintro i _ ⟨x,rfl⟩; exact ⟨_,f.rule i x⟩
  · rintro i _ ⟨x,rfl⟩; rw [← f.rule,he,he]

variable (B) (V : Submodule K M)

def Stable := ∀ i, MapsTo (B.op i) V V

variable {B V} (h : Stable B V)

def Stable.connection : Connection D V where
  op i :=
    { toFun x := ⟨B.op i x.val,h i x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
  product i a x := Subtype.ext (B.product i a x.val)
  commute i j x := Subtype.ext (B.commute i j x.val)

def Stable.inclusion : Hom h.connection B := ⟨V.subtype,fun _ _ => rfl⟩

theorem Stable.origin (ha : Origin B) : Origin h.connection := h.inclusion.subspace Subtype.val_injective ha

variable (C : Gauss.Groups K M) (hc : Stable B C.closed) (he : Stable B C.exact)

def induced : Gauss.Lift C D where
  op := B.op
  product := B.product
  closed := hc
  exact := he
  commutator i j x _ := by rw [B.commute,sub_self]; exact C.exact.zero_mem

def subquotient : Gauss.Subquotient B (induced C hc he).connection where
  source := C.closed
  map := C.quotient
  onto := C.rep_exists
  stable := hc
  rule i _ hx := ((induced C hc he).act_eq hx i).symm

theorem cohomology (hB : Origin B) : Origin (induced C hc he).connection :=
  .subquotient (subquotient C hc he) hB

end Sub

end
end SharpPeriods.Mixed
