module

public import PeriodDeligneLift
public import PeriodAlgebraicBundleCut.Forms

@[expose] public section

/-! # Arbitrary surjective base change and specialized tensors -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTensor
open DeRham RelativeBase DeligneLift
open scoped TensorProduct
variable {K L A B:Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  {p:K→+*L}

structure Exact (f:Lift p A B) : Prop where
  onto : Surjective f.map
  base : Surjective p
  kill : ∀x,f.map x=0 → x∈multiples (RingHom.ker p) A

section
variable (K L A) [Algebra K L]
abbrev right : Lift (algebraMap K L) A (L ⊗[K] A) :=
  ⟨Algebra.TensorProduct.includeRight.toRingHom,fun x => (Algebra.TensorProduct.includeRight.commutes x).trans
    (IsScalarTower.algebraMap_apply K L _ x)⟩

theorem tensor (h:Surjective (algebraMap K L)) : Exact (right K L A) := by
  let f := right K L A
  refine ⟨?_,h,?_⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨x,rfl⟩ := h a
      refine ⟨algebraMap K A x*b,?_⟩
      change f.map (algebraMap K A x*b) = _
      rw [map_mul,f.base]
      change (_ ⊗ₜ[K] (1:A)) * (1 ⊗ₜ[K] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul];rfl
    | add u w hu hw =>
      obtain ⟨a,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := hw
      exact ⟨a+b,map_add _ _ _⟩
  intro y he
  let I := RingHom.ker (algebraMap K L)
  let J := I.map (algebraMap K A)
  let q := Ideal.Quotient.mkₐ K J
  let p := IsScalarTower.toAlgHom K K (A ⧸ J)
  have hp : I≤RingHom.ker p := by
    intro x hx
    change algebraMap K (A ⧸ J) x=0
    rw [IsScalarTower.algebraMap_apply K A]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let t := (IsScalarTower.toAlgHom K K L).liftOfSurjective h p hp
  let r := Algebra.TensorProduct.lift t q (fun _ _ => Commute.all _ _)
  have hh : r (1 ⊗ₜ[K] y)=0 := (congrArg r he).trans (map_zero _)
  simp only [r,Algebra.TensorProduct.lift_tmul,map_one,one_mul] at hh
  rw [multiples,Ideal.smul_top_eq_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh
end

theorem carries {N M:Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (u:M→ₗ[K]N) (I:Ideal K) : multiples I M ≤ (multiples I N).comap u := by
  intro v hv
  refine Submodule.smul_induction_on hv ?_ (fun _ _ a b => Submodule.add_mem _ a b)
  intro z hz x _
  change u (z • x)∈multiples I N
  rw [map_smul]
  exact Submodule.smul_mem_smul hz Submodule.mem_top

theorem family {ι:Type} [Fintype ι] (M:ι→Type) [∀i,AddCommGroup (M i)] [∀i,Module K (M i)]
    (I:Ideal K) (x:∀i,M i) (h:∀i,x i∈multiples I (M i)) : x∈multiples I (∀i,M i) := by
  rw [←Finset.univ_sum_single x]
  exact Submodule.sum_mem _ (fun i _ => carries (LinearMap.single K M i) I (h i))

end SharpPeriods.DeligneTensor


end

/-! ## Specializing alternating differential forms modulo a base ideal -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTensor
open DeRham RelativeBase DeligneLift
open scoped TensorProduct
variable {K L A B:Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  {p:K→+*L}

namespace Exact
variable {f:Lift p A B} (h:Exact f)
def lift (x : B) : A := (h.onto x).choose
theorem back (x : B) : f.map (h.lift x) = x := (h.onto x).choose_spec
include h
theorem surj (k) : Surjective (f.pull k) := by
  intro w;obtain ⟨y,rfl⟩ := symbol_surj L w
  let v (b : Word B k) := h.lift ∘ b
  have hv (b : Word B k) : f.map ∘ v b=b := funext fun _ => h.back _
  refine ⟨∑ b ∈ y.support,h.lift (y b) • symbol K (v b),?_⟩
  simp only [map_sum,Lift.pull_smul,Lift.pull_symbol,h.back,hv,project_sum]

variable {k : ℕ} (e : Omega K A k →ₗ[A] A)
abbrev coeff (v : Word A k) := f.map (e (symbol K v))
theorem update (v : Word A k) (i : Fin k) {a b : A} (he : f.map a = f.map b) :
    coeff (f := f) e (Function.update v i a) = coeff (f := f) e (Function.update v i b) := by
  have g : a-b∈multiples (RingHom.ker p) A := h.kill _ (by rw [map_sub,he,sub_self])
  have z : ∀t∈multiples (RingHom.ker p) A,coeff (f:=f) e (Function.update v i t) = 0 := by
    intro t ht
    refine Submodule.smul_induction_on ht ?_ ?_
    · intro c hc x _
      unfold coeff
      rw [Algebra.smul_def,symbol_mul,symbol_base K (Function.update v i (algebraMap K A c)) i c (by simp),
        smul_zero,add_zero,map_smul,smul_eq_mul,map_mul,f.base,show p c=0 from hc,map_zero,zero_mul]
    · intro x y hx hy
      unfold coeff at hx hy ⊢
      rw [symbol_sum,map_add,map_add,hx,hy,add_zero]
  have z' := z _ g
  unfold coeff at z' ⊢
  rw [show a=(a-b)+b from (sub_add_cancel ..).symm,symbol_sum,map_add,map_add,z',zero_add]

theorem agrees (v w : Word A k) (he : f.map ∘ v = f.map ∘ w) : coeff (f := f) e v = coeff (f := f) e w := by
  let u (t : Finset (Fin k)) : Word A k := fun i => if i ∈ t then w i else v i
  have hg (t) : coeff (f := f) e v = coeff (f := f) e (u t) := by
    induction t using Finset.induction_on with
    | empty => simp [u]
    | @insert i t hi ih =>
      have ht : Function.update (u t) i (v i) = u t := by funext j;by_cases h' : j=i <;> simp [u,h',hi]
      have hu : Function.update (u t) i (w i) = u (insert i t) := by funext j;by_cases h' : j=i <;> simp [u,h']
      rw [ih,← hu]
      exact (congrArg (coeff (f := f) e) ht).symm.trans (h.update e (u t) i (congrFun he i))
  simpa [u] using hg Finset.univ
def down (v : Word B k) := coeff (f := f) e (h.lift ∘ v)
theorem down_eq (v : Word A k) : h.down e (f.map ∘ v) = coeff (f := f) e v :=
  h.agrees e _ _ (funext fun _ => h.back _)
theorem down_update (v : Word B k) (i : Fin k) (a : A) :
    h.down e (Function.update v i (f.map a)) = coeff (f := f) e (Function.update (h.lift ∘ v) i a) := by
  rw [← h.down_eq];congr 1
  funext j;by_cases eq : j=i <;> simp [eq,h.back]
theorem rule : Rule L (h.down e) where
  equal v i j hv hj := by
    unfold down coeff
    rw [symbol_equal K (h.lift ∘ v) (congrArg h.lift hv) hj,map_zero,map_zero]
  base v i a hv := by
    obtain ⟨b,rfl⟩ := h.base a
    have he : v = Function.update v i (f.map (algebraMap K A b)) := by rw [f.base,← hv,Function.update_eq_self]
    rw [he,h.down_update]
    unfold coeff
    rw [symbol_base K _ i b (by simp),map_zero,map_zero]
  sum v i a b := by
    obtain ⟨c,rfl⟩ := h.onto a
    obtain ⟨d,rfl⟩ := h.onto b
    rw [← map_add,h.down_update,h.down_update,h.down_update]
    unfold coeff;rw [symbol_sum,map_add,map_add]
  mul v i a b := by
    obtain ⟨c,rfl⟩ := h.onto a
    obtain ⟨d,rfl⟩ := h.onto b
    rw [← map_mul,h.down_update,h.down_update,h.down_update]
    simp only [coeff,symbol_mul,map_add,map_smul,smul_eq_mul,map_mul]

theorem dual (z : Omega K A k) : (h.rule e).descend (f.pull k z) = f.map (e z) := by
  obtain ⟨y,rfl⟩ := symbol_surj K z
  simp only [project_sum,map_sum,Lift.pull_smul,Lift.pull_symbol,map_smul,(h.rule e).on_symbol,h.down_eq,smul_eq_mul,map_mul]


theorem kernel [Algebra.Smooth K A] (z : Omega K A k) :
    f.pull k z=0 ↔ z∈multiples (RingHom.ker p) (Omega K A k) := by
  constructor
  · intro hz
    have := AlgebraicBundleCut.projective K A k
    have := AlgebraicBundleCut.finite K A k
    obtain ⟨m,w,hw⟩ := Module.Finite.exists_fin' A (Omega K A k)
    obtain ⟨s,hs⟩ := w.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hw)
    have b (i:Fin m) : s z i∈multiples (RingHom.ker p) A := by
      apply h.kill
      change f.map (((LinearMap.proj i).comp s) z)=0
      rw [←h.dual,hz,map_zero]
    have q := carries (w.restrictScalars K) _ (family _ _ (s z) b)
    change w (s z)∈multiples (RingHom.ker p) (Omega K A k) at q
    rwa [show w (s z)=z from DFunLike.congr_fun hs z] at q
  intro hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro c hc x _
    rw [←IsScalarTower.algebraMap_smul A,Lift.pull_smul,f.base,show p c=0 from hc,map_zero,zero_smul]
  intro x y hx hy
  rw [map_add,hx,hy,add_zero]
end Exact

end SharpPeriods.DeligneTensor


end

/-! ## The specialized relative differential module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTensor
open DeRham RelativeBase DeligneLift
open scoped TensorProduct
variable {K L A B:Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  {p:K→+*L}

structure Claims : Prop where
  base : ∀(K L A:Type) [CommRing K] [CommRing L] [CommRing A] [Algebra K A] [Algebra K L],
    Surjective (algebraMap K L) → Exact (right K L A)
  specializes : ∀{K L A B:Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
    {p:K→+*L} {f:Lift p A B},Exact f → ∀(k:ℕ) [Algebra.Smooth K A],
    Surjective (f.pull k) ∧ ∀z,f.pull k z=0 ↔ z∈multiples (RingHom.ker p) (Omega K A k)
theorem verified : Claims := ⟨@tensor,fun h k _ => ⟨h.surj k,h.kernel⟩⟩

end SharpPeriods.DeligneTensor
