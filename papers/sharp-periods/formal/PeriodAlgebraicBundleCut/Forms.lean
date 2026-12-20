module

public import PeriodAlgebraicBundleBase
public import PeriodSpecializationEtale.Sequence
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Smooth.Flat

@[expose] public section

/-! # Boundedness and flatness of smooth forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open DeRham
variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A]

theorem bounded [Algebra.EssFiniteType K A] : ∃ m : ℕ,∀ k,m < k → Subsingleton (Omega K A k) := by
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R := A) (M := One K A)
  refine ⟨m,fun k hk => ?_⟩
  have ht := exteriorPower.subsingleton_of_span_eq_top_of_card_lt s hs k (by simpa using hk)
  exact ⟨fun x y => (exterior K A k).injective (ht.elim _ _)⟩

theorem projective [Algebra.Smooth K A] (k : ℕ) : Module.Projective A (Omega K A k) := by
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' A (One K A)
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have : Module.Projective A (Exterior K A k) := Module.Projective.of_split (exteriorPower.map k s)
    (exteriorPower.map k p) (by rw [← exteriorPower.map_comp,hs,exteriorPower.map_id])
  exact Module.Projective.of_equiv (exterior K A k).symm
theorem finite [Algebra.Smooth K A] (k : ℕ) : Module.Finite A (Omega K A k) := by
  exact Module.Finite.of_surjective (exterior K A k).symm.toLinearMap (exterior K A k).symm.surjective
theorem flat [Algebra.Smooth K A] (k : ℕ) : Module.Flat K (Omega K A k) := by
  have := projective K A k
  exact Module.Flat.trans K A _

theorem injective [Algebra.Smooth K A] (k : ℕ) {g : K} (h : g ∈ nonZeroDivisors K) :
    Injective (fun w : Omega K A k => algebraMap K A g • w) := by
  have := flat K A k
  intro x y he
  simp only [IsScalarTower.algebraMap_smul] at he
  exact (Module.Flat.isSMulRegular_of_isRegular (M := Omega K A k) (isRegular_iff_mem_nonZeroDivisors.mpr h)) he

theorem test [Algebra.Smooth K A] (k : ℕ) (x : Omega K A k) (g : A)
    (h : ∀ f : Omega K A k →ₗ[A] A,g ∣ f x) : ∃ y,g • y = x := by
  have := projective K A k
  have := finite K A k
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' A (Omega K A k)
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  choose a ha using fun i => h ((LinearMap.proj i).comp s)
  have eq : g • a = s x := funext fun i => (ha i).symm
  exact ⟨p a,(map_smul p g a).symm.trans ((congrArg p eq).trans (DFunLike.congr_fun hs x))⟩

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Relations on the words of a principal quotient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open DeRham RelativeBase
variable {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  {p : K →+* L}
structure Cut (f : Lift p A B) (g : K) : Prop where
  onto : Surjective f.map
  base : Surjective p
  kill : ∀ t,f.map t=0 ↔ algebraMap K A g ∣ t

namespace Cut
variable {f : Lift p A B} {g : K} (h : Cut f g)
abbrev scalar := algebraMap K A g
def lift (x : B) : A := (h.onto x).choose
theorem back (x : B) : f.map (h.lift x) = x := (h.onto x).choose_spec
include h
theorem vanishes : f.map (algebraMap K A g) = 0 := (h.kill _).mpr dvd_rfl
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
  obtain ⟨x,hx⟩ := (h.kill (a-b)).mp (by rw [map_sub,he,sub_self])
  unfold coeff
  rw [show a = algebraMap K A g*x+b by rw [← hx,sub_add_cancel],symbol_sum,symbol_mul,
    symbol_base K (Function.update v i (algebraMap K A g)) i g (by simp),smul_zero,add_zero,
    map_add,map_smul,smul_eq_mul,map_add,map_mul,h.vanishes,zero_mul,zero_add]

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
end Cut

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Exact coordinate restriction of Kähler forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open DeRham RelativeBase
variable {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
  {p : K →+* L}
namespace Cut
variable {f : Lift p A B} {g : K} (h : Cut f g) {k : ℕ} (e : Omega K A k →ₗ[A] A)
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

include h in
theorem kernel [Algebra.Smooth K A] (z : Omega K A k) : f.pull k z = 0 ↔ ∃ w,algebraMap K A g • w = z := by
  constructor
  · intro hz
    refine test K A k z _ fun c => (h.kill _).mp ?_
    rw [← h.dual,hz,map_zero]
  rintro ⟨w,rfl⟩
  rw [Lift.pull_smul,h.vanishes,zero_smul]
end Cut

end SharpPeriods.AlgebraicBundleCut
