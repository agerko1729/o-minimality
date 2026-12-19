module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PeriodFormalMotion.Homotopy

@[expose] public section

/-!
# Regular variation along the affine line
-/

namespace SharpPeriods.FormalMotion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The dilation homotopy in weighted polynomial coordinates
-/

section Scale

open MvPolynomial
open scoped Classical

namespace Dilation

variable {K R S ι : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (w : ι → ℕ)

abbrev Poly (ι R : Type) [CommRing R] := MvPolynomial ι R

def base (K R ι : Type) [Field K] [CommRing R] [Algebra K R] := IsScalarTower.toAlgHom K R (Poly ι R)

def axis (K R ι : Type) [Field K] [CommRing R] [Algebra K R] : Poly ι R →ₐ[K] R :=
  (aeval (R := R) (fun _ => (0:R))).restrictScalars K

theorem axis_C (c : R) : axis K R ι (C c) = c := aeval_C _ _

theorem axis_X (i : ι) : axis K R ι (X i) = 0 := aeval_X _ _

theorem fixed : (axis K R ι).comp (base K R ι) = AlgHom.id K R := AlgHom.ext (axis_C (K := K) (ι := ι))

def scale (t : K) : Poly ι R →ₐ[K] Poly ι R :=
  (aeval (R := R) (fun i => algebraMap K (Poly ι R) t ^ w i * X i)).restrictScalars K

theorem scale_C (t : K) (c : R) : scale w t (C c) = C c := aeval_C _ _

theorem scale_X (t : K) (i : ι) : scale w t (X i) = algebraMap K (Poly ι R) t ^ w i * X i := aeval_X _ _

theorem compare {f g : Poly ι R →ₐ[K] S} (h : ∀ a, f (C a) = g (C a)) (e : ∀ i, f (X i) = g (X i)) : f = g :=
  algHom_ext' (AlgHom.ext h) e

theorem zero (h : ∀ i, w i ≠ 0) : scale w (0:K) = (base K R ι).comp (axis K R ι) := by
  refine compare (fun a => ?_) (fun i => ?_)
  · rw [scale_C,AlgHom.comp_apply,axis_C];rfl
  · rw [scale_X,map_zero,zero_pow (h i),zero_mul,AlgHom.comp_apply,axis_X,map_zero]

theorem one : scale w (1:K) = AlgHom.id K (Poly ι R) := by
  refine compare (scale_C w _) fun i => ?_
  simp only [scale_X,map_one,one_pow,one_mul,AlgHom.id_apply]

theorem map_constant (f : R →ₐ[K] S) (a : R) : mapAlgHom (σ := ι) f (C a) = C (f a) := map_C _ _

theorem map_var (f : R →ₐ[K] S) (i : ι) : mapAlgHom f (X i) = X i := map_X _ _

theorem commute (f : R →ₐ[K] S) (t : K) : (mapAlgHom f).comp (scale w t) = (scale w t).comp (mapAlgHom f) := by
  refine compare (fun a => ?_) (fun i => ?_)
  · simp only [AlgHom.comp_apply,scale_C,map_constant]
  · simp only [AlgHom.comp_apply,scale_X,map_var,map_mul,map_pow,AlgHom.commutes]

theorem collapse (f : R →ₐ[K] S) : f.comp (axis K R ι) = (axis K S ι).comp (mapAlgHom f) := by
  refine compare (fun a => ?_) (fun i => ?_)
  · simp only [AlgHom.comp_apply,axis_C,map_constant]
  · simp only [AlgHom.comp_apply,axis_X,map_var,map_zero]

end Dilation

end Scale

/-!
## Homogeneous equations are preserved throughout the contraction
-/

section Degree

open MvPolynomial
open scoped Classical

namespace Dilation

variable {K R S ι : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (w : ι → ℕ)

theorem power (a : Poly ι R) (d : ι →₀ ℕ) :
    d.prod (fun i k => (a^w i)^k) = a^Finsupp.weight w d := by
  simp only [Finsupp.prod,Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,Nat.cast_id,← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem term (t : K) (d : ι →₀ ℕ) (r : R) :
    scale w t (monomial d r) = algebraMap K (Poly ι R) t ^ Finsupp.weight w d * monomial d r := by
  have h : monomial d r = algebraMap R (Poly ι R) r * d.prod (fun i k => X i ^ k) := by
    have he : aeval (R := R) (X : ι → Poly ι R) = AlgHom.id R _ := algHom_ext fun _ => aeval_X _ _
    rw [← aeval_monomial,he];rfl
  change aeval _ (monomial d r) = _
  rw [aeval_monomial,h]
  simp only [mul_pow,Finsupp.prod_mul,power]
  ring

theorem homogeneous {p : Poly ι R} {n : ℕ} (h : IsWeightedHomogeneous w p n) (t : K) :
    scale w t p = algebraMap K (Poly ι R) t ^ n * p := by
  rw [as_sum p,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [term,h (mem_support_iff.mp hd)]

theorem axis_zero {p : Poly ι R} {n : ℕ} (hw : ∀ i, w i ≠ 0) (h : IsWeightedHomogeneous w p n) (g : n ≠ 0) :
    axis K R ι p = 0 := by
  have he := homogeneous w h (0:K)
  rw [zero w hw,map_zero,zero_pow g,zero_mul,AlgHom.comp_apply] at he
  have hc := congrArg (axis K R ι) he
  rw [← AlgHom.comp_apply,fixed,AlgHom.id_apply,map_zero] at hc
  exact hc

end Dilation

end Degree

/-!
## Regular variation along the affine line
-/

section Curve

open MvPolynomial
open scoped Classical

namespace Dilation

variable {K R S ι : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (w : ι → ℕ)

open SharpPeriods.Homotopy
variable [Algebra ℂ K] [Algebra ℂ R] [IsScalarTower ℂ K R]

def scalar (K : Type) [Field K] [Algebra ℂ K] (t : ℝ) := algebraMap ℂ K (t:ℂ)

theorem scalar_curve : ∃ u, Curve (fun t => algebraMap K (Poly ι R) (scalar K t)) u := by
  have he (t : ℝ) : algebraMap K (Poly ι R) (scalar K t) = (t:ℂ) • (1:Poly ι R) := by
    rw [scalar,← IsScalarTower.algebraMap_apply ℂ K,Algebra.smul_def,mul_one]
  simp only [he]
  exact ⟨_,Curve.line _⟩

theorem powers (n : ℕ) : ∃ u, Curve (fun t => algebraMap K (Poly ι R) (scalar K t)^n) u := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨_,Curve.const _⟩
  | succ n h =>
    obtain ⟨_,hv⟩ := scalar_curve (K := K) (R := R) (ι := ι)
    simp only [pow_succ]
    exact ⟨_,h.choose_spec.bilinear hv (LinearMap.mul ℂ _)⟩

theorem varies (p : Poly ι R) : ∃ u, Curve (fun t => scale w (scalar K t) p) u := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [scale_C]; exact ⟨_,Curve.const _⟩
  | add p q h g => simp only [map_add]; exact ⟨_,h.choose_spec.add g.choose_spec⟩
  | mul_X p i h =>
    obtain ⟨_,hu⟩ := powers (K := K) (R := R) (ι := ι) (w i)
    have he := hu.bilinear (Curve.const (X i)) (LinearMap.mul ℂ (Poly ι R))
    simp only [map_mul,scale_X]
    exact ⟨_,h.choose_spec.bilinear he (LinearMap.mul ℂ _)⟩

end Dilation

end Curve

end
end SharpPeriods.FormalMotion
