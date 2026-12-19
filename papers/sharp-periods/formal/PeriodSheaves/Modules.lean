module

public import PeriodSheaves.Extension
public import PeriodSheaves.Localize

@[expose] public section

/-!
# Coherent finiteness without a given homogeneous presentation
-/

namespace SharpPeriods.Sheaves

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Algebraic projective chart coordinates
-/

section Space

open Koszul Coherent MvPolynomial
open scoped Classical

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] (R : Face ι → Type*)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]

/-- Normalized homogeneous coordinates in a diagram of affine
rings over a common ground ring. -/
structure Space where
  x : ∀ i, ι → R i
  res : ∀ {i j}, i ≤ j → R i →ₐ[A] R j
  id : ∀ i (x : R i), res le_rfl x = x
  comp : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) (x : R i), res g (res h x) = res (h.trans g) x
  ratio : ∀ {i j} (h : i ≤ j) b, x j b = x j (pivot i) * res h (x i b)
  anchor : ∀ i, x i (pivot i) = 1
  invert : ∀ i a, a ∈ i.val → IsUnit (x i a)

namespace Space

variable {A R} (T : Space A R) (i j : Face ι)

def eval : Poly ι A →ₐ[A] R i := aeval (T.x i)

def factor := ∏ a ∈ j.val, T.x i a

theorem eval_X (a : ι) : T.eval i (X a) = T.x i a := aeval_X _ _

theorem eval_axis : T.eval i (axis A j) = T.x i (pivot j) := T.eval_X i _

theorem eval_prod : T.eval i (prod A j) = T.factor i j := by
  simp only [prod,mon,prodAt,map_prod,eval_X,factor]

theorem unit_factor (h : j ≤ i) : IsUnit (T.factor i j) :=
  IsUnit.prod_iff.mpr fun a ha => T.invert i a (h ha)

def Quotient := ∀ i (x : R i), ∃ k : ℕ, ∃ p : Poly ι A, T.factor i i ^ k * x = T.eval i p

def Localized := ∀ i j,
  (∀ x : R (join i j), ∃ (k : ℕ) (y : R i), T.res (left i j) y = T.res (left i j) (T.factor i j)^k * x) ∧
  (∀ x : R i, T.res (left i j) x = 0 → ∃ k : ℕ, T.factor i j ^ k * x = 0)

end Space

end Space

/-!
## Evaluation of homogeneous sections after a coordinate change
-/

section Scale

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Space

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {R : Face ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (T : Space A R) {i j : Face ι} (h : i ≤ j)

theorem monomial (t : ι →₀ ℕ) (a : A) :
    T.eval j (MvPolynomial.monomial t a) =
      T.x j (pivot i) ^ t.degree * T.res h (T.eval i (MvPolynomial.monomial t a)) := by
  simp only [eval,aeval_monomial,Finsupp.prod,map_mul,map_prod,map_pow,AlgHom.commutes]
  have he : (∏ k ∈ t.support, T.x j k ^ t k) =
      T.x j (pivot i) ^ t.degree * (∏ k ∈ t.support, T.res h (T.x i k) ^ t k) := by
    conv_lhs => enter [2,k]; rw [T.ratio h k,mul_pow]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rfl
  rw [he,mul_left_comm]

theorem scale (p : Poly ι A) (d : ℕ) (hd : p ∈ Coherent.forms ι A d) :
    T.eval j p = T.x j (pivot i) ^ d * T.res h (T.eval i p) := by
  rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have he := (mem_forms (d:ℤ) p).mp hd t (mem_support_iff.mp ht)
  rw [T.monomial h,show t.degree = d from Int.natCast_inj.mp he]

theorem factor_rule (l : Face ι) (k : ℕ) :
    T.factor j l ^ k = T.x j (pivot i) ^ (k*l.val.card) * T.res h (T.factor i l)^k := by
  have he := T.scale h (prod A l ^ k) _ (prod_forms _ _)
  simpa only [map_pow,T.eval_prod] using he

end Space

end Scale

/-!
## Coherent modules on the affine charts
-/

section Family

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Space

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {R : Face ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (T : Space A R)
  (V : Face ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, Module (R i) (V i)]

/-- Regular sections with the principal-open localization property. -/
structure Modules where
  res : ∀ {i j}, i ≤ j → V i →ₗ[A] V j
  id : ∀ i x, res (le_refl i) x = x
  comp : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) (x : V i), res g (res h x) = res (h.trans g) x
  scale : ∀ {i j} (h : i ≤ j) (a : R i) (x : V i), res h (a • x) = T.res h a • res h x
  lift : ∀ i j (x : V (join i j)), ∃ (k : ℕ) (y : V i),
    res (left i j) y = T.res (left i j) (T.factor i j)^k • x
  vanish : ∀ i j (x : V i), res (left i j) x = 0 → ∃ k : ℕ, T.factor i j ^ k • x = 0

@[reducible] def action (i : Face ι) : Module (Poly ι A) (V i) := Module.compHom (V i) (T.eval i).toRingHom

theorem tower [∀ i, IsScalarTower A (R i) (V i)] (i : Face ι) :
    letI := T.action V i
    IsScalarTower A (Poly ι A) (V i) := by
  let : Module (Poly ι A) (V i) := T.action V i
  refine ⟨fun a p x => ?_⟩
  change T.eval i (a • p) • x = a • (T.eval i p • x)
  rw [map_smul,smul_assoc]

namespace Modules

variable {T V} (P : T.Modules V)

def sheaf : letI := T.action V; Sheaf A V := by
  let : ∀ i, Module (Poly ι A) (V i) := T.action V
  refine ⟨P.res,P.id,P.comp,?_,?_,?_,?_,?_⟩
  · intro i a ha
    change Function.Bijective (fun x : V i => T.eval i (X a) • x)
    rw [T.eval_X]
    exact (T.invert i a ha).smul_bijective
  · intro i x
    change T.eval i (axis A i) • x = x
    rw [T.eval_axis,T.anchor,one_smul]
  · intro i j h p d hp x
    change T.eval j (axis A i ^ d) • P.res h (T.eval i p • x) = T.eval j p • P.res h x
    rw [map_pow,T.eval_axis,P.scale,smul_smul,← T.scale h p d hp]
  · intro i j x
    obtain ⟨n,y,he⟩ := P.lift i j x
    refine ⟨n,y,?_⟩
    change T.eval (join i j) (axis A i ^ (n*j.val.card)) • P.res (left i j) y = T.eval (join i j) (prod A j ^ n) • x
    rw [map_pow,map_pow,T.eval_axis,T.eval_prod,he,smul_smul,← T.factor_rule]
  · intro i j x hx
    obtain ⟨n,he⟩ := P.vanish i j x hx
    refine ⟨n,?_⟩
    change T.eval i (prod A j ^ n) • x = 0
    rw [map_pow,T.eval_prod,he]

end Modules
end Space

end Family

/-!
## Clearing local polynomial denominators
-/

section Clear

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Space

variable {ι A : Type*} [LinearOrder ι] [CommRing A] {R : Face ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (T : Space A R)
  (V : Face ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)] (i : Face ι)
  (s : Finset (V i))

def Cleared (x : V i) :=
  letI := T.action V
  ∃ n : ℕ, prod A i ^ n • x ∈ Submodule.span (Poly ι A) (s : Set (V i))

theorem cleared_mem (x : V i) (hx : x ∈ s) : T.Cleared V i s x := by
  let : ∀ j, Module (Poly ι A) (V j) := T.action V
  exact ⟨0,by rw [pow_zero,one_smul]; exact Submodule.subset_span hx⟩

theorem cleared_add {x y : V i} (hx : T.Cleared V i s x) (hy : T.Cleared V i s y) : T.Cleared V i s (x+y) := by
  let : ∀ j, Module (Poly ι A) (V j) := T.action V
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let Z := Submodule.span (Poly ι A) (s : Set (V i))
  refine ⟨a+b,?_⟩
  rw [smul_add]
  refine Z.add_mem ?_ ?_
  · rw [add_comm a b,pow_add,mul_smul]; exact Z.smul_mem _ ha
  · rw [pow_add,mul_smul]; exact Z.smul_mem _ hb

theorem cleared_mul {x : V i} (hx : T.Cleared V i s x) {y : R i}
    (hy : ∃ k : ℕ, ∃ p : Poly ι A, T.factor i i ^ k * y = T.eval i p) : T.Cleared V i s (y • x) := by
  let : ∀ j, Module (Poly ι A) (V j) := T.action V
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,p,hp⟩ := hy
  refine ⟨a+b,?_⟩
  have he : prod A i ^ (a+b) • (y • x) = p • (prod A i ^ a • x) := by
    change T.eval i (prod A i ^ (a+b)) • (y • x) = T.eval i p • (T.eval i (prod A i ^ a) • x)
    simp only [map_pow,map_mul,T.eval_prod,smul_smul,pow_add,mul_assoc,hp,mul_comm (T.eval i p)]
  rw [he]
  exact Submodule.smul_mem _ p ha

theorem finite_type [∀ i, Module.Finite (R i) (V i)] (h : T.Quotient) :
    letI := T.action V
    Sheaf.FiniteType (A := A) (V := V) := by
  let : ∀ j, Module (Poly ι A) (V j) := T.action V
  intro j
  obtain ⟨t,ht⟩ := Module.Finite.fg_top (R := R j) (M := V j)
  refine ⟨t,fun x => ?_⟩
  change T.Cleared V j t x
  have hx : x ∈ Submodule.span (R j) (t : Set (V j)) := by rw [ht]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact T.cleared_mem V j t x hx
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy => exact T.cleared_add V j t hx hy
  | smul a x _ hx => exact T.cleared_mul V j t hx (h j a)

end Space

end Clear

/-!
## Coherent finiteness without a given homogeneous presentation
-/

section Field

open Koszul Coherent MvPolynomial
open scoped Classical

namespace Space.Modules

variable {ι A : Type} [LinearOrder ι] [Fintype ι] [CommRing A] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {T : Space A R}
  {V : Face ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, Module (R i) (V i)]
  (P : T.Modules V)

def diagram : Cartan.Diagram (index ι) V where
  map h := (P.res h).toAddMonoidHom
  comp h g x := P.comp h g x

def cech : (∀ i, V i) →ₗ[A] (∀ i, V i) :=
  letI := T.action V
  P.sheaf.cech

theorem cech_apply (x : ∀ i, V i) : P.cech x = P.diagram.boundary x := rfl

variable [IsNoetherianRing A] [∀ i, IsScalarTower A (R i) (V i)] [∀ i, Module.Finite (R i) (V i)]

theorem cohomology (h : GradedFinite ι A) (hq : T.Quotient) : Gauss.finiteCohomology P.cech := by
  let : ∀ i, Module (Poly ι A) (V i) := T.action V
  let : ∀ i, IsScalarTower A (Poly ι A) (V i) := T.tower V
  exact P.sheaf.cohomology h (T.finite_type V hq)

end Space.Modules

end Field

end
end SharpPeriods.Sheaves
