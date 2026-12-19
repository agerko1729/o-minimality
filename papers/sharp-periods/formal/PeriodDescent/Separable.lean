module

public import PeriodDescent.Tables

@[expose] public section

/-!
# Finitely generated differential rings on the algebraic cover
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Finite tests for prime derivatives
-/

section Test

open SharpPeriods.Lattice Arithmetic
open scoped Classical

variable {K : Type} [Field K] {ι : Type*} (D : Calculus K ι)

/-- A coordinate whose second derivative vanishes for each
ordinary coordinate direction. -/
def Elementary (x : K) := ∀ i, D.diff i (D.diff i x) = 0

/-- The vanishing of a derivation in a residual ring on the
elementary coordinates forces its vanishing on this expression.
Only finitely many elements of the characteristic-zero field
need to be integral for the test. -/
def Detects (s : Set K) (x : K) :=
  ∀ (T : Subring K), s ⊆ T → ∃ hx : x ∈ T, ∀ (R : Type) [CommRing R] (f : T →+* R) (U : RingDerivative R),
    (∀ a : T, Elementary D a → U.op (f a) = 0) → U.op (f ⟨x,hx⟩) = 0

def Detected (x : K) := ∃ s : Set K, s.Finite ∧ Detects D s x

variable {D} {x y : K}

theorem Elementary.detected (h : Elementary D x) : Detected D x :=
  ⟨{x},finite_singleton _,fun _ ht => ⟨ht rfl,fun _ _ _ _ he => he _ h⟩⟩

theorem Detected.add (hx : Detected D x) (hy : Detected D y) : Detected D (x+y) := by
  obtain ⟨s,hs,h⟩ := hx
  obtain ⟨t,ht,h'⟩ := hy
  refine ⟨s ∪ t,hs.union ht,fun T hT => ?_⟩
  obtain ⟨a,ha⟩ := h T (subset_union_left.trans hT)
  obtain ⟨b,hb⟩ := h' T (subset_union_right.trans hT)
  refine ⟨T.add_mem a b,fun R _ f U he => ?_⟩
  change U.op (f ((⟨x,a⟩ : T) + ⟨y,b⟩)) = 0
  rw [map_add,map_add,ha _ _ _ he,hb _ _ _ he,add_zero]

theorem Detected.mul (hx : Detected D x) (hy : Detected D y) : Detected D (x*y) := by
  obtain ⟨s,hs,h⟩ := hx
  obtain ⟨t,ht,h'⟩ := hy
  refine ⟨s ∪ t,hs.union ht,fun T hT => ?_⟩
  obtain ⟨a,ha⟩ := h T (subset_union_left.trans hT)
  obtain ⟨b,hb⟩ := h' T (subset_union_right.trans hT)
  refine ⟨T.mul_mem a b,fun R _ f U he => ?_⟩
  change U.op (f ((⟨x,a⟩ : T) * ⟨y,b⟩)) = 0
  rw [map_mul,U.product,ha _ _ _ he,hb _ _ _ he,zero_mul,mul_zero,add_zero]

theorem Detected.inv (hx : Detected D x) : Detected D x⁻¹ := by
  by_cases e : x = 0
  · simpa [e] using hx
  obtain ⟨s,hs,h⟩ := hx
  refine ⟨insert x⁻¹ s,hs.insert _,fun T hT => ?_⟩
  obtain ⟨a,ha⟩ := h T ((subset_insert ..).trans hT)
  have b : x⁻¹ ∈ T := hT (mem_insert ..)
  refine ⟨b,fun R _ f U he => ?_⟩
  have hf : f ⟨x,a⟩ * f ⟨x⁻¹,b⟩ = 1 := by
    rw [← map_mul,show (⟨x,a⟩ : T) * ⟨x⁻¹,b⟩ = 1 from Subtype.ext (mul_inv_cancel₀ e),map_one]
  exact U.fixed_inv (ha _ _ _ he) hf

theorem detect_family {J : Type*} [Finite J] (x : J → K) (h : ∀ i, Detected D (x i)) :
    ∃ s : Set K, s.Finite ∧ ∀ i, Detects D s (x i) := by
  choose s hs hd using h
  exact ⟨⋃ i, s i,finite_iUnion hs,fun i T hT => hd i T ((subset_iUnion s i).trans hT)⟩

end Test

/-!
## Separability forces residual derivations to vanish
-/

section Jets

open SharpPeriods.Lattice Arithmetic Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type*} (D : Calculus L ι)

def Jet (x y z : L) := ∃ s : Set L, s.Finite ∧ ∀ (T : Subring L), s ⊆ T →
  ∃ (a : x ∈ T) (b : y ∈ T) (c : z ∈ T), ∀ (R : Type) [CommRing R] (f : T →+* R) (U : RingDerivative R),
    (∀ t : T, Elementary D t → U.op (f t) = 0) → U.op (f ⟨y,b⟩) = f ⟨z,c⟩ * U.op (f ⟨x,a⟩)

variable {D} {x y z u v : L}

theorem Detected.jet (h : Detected D y) (x : L) : Jet D x y 0 := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨insert x s,hs.insert _,fun T hT => ?_⟩
  obtain ⟨hy,hh⟩ := h T ((subset_insert ..).trans hT)
  exact ⟨hT (mem_insert ..),hy,T.zero_mem,fun _ _ f _ he => by rw [hh _ _ _ he,show f ⟨0,_⟩ = 0 from map_zero f,zero_mul]⟩

theorem Jet.add (h : Jet D x y z) (g : Jet D x u v) : Jet D x (y+u) (z+v) := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,g⟩ := g
  refine ⟨s ∪ t,hs.union ht,fun T hT => ?_⟩
  obtain ⟨a,b,c,h⟩ := h T (subset_union_left.trans hT)
  obtain ⟨_,d,e,g⟩ := g T (subset_union_right.trans hT)
  refine ⟨a,T.add_mem b d,T.add_mem c e,fun _ _ f U he => ?_⟩
  change U.op (f ((⟨y,b⟩:T) + ⟨u,d⟩)) = f ((⟨z,c⟩:T) + ⟨v,e⟩) * _
  rw [map_add,map_add,map_add,h _ _ _ he,g _ _ _ he,add_mul]

theorem Jet.times (h : Jet D x y z) : Jet D x (y*x) (z*x+y) := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s,hs,fun T hT => ?_⟩
  obtain ⟨a,b,c,h⟩ := h T hT
  refine ⟨a,T.mul_mem b a,T.add_mem (T.mul_mem c a) b,fun _ _ f U he => ?_⟩
  change U.op (f ((⟨y,b⟩:T)*⟨x,a⟩)) = f ((⟨z,c⟩:T)*⟨x,a⟩+⟨y,b⟩) * _
  rw [map_mul,U.product,h _ _ _ he,map_add,map_mul,add_mul,mul_right_comm]

theorem polynomial_jet (h : ∀ y : K, Detected D (algebraMap K L y)) (x : L) (p : Polynomial K) :
    Jet D x (aeval x p) (aeval x p.derivative) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [aeval_C,derivative_C,map_zero] using (h a).jet x
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    simpa only [map_mul,map_add,aeval_X] using ih.times

theorem Jet.detected (h : Jet D x 0 z) (hz : z ≠ 0) : Detected D x := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨insert z⁻¹ s,hs.insert _,fun T hT => ?_⟩
  obtain ⟨a,b,c,h⟩ := h T ((subset_insert ..).trans hT)
  have d : z⁻¹ ∈ T := hT (mem_insert ..)
  refine ⟨a,fun R _ f U he => ?_⟩
  have hm : f ⟨z⁻¹,d⟩ * f ⟨z,c⟩ = 1 := by
    rw [← map_mul,show (⟨z⁻¹,d⟩ : T) * ⟨z,c⟩ = 1 from Subtype.ext (inv_mul_cancel₀ hz),map_one]
  have h₀ := h R f U he
  change U.op (f 0) = _ at h₀
  rw [map_zero,map_zero] at h₀
  rw [← one_mul (U.op _),← hm,mul_assoc,← h₀,mul_zero]

theorem detect_separable (h : ∀ y : K, Detected D (algebraMap K L y)) (hx : IsSeparable K x) : Detected D x := by
  have ht := polynomial_jet h x (minpoly K x)
  rw [minpoly.aeval] at ht
  exact ht.detected (Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval K x))

end Jets

/-!
## Arithmetic descent for finite extensions of complex rational fields
-/

section All

open SharpPeriods.Lattice Arithmetic Horizontal.Principal MvPolynomial Boxes

variable {L : Type} [Field L] {n d : ℕ} [Algebra (FunctionField n) L] {H : Calculus L (Fin n)}

theorem Extends.elementary (h : Extends H ordinary) {x : FunctionField n} (hx : Elementary ordinary x) :
    Elementary H (algebraMap (FunctionField n) L x) := by
  intro i
  rw [h,h,hx,map_zero]

theorem base_detected (h : Extends H ordinary) (x : FunctionField n) :
    Detected H (algebraMap (FunctionField n) L x) := by
  let f := algebraMap (FunctionField n) L
  have hp (p : CPoly n) : Detected H (f (polyMap n p)) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hv : Elementary ordinary (coefficients (n := n) a) := fun i => by simp
      exact (h.elementary hv).detected
    | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul,map_mul]
      have hv : Elementary ordinary (Nil.pos j) := fun i => by
        by_cases e : i = j <;> simp [e,Calculus.one]
      exact hp.mul (h.elementary hv).detected
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (CPoly n) x
  rw [map_div₀,div_eq_mul_inv]
  exact (hp a).mul (hp b).inv

theorem extension_detected (E : Basis (FunctionField n) L d) (h : Extends H ordinary) (x : L) : Detected H x := by
  let : Module.Finite (FunctionField n) L := E.symm.finiteDimensional
  exact detect_separable (base_detected h) (Algebra.IsSeparable.isSeparable (FunctionField n) x)

end All

/-!
## Finitely generated differential rings on the algebraic cover
-/

section Stable

open SharpPeriods.Lattice Arithmetic Horizontal.Principal
open scoped Classical

variable {L : Type} [Field L] {n d : ℕ} [Algebra (FunctionField n) L] {H : Calculus L (Fin n)}
  (E : Basis (FunctionField n) L d) (h : Extends H ordinary)

include E h in
theorem stable_extension (V : Set L) (hv : V.Finite) :
    ∃ T : Subring L, Generated T ∧ (∀ i, MapsTo (H.diff i) T T) ∧ V ⊆ T := by
  let U := data E V ∪ range (fun v : Fin n × Fin d => H.diff v.1 (vec E v.2))
  have hu : U.Finite := (data_finite E hv).union (finite_range _)
  let X := ⋃ i, (fun x => E x i) '' U
  have hx : X.Finite := finite_iUnion fun _ => hu.image _
  obtain ⟨s,hs,hr⟩ := Nil.model hx.toFinset
  let S := Nil.Generate.close s
  have hg (x : L) (hx' : x ∈ U) : integral E S x := by
    intro i
    apply hr
    exact hx.mem_toFinset.mpr (mem_iUnion.mpr ⟨i,⟨x,hx',rfl⟩⟩)
  have hi : integral E S 1 := hg 1 (Or.inl (Or.inl (Or.inl rfl)))
  have hm (i j) : integral E S (vec E i * vec E j) := hg _ (Or.inl (Or.inr ⟨(i,j),rfl⟩))
  let T := table E S hi hm
  refine ⟨T,table_generated E S hi hm ⟨s,rfl⟩,?_,fun x hx => hg x (Or.inl (Or.inl (Or.inr hx)))⟩
  intro i x hT
  rw [expand E x,map_sum]
  refine T.sum_mem fun a _ => ?_
  rw [Algebra.smul_def,H.product,h]
  have h₁ := table_map E S hi hm (E x a) (hT a)
  have h₂ := table_map E S hi hm (ordinary.diff i (E x a)) (hs i (hT a))
  exact T.add_mem (T.mul_mem h₂ (table_vec E S hi hm a)) (T.mul_mem h₁ (hg _ (Or.inr ⟨(i,a),rfl⟩)))

end Stable

end
end SharpPeriods.Descent
