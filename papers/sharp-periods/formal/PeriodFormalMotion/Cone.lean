module

public import PeriodFormalMotion.Dilation

@[expose] public section

/-!
# The horizontal equivalence on a weighted cone
-/

namespace SharpPeriods.FormalMotion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Families of affine cones over algebraic pairs
-/

section Cone

open MvPolynomial AlgebraicPairs Embeddings SharpPeriods.FormalMotion.Dilation
open scoped Classical

variable {K ι : Type} [Field K] {m : ℕ} (A : Covering m K) (w : ι → ℕ)

structure Cone where
  positive : ∀ j, w j ≠ 0
  ideal : ∀ i, Ideal (Poly ι (A.ring i))
  along : ∀ i j (g : Le i j), ideal i ≤ (ideal j).comap (mapAlgHom (A.restrict i j g))
  base : ∀ i, A.ideal i ≤ (ideal i).comap (Dilation.base K (A.ring i) ι)
  axis : ∀ i, ideal i ≤ (A.ideal i).comap (Dilation.axis K (A.ring i) ι)
  invariant : ∀ i (t : K), ideal i ≤ (ideal i).comap (scale w t)

namespace Cone

variable {A w} (P : Cone A w)

abbrev model : Covering m K where
  ring i := Poly ι (A.ring i)
  ideal := P.ideal
  restrict i j g := mapAlgHom (A.restrict i j g)
  id i := by
    refine compare (fun a => ?_) (fun z => ?_)
    · rw [map_constant,A.id,AlgHom.id_apply,AlgHom.id_apply]
    · rw [map_var,AlgHom.id_apply]
  comp i j l f g := by
    refine compare (fun a => ?_) (fun z => ?_)
    · rw [AlgHom.comp_apply,map_constant,map_constant,map_constant,← AlgHom.comp_apply,A.comp]
    · rw [AlgHom.comp_apply,map_var,map_var,map_var]
  along := P.along

def inclusion : Hom A P.model where
  map i := Dilation.base K (A.ring i) ι
  comm i j g := AlgHom.ext fun a => map_constant (A.restrict i j g) a
  along := P.base

def retraction : Hom P.model A where
  map i := Dilation.axis K (A.ring i) ι
  comm i j g := collapse (A.restrict i j g)
  along := P.axis

def dilation (t : K) : Hom P.model P.model where
  map _ := scale w t
  comm i j g := commute w (A.restrict i j g) t
  along i := P.invariant i t

theorem fixed : P.retraction.comp P.inclusion = Hom.id A :=
  Hom.ext (funext fun _ => Dilation.fixed)

theorem zero : P.dilation 0 = P.inclusion.comp P.retraction :=
  Hom.ext (funext fun _ => Dilation.zero _ P.positive)

theorem one : P.dilation 1 = Hom.id P.model :=
  Hom.ext (funext fun _ => Dilation.one w)

instance [Fintype ι] [∀ i, Algebra.FiniteType K (A.ring i)] : ∀ i, Algebra.FiniteType K (P.model.ring i) :=
  fun i => Algebra.FiniteType.trans (S := A.ring i) inferInstance (inferInstanceAs (Algebra.FiniteType (A.ring i) (Poly ι (A.ring i))))

end Cone

end Cone

/-!
## Arbitrary systems of homogeneous polynomial equations
-/

section Homogeneous

open MvPolynomial AlgebraicPairs Embeddings SharpPeriods.FormalMotion.Dilation
open scoped Classical

variable {K ι : Type} [Field K] {m : ℕ} (A : Covering m K) (w : ι → ℕ)

variable (E : ∀ i, Set (Poly ι (A.ring i)))

def equations (i : Cech.Index m) : Ideal (Poly ι (A.ring i)) := Ideal.span (C '' (↑(A.ideal i) : Set _) ∪ E i)

theorem constants (i : Cech.Index m) {a : A.ring i} (ha : a ∈ A.ideal i) : C a ∈ equations A E i :=
  Ideal.subset_span (Or.inl ⟨a,ha,rfl⟩)

def Homogeneous := ∀ i p, p ∈ E i → ∃ d : ℕ, d ≠ 0 ∧ IsWeightedHomogeneous w p d

def Compatible := ∀ i j (h : Le i j) p, p ∈ E i → mapAlgHom (A.restrict i j h) p ∈ equations A E j

def homogeneous (hw : ∀ j, w j ≠ 0) (hd : Homogeneous A w E) (ha : Compatible A E) : Cone A w where
  positive := hw
  ideal := equations A E
  along i j g := by
    refine Ideal.span_le.mpr ?_
    rintro p (⟨a,h,rfl⟩|h)
    · change mapAlgHom (A.restrict i j g) (C a) ∈ equations A E j
      rw [map_constant]
      exact constants A E j (A.along i j g h)
    · exact ha i j g p h
  base i _ h := constants A E i h
  axis i := by
    refine Ideal.span_le.mpr ?_
    rintro p (⟨a,h,rfl⟩|h)
    · change axis K _ _ (C a) ∈ A.ideal i
      rw [axis_C];exact h
    · obtain ⟨d,hp,hg⟩ := hd i p h
      change axis K _ _ p ∈ A.ideal i
      rw [axis_zero w hw hg hp]
      exact (A.ideal i).zero_mem
  invariant i t := by
    refine Ideal.span_le.mpr ?_
    rintro p (⟨a,h,rfl⟩|h)
    · change scale w t (C a) ∈ equations A E i
      rw [scale_C]
      exact constants A E i h
    · obtain ⟨d,_,hg⟩ := hd i p h
      change scale w t p ∈ equations A E i
      rw [Dilation.homogeneous w hg t]
      exact (equations A E i).mul_mem_left _ (Ideal.subset_span (Or.inr h))

def cylinder (ι : Type) : Cone A (fun _ : ι => 1) :=
  homogeneous A _ (fun _ => ∅) (fun _ => one_ne_zero) (fun _ _ h => h.elim) (fun _ _ _ _ h => h.elim)

end Homogeneous

/-!
## The horizontal equivalence on a weighted cone
-/

section Bundle

open MvPolynomial AlgebraicPairs Embeddings SharpPeriods.FormalMotion.Dilation
open scoped Classical

variable {K ι : Type} [Field K] {m : ℕ} (A : Covering m K) (w : ι → ℕ)

namespace Cone

variable [Algebra ℂ K] {A w} (P : Cone A w)

section Auxiliary

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]

instance scalar : ∀ i, Algebra ℂ (P.model.ring i) := fun i => inferInstanceAs (Algebra ℂ (Poly ι (A.ring i)))

instance tower : ∀ i, IsScalarTower ℂ K (P.model.ring i) := fun i => inferInstanceAs (IsScalarTower ℂ K (Poly ι (A.ring i)))

def path : Homotopy.Flow P.model P.model where
  point t := P.dilation (Dilation.scalar K t)
  varies _ x := varies w x

def contracts : Retraction A P.model where
  inclusion := P.inclusion
  retraction := P.retraction
  left := by rw [P.fixed]; exact Hom.self _
  path := P.path
  first := by
    change (P.inclusion.comp P.retraction).Agrees (P.dilation (Dilation.scalar K 0))
    rw [Dilation.scalar,Complex.ofReal_zero,map_zero,P.zero]
    exact Hom.self _
  last := by
    change (P.dilation (Dilation.scalar K 1)).Agrees _
    rw [Dilation.scalar,Complex.ofReal_one,map_one,P.one]
    exact Hom.self _

end Auxiliary

variable [Fintype ι] [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

theorem bijective : Function.Bijective (Homotopy.functor P.inclusion k) := by
  let (i : Cech.Index m) : Algebra ℂ (A.ring i) := Algebra.compHom _ (algebraMap ℂ K)
  let (i : Cech.Index m) : IsScalarTower ℂ K (A.ring i) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (P.contracts.equivalence k).bijective

def equivalence := LinearEquiv.ofBijective (Homotopy.functor P.inclusion k) (P.bijective k)

theorem horizontal (τ : Derivation ℂ K K) (x) :
    P.equivalence k ((FormalConnection.gauss A k).apply τ x) =
      (FormalConnection.gauss P.model k).apply τ (P.equivalence k x) :=
  (FormalConnection.natural τ k P.inclusion x).symm

theorem origin {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) :
    Mixed.Origin (FormalComparison.intrinsic Q (FormalConnection.gauss A k)) ↔
      Mixed.Origin (FormalComparison.intrinsic Q (FormalConnection.gauss P.model k)) := by
  let T := FormalComparison.functor Q P.inclusion k
  exact ⟨T.image (P.bijective k).2,T.subspace (P.bijective k).1⟩

end Cone

end Bundle

end
end SharpPeriods.FormalMotion
