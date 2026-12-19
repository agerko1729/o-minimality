module

public import PeriodFiltered.Components

@[expose] public section

/-!
# The relative system of a smooth closed pair
-/

namespace SharpPeriods.Filtered

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Naturality from agreement on projective coordinates
-/

section Unique

open Koszul Sheaves MvPolynomial
open scoped Classical

variable {ι K P : Type} [LinearOrder ι] [CommRing K] [CommRing P] [Algebra K P]
  {R S : Face ι → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
  (X : Sheaves.Space K R) (Y : Sheaves.Space K S) {a b : Face ι}

theorem equal (hq : X.Quotient) (f g : R a →ₐ[K] P) (he : ∀ c, f (X.x a c) = g (X.x a c)) : f = g := by
  have hu (p : MvPolynomial ι K) : f (X.eval a p) = g (X.eval a p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [Space.eval]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => simp only [map_mul,Space.eval_X,hp,he]
  have hq' := hu (Sheaves.prod K a)
  rw [X.eval_prod] at hq'
  refine AlgHom.ext fun x => ?_
  obtain ⟨k,p,hp⟩ := hq a x
  have ht := hu p
  rw [← hp,map_mul,map_mul,map_pow,map_pow,← hq'] at ht
  exact (((X.unit_factor _ _ le_rfl).map f).pow k).mul_left_cancel ht

def Coordinates (f : ∀ a, R a →ₐ[K] S a) := ∀ a b, f a (X.x a b) = Y.x a b

theorem natural (hq : X.Quotient) (f : ∀ a, R a →ₐ[K] S a) (he : Coordinates X Y f) (g : a ≤ b) :
    (f b).comp (X.res g) = (Y.res g).comp (f a) := by
  apply equal X hq
  intro c
  change f b (X.res g (X.x a c)) = Y.res g (f a (X.x a c))
  apply (Y.invert b (pivot a) (g (pivot_mem a))).mul_left_cancel
  rw [he,← Y.ratio,← he b (pivot a),← map_mul,← X.ratio,he]

end Unique

/-!
## Embedded diagrams with ordinary forms
-/

section Embedded

open Cartan Koszul Spread
open scoped Classical

variable {s : ℕ} (A : Index (Fin s)) {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K]
  (R : Product (Fin s) (Face ι) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

/-- An algebraic diagram of inclusions, in ordinary smooth
coordinates. The incidence maps agree on homogeneous ratios. -/
structure Embedded where
  refl : Reflexive A
  later : Later A
  space : ∀ i, Sheaves.Space K (part R i)
  quotient : ∀ i, (space i).Quotient
  localized : ∀ i, (space i).Localized
  smooth : ∀ j, ∃ P : Spread.Smooth K (R j), P.logarithmic = ∅
  restriction : ∀ {i j}, A.below i j → ∃ f : ∀ a, R ⟨i,a⟩ →ₐ[K] R ⟨j,a⟩, Coordinates (space i) (space j) f

namespace Embedded

variable {A R} (T : Embedded (K := K) A R)

def map {i j} (f : A.below i j) := (T.restriction f).choose

omit [Fintype ι] in
theorem ratios {i j} (f : A.below i j) : Coordinates (T.space i) (T.space j) (T.map f) := (T.restriction f).choose_spec

def components : Components (K := K) A R where
  refl := T.refl
  later := T.later
  space := T.space
  quotient := T.quotient
  localized := T.localized
  patch j := (T.smooth j).choose
  boundary i := Proper.no_boundary _ _ (fun a => (T.smooth ⟨i,a⟩).choose_spec)
  map := T.map
  identity i a := equal (T.space i) (T.quotient i) _ _ (T.ratios (T.refl i) a)
  comp {i j k} f g a := by
    refine equal (T.space i) (T.quotient i) _ _ fun b => ?_
    rw [AlgHom.comp_apply,T.ratios f,T.ratios g,T.ratios]
  natural {i j} f _ _ g := Filtered.natural _ _ (T.quotient i) (T.map f) (T.ratios f) g
  compatible {i j} _ a := by simp [Spread.Smooth.Preserves,(T.smooth ⟨i,a⟩).choose_spec]

theorem origin {n : ℕ} {D : SharpPeriods.Lattice.Calculus K (Fin n)} (h : Commuting D) :
    Mixed.Origin (T.components.family.connection h) := T.components.origin h

end Embedded

end Embedded

/-!
## The relative system of a smooth closed pair
-/

section SmoothPair

open Cartan Koszul Spread
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K]
  (R : Product (Fin 2) (Face ι) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

structure SmoothPair where
  space : ∀ i, Sheaves.Space K (part R i)
  quotient : ∀ i, (space i).Quotient
  localized : ∀ i, (space i).Localized
  smooth : ∀ j, ∃ P : Spread.Smooth K (R j), P.logarithmic = ∅
  pull : ∀ a, R ⟨0,a⟩ →ₐ[K] R ⟨1,a⟩
  ratios : Coordinates (space 0) (space 1) pull

namespace SmoothPair

variable {R} (T : SmoothPair (K := K) R)

def embedded : Embedded (K := K) arrow R where
  refl := arrow_refl
  later := arrow_later
  space := T.space
  quotient := T.quotient
  localized := T.localized
  smooth := T.smooth
  restriction {i j} h := by
    change i ≤ j at h
    by_cases e : i = j
    · subst i; exact ⟨fun _ => AlgHom.id _ _,fun _ _ => rfl⟩
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i; subst j
    exact ⟨T.pull,T.ratios⟩

def family : Spread.Family K (relative ι) R := T.embedded.components.family

theorem pull_eq (a : Face ι) (g : (relative ι).below ⟨0,a⟩ ⟨1,a⟩) : T.family.map g = T.pull a := by
  have h : T.embedded.map g.1 a = T.pull a := by
    refine equal (T.space 0) (T.quotient 0) _ _ fun b => ?_
    exact (T.embedded.ratios g.1 a b).trans (T.ratios a b).symm
  refine AlgHom.ext fun x => ?_
  change (T.space 1).res le_rfl (T.embedded.map g.1 a x) = _
  rw [(T.space 1).id,h]

theorem origin {n : ℕ} {D : SharpPeriods.Lattice.Calculus K (Fin n)} (h : Commuting D) :
    Mixed.Origin (T.family.connection h) := T.embedded.origin h

end SmoothPair

end SmoothPair

end
end SharpPeriods.Filtered
