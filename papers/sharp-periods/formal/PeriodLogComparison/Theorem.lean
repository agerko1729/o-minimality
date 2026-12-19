module

public import PeriodCoframe.Connecting
public import PeriodFiltered.Columns
public import PeriodLogComparison.Open

@[expose] public section

/-!
# Algebraic logarithmic comparison and its Gauss–Manin consequence
-/

namespace SharpPeriods.LogComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Gauss–Manin comparison with ordinary Kähler forms on the open
-/

section Coframe

open Spread SharpPeriods.Lattice
open scoped Classical
attribute [local instance] Coframe.termsModule

variable {K J : Type} [Field K] [Fintype J] {B : Cartan.Index J} {R S : J → Type}
  [∀ j, CommRing (R j)] [∀ j, CommRing (S j)] [∀ j, Algebra K (R j)] [∀ j, Algebra K (S j)]
  {T : Family K B R} {U : Family K B S}

theorem ordinary (T : Family K B R) : Coframe.Ordinary (openFamily T) := (principal T).ordinary

namespace Open

variable (F : Open T U)

include F in
theorem ordinary : Coframe.Ordinary U := fun j => (F.chart j).smooth

variable {C : Type} [Field C] [Algebra C K] [CharZero K] {n : ℕ} (Q : Coframe.Coordinates C K (Fin n))

def deRham : (T.absolute Q.commuting).groups.Cohomology ≃ₗ[K] (F.ordinary.complex Q).groups.Cohomology :=
  (F.equivalence Q.commuting).trans (F.ordinary.model Q.commuting).cohomology.symm

theorem deRham_rule (i : Fin n) (x : (T.absolute Q.commuting).groups.Cohomology) :
    F.deRham Q ((T.connection Q.commuting).op i x) = (F.ordinary.connection Q).op i (F.deRham Q x) := by
  let e := (F.ordinary.model Q.commuting).cohomology
  change e.symm (F.induced Q.commuting ((T.connection Q.commuting).op i x)) =
    e.symm ((U.connection Q.commuting).op i (e (e.symm (F.induced Q.commuting x))))
  rw [e.apply_symm_apply,F.rule]

theorem geometric (h : Mixed.Origin (T.connection Q.commuting)) : Mixed.Origin (F.ordinary.connection Q) :=
  F.ordinary.origin Q (F.origin Q.commuting h)

variable [CharZero C] [∀ j, Algebra C (S j)] [∀ j, IsScalarTower C K (S j)]

theorem intrinsic (h : Mixed.Origin (T.connection Q.commuting)) :
    Coframe.Connecting (K := C) (F.ordinary.complex Q) Q.x (F.ordinary.connection Q) ∧
      Mixed.Origin (F.ordinary.connection Q) :=
  ⟨F.ordinary.connecting Q,F.geometric Q h⟩

end Open

section Single

variable {ι : Type} [LinearOrder ι] [Fintype ι] {A : Koszul.Face ι → Type}
  [∀ j, CommRing (A j)] [∀ j, Algebra K (A j)] {V : Family K (Koszul.index ι) A}

theorem regular (h : Proper.Atlas V) : Regular V := fun j i => (h.backwards j j le_rfl).regular i

theorem proper [CharZero K] {n : ℕ} {D : Calculus K (Fin n)} (h : Proper.Atlas V) (d : Commuting D) :
    Mixed.Origin ((openFamily V).connection d) := (regular h).origin d (.proper (h.full d))

end Single

section Layers

variable {s : ℕ} {ι : Fin s → Type} [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
  {B : Cartan.Index (Σ i, Koszul.Face (ι i))} {R : (Σ i, Koszul.Face (ι i)) → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {T : Family K B R}

theorem layered (h : Filtered.Projective T) : Regular T := by
  obtain ⟨q,hq⟩ := h
  rintro ⟨a,b⟩ i
  exact regular (hq a).some b i

theorem projective [CharZero K] {n : ℕ} {D : Calculus K (Fin n)} (h : Filtered.Projective T) (d : Commuting D) :
    Mixed.Origin ((openFamily T).connection d) := (layered h).origin d (h.origin d)

end Layers

end Coframe

/-!
## Period systems on the complement of a projective divisor
-/

section Stratum

open Descent AlgebraicChart
open scoped Classical
attribute [local instance] Coframe.termsModule

variable {n a r : ℕ} {A : Affine n a} (P : Point.Equation A r) (S : Point.Component A)
  {J : Type} [Fintype J] {B : Cartan.Index J} {R V : J → Type}
  [∀ j, CommRing (R j)] [∀ j, CommRing (V j)] [∀ j, Algebra S.K (R j)] [∀ j, Algebra S.K (V j)]
  [∀ j, Algebra ℂ (V j)] [∀ j, IsScalarTower ℂ S.K (V j)]
  {T : Spread.Family S.K B R} {U : Spread.Family S.K B V} (F : Open T U)

include F in
theorem geometric (h : Mixed.Origin (T.connection S.commutes))
    (X : Coframe.Reduction (K := ℂ) (Coframe.algebraic U) (Coframe.parameter S).x (P.atPoint S)) :
    Mixed.Geometric A P.localMatrix := by
  let : CharZero S.K := charZero_of_injective_algebraMap (algebraMap ℂ S.K).injective
  exact Coframe.geometric S F.ordinary P (F.origin S.commutes h) X

include F in
theorem unrestricted (hA : General.Semialgebraic A) (h : Mixed.Origin (T.connection S.commutes))
    (X : Coframe.Reduction (K := ℂ) (Coframe.algebraic U) (Coframe.parameter S).x (P.atPoint S)) :
    GraphsOn A P.localMatrix 1 := ((geometric P S F h X).admissible hA).unrestricted

section Canonical

variable {s : ℕ} {ι : Fin s → Type} [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
  {C : Cartan.Index (Σ i, Koszul.Face (ι i))} {E : (Σ i, Koszul.Face (ι i)) → Type}
  [∀ j, CommRing (E j)] [∀ j, Algebra S.K (E j)] [∀ j, Algebra ℂ (E j)] [∀ j, IsScalarTower ℂ S.K (E j)]
  {W : Spread.Family S.K C E}

theorem open_graph (hA : General.Semialgebraic A) (h : Filtered.Projective W)
    (X : Coframe.Reduction (K := ℂ) (Coframe.algebraic (openFamily W)) (Coframe.parameter S).x (P.atPoint S)) :
    GraphsOn A P.localMatrix 1 := unrestricted P S (layered h).open hA (h.origin S.commutes) X

end Canonical

end Stratum

/-!
## Algebraic logarithmic comparison and its Gauss–Manin consequence
-/

section Claims

open Descent SharpPeriods.Lattice AlgebraicChart
open scoped Classical
attribute [local instance] Coframe.termsModule

structure Claims : Prop where
  localization : ∀ (K R S : Type) [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (_ : Spread.Smooth K R) (f : R →ₐ[K] S) (q : R),
    Proper.Localized f.toRingHom q → ∃ U : Spread.Smooth K S, U.logarithmic = ∅
  comparison : ∀ (K J : Type) [Field K] [CharZero K] [Fintype J] (B : Cartan.Index J)
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (T : Spread.Family K B R)
    (C : Type) [Field C] [Algebra C K] (n : ℕ) (Q : Coframe.Coordinates C K (Fin n)),
    Regular T → ∃ e : (T.absolute Q.commuting).groups.Cohomology ≃ₗ[K] ((ordinary T).complex Q).groups.Cohomology,
    ∀ i x, e ((T.connection Q.commuting).op i x) = ((ordinary T).connection Q).op i (e x)
  projective : ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (ι : Fin s → Type)
    [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)] (B : Cartan.Index (Σ i, Koszul.Face (ι i)))
    (R : (Σ i, Koszul.Face (ι i)) → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (T : Spread.Family K B R) (n : ℕ) (D : Calculus K (Fin n)) (h : Spread.Commuting D),
    Filtered.Projective T → Mixed.Origin ((openFamily T).connection h)
  branch : ∀ (n a r : ℕ) (A : Affine n a) (S : Point.Component A) (P : Point.Equation A r)
    (J : Type) [Fintype J] (B : Cartan.Index J) (R V : J → Type)
    [∀ j, CommRing (R j)] [∀ j, CommRing (V j)] [∀ j, Algebra S.K (R j)] [∀ j, Algebra S.K (V j)]
    [∀ j, Algebra ℂ (V j)] [∀ j, IsScalarTower ℂ S.K (V j)]
    (T : Spread.Family S.K B R) (U : Spread.Family S.K B V), Open T U →
    General.Semialgebraic A → Mixed.Origin (T.connection S.commutes) →
    Coframe.Reduction (K := ℂ) (Coframe.algebraic U) (Coframe.parameter S).x (P.atPoint S) → GraphsOn A P.localMatrix 1

theorem verified : Claims where
  localization _ _ _ _ _ _ _ _ P f _ h := affine P f h
  comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q h := ⟨h.open.deRham Q,h.open.deRham_rule Q⟩
  projective _ _ _ _ _ _ _ _ _ _ _ _ _ _ h p := projective p h
  branch _ _ _ _ S P _ _ _ _ _ _ _ _ _ _ _ _ _ F ha h X := unrestricted P S F ha h X

end Claims

end
end SharpPeriods.LogComparison
