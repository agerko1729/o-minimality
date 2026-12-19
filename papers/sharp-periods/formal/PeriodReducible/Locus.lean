module

public import PeriodReducible.Unions
public import PeriodThickening.Origin
public import PeriodFormalUnion.Support
public import Mathlib.RingTheory.Spectrum.Prime.Basic

@[expose] public section

/-!
# The geometric origin of the intrinsic system only depends on closed supports
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set AlgebraicPairs Embeddings FormalUnion

variable {K : Type} [Field K] {m : ℕ} (A : Covering m K)

abbrev Points := Σ i, PrimeSpectrum (A.ring i)

variable {A} (U V : Support A)

def locus : Set (Points A) := {x | x.2 ∈ PrimeSpectrum.zeroLocus (U.ideal x.1)}

theorem union_eq : locus (U.union V) = locus U ∪ locus V := by
  ext ⟨i,x⟩
  exact Set.ext_iff.mp (PrimeSpectrum.zeroLocus_inf (U.ideal i) (V.ideal i)) x

theorem inter_eq : locus (U.inter V) = locus U ∩ locus V := by
  ext ⟨i,x⟩
  exact Set.ext_iff.mp (PrimeSpectrum.zeroLocus_sup (U.ideal i) (V.ideal i)) x

variable {U V}

def includeMap (h : V.Sub U) : Hom U.variety V.variety :=
  ⟨fun _ => AlgHom.id _ _,fun _ _ _ => rfl,h⟩

variable [∀ i, Algebra.FiniteType K (A.ring i)]

theorem thick (h : V.Sub U) (e : locus U ⊆ locus V) : Thickening.Thick (includeMap h) := by
  have (i : Cech.Index m) : IsNoetherianRing (U.variety.ring i) := Algebra.FiniteType.isNoetherianRing K _
  apply Thickening.of_radical _ (fun _ => Function.surjective_id)
  intro i
  change V.ideal i ≤ (U.ideal i).radical
  apply (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp
  exact fun x hx => e (show (⟨i,x⟩ : Points A) ∈ locus U from hx)

variable [Algebra ℂ K] {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)

theorem same (e : locus U = locus V) :
    Mixed.Origin (Thickening.system Q U.variety k) ↔ Mixed.Origin (Thickening.system Q V.variety k) := by
  have h : locus (U.inter V) = locus U := by rw [inter_eq,← e,inter_self]
  exact (Thickening.origin Q k _ (thick (U.front V) h.ge)).trans
    (Thickening.origin Q k _ (thick (U.back V) (h.trans e).ge)).symm

def Geometric (L : Set (Points A)) (d : ℕ) :=
  ∃ W : Support A, locus W = L ∧ Mixed.Origin (Thickening.system Q W.variety d)

theorem criterion : Geometric Q (locus U) k ↔ Mixed.Origin (Thickening.system Q U.variety k) :=
  ⟨fun ⟨_,he,h⟩ => (same Q k he).mp h,fun h => ⟨U,rfl,h⟩⟩

end SharpPeriods.Reducible
