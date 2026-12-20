module

public import PeriodCurveTest.Monodromy
public import PeriodCurveTest.ArcPlace
public import PeriodCurveTest.Spectrum

@[expose] public section

/-!
# Equivalence of the two curve criteria, including all places at infinity
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter Matrix Exponential DiscGerm

namespace Expansion

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  {T : Trait ℂ R L} (V : Expansion T) {r : ℕ}
  {B : Matrix (Fin r) (Fin r) L}

/-- Any fundamental solution has the same spectral criterion. -/
theorem quasi {c : ℝ} {D : ℂ → Mat r} (F : Disc.LogSolution D c)
    (hd : RepMat V.field B D) (hr : Nearby.Regular (T.euler B)) : QuasiUnipotent F.M := by
  obtain ⟨P,q,hp,hu,ht⟩ := hr
  obtain ⟨H⟩ := T.frame B P hp hu ht.stable
  obtain ⟨_,_,G,he⟩ := V.gauge H F hd
  rw [← he,spectrum_iff G (V.continuous H.A)]
  exact rational_of_factors ((V.packet_iff H q).mp ht)

end Expansion

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {n r : ℕ} {u : Fin n → A} {Y : Fin n → Matrix (Fin r) (Fin r) A}

theorem Test.monodromy (h : Test u Y) : Monodromy u Y := by
  intro c γ F
  obtain ⟨B⟩ := γ.place
  have he (x : A) : Rep (B.V.field (B.f x)) (fun z => γ.point z x) := B.value x ▸ γ.germ_rep x
  exact B.V.quasi F (B.V.pulls B.f γ he u Y) (h B.R B.L B.T B.f)

theorem test_iff : Test u Y ↔ Stable u Y ∧ Monodromy u Y :=
  ⟨fun h => ⟨h.stable,h.monodromy⟩,fun h => h.1.test h.2⟩

/-- It suffices to give one fundamental solution with
quasi-unipotent monodromy for each arc, on any smaller disc. -/
theorem Stable.of_one (hs : Stable u Y) (hm : ∀ (c : ℝ) (γ : Arc A c),
    ∃ c' ≤ c, ∃ F : Disc.LogSolution (γ.matrix u Y) c', QuasiUnipotent F.M) : Test u Y := by
  intro R L _ _ _ _ _ _ _ _ _ T f
  obtain ⟨P,hp,hu,ht⟩ := hs R L T f
  obtain ⟨V⟩ := T.expansion
  obtain ⟨c,γ,hγ⟩ := (V.arcs f).exists
  obtain ⟨_,_,F,hF⟩ := hm c γ
  obtain ⟨q,_,hq⟩ := V.exponents F (V.pulls f γ hγ u Y) hF hp hu (fun {_} hx => ht _ hx)
  exact ⟨P,q,hp,hu,hq⟩

end SharpPeriods.CurveTest
