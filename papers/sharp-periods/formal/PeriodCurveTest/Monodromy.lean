module

public import PeriodCurveTest.Gauge

@[expose] public section

/-!
# Regular singular curve pullbacks and actual quasi-unipotent monodromy imply rational exponents
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter Matrix Exponential DiscGerm

theorem map_packet {R : Type} [CommRing R] (ρ : R →+* ℂ) (a : ℚ →+* R)
    {r : ℕ} (A : Matrix (Fin r) (Fin r) R) (q : List ℚ) :
    (packet a A q).map ρ = factors (RingHom.id ℂ) (A.map ρ) q := by
  have he (b : ℚ) : ρ (a b) = (b:ℂ) := DFunLike.congr_fun (Subsingleton.elim (ρ.comp a) (Rat.castHom ℂ)) b
  induction q with
  | nil => exact Matrix.map_one _ (map_zero _) (map_one _)
  | cons b q ih =>
    rw [packet,factors,Matrix.map_mul,ih]
    congr 1
    ext i j
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      map_sub,map_mul,he,RingHom.id_apply]
    split <;> simp

namespace Expansion

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  {T : Trait ℂ R L} (V : Expansion T) {r : ℕ} {P : Submodule R (Row L r)}
  {B : Matrix (Fin r) (Fin r) L} (H : T.Frame B P)

theorem packet_iff (q : List ℚ) :
    (T.euler B).Tame P q ↔ factors (RingHom.id ℂ) (V.hol H.A 0) q = 0 := by
  rw [V.hol_origin,← map_packet V.residue (T.euler B).constants]
  constructor
  · intro h
    ext i j
    exact (V.residue_zero _).mpr (H.divisible h i j)
  · intro h
    refine H.tame fun i j => (V.residue_zero _).mp ?_
    exact congrArg (fun M : Mat r => M i j) h

/-- Every stable full lattice, even a resonant one, has a
rational annihilator of its residue of degree the rank. -/
theorem exponents {c : ℝ} {D : ℂ → Mat r} (F : Disc.LogSolution D c)
    (hd : RepMat V.field B D) (hq : QuasiUnipotent F.M)
    (hp : P.FG) (hu : Nearby.Full T.t P) (hs : (T.euler B).Stable P) :
    ∃ q : List ℚ, q.length = r ∧ (T.euler B).Tame P q := by
  obtain ⟨H⟩ := T.frame B P hp hu hs
  obtain ⟨a,_,G,he⟩ := V.gauge H F hd
  obtain ⟨q,hq,hf⟩ := G.factors (V.continuous H.A) (he.symm ▸ hq)
  exact ⟨q,hq,(V.packet_iff H q).mpr hf⟩

end Expansion

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {n r : ℕ} {u : Fin n → A} {Y : Fin n → Matrix (Fin r) (Fin r) A}

theorem Stable.test (hs : Stable u Y) (hm : Monodromy u Y) : Test u Y := by
  intro R L _ _ _ _ _ _ _ _ _ T f
  obtain ⟨P,hp,hu,ht⟩ := hs R L T f
  obtain ⟨V⟩ := T.expansion
  obtain ⟨c,γ,hγ⟩ := (V.arcs f).exists
  obtain ⟨F⟩ := γ.solution u Y
  obtain ⟨q,_,hq⟩ := V.exponents F (V.pulls f γ hγ u Y) (hm _ γ F) hp hu (fun {_} hx => ht _ hx)
  exact ⟨P,q,hp,hu,hq⟩

end SharpPeriods.CurveTest
