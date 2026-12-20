module

public import PeriodPureTwists.Restriction

@[expose] public section

/-! # Homogeneous twists on the standard projective cover. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwists
open Koszul Coherent


structure Claims : Prop where
  acyclic : ∀ (ι A : Type) [LinearOrder ι] [Fintype ι] [CommRing A]
    (j : ℕ) (d : Fin j → ℤ) (c : ℤ), (∀a,d a-c < Fintype.card ι) → (∀a,c < d a) →
    ∀x : (twist ι A d).OpenRow c, (twist ι A d).cech c x=0 → ∃y,(twist ι A d).cech c y=x
  constants : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] [Nonempty ι] (x : (W ι).OpenRow 0),
    (W ι).cech 0 x = 0 → ∃y, ∃b : ℂ, ∀t,
      (read t 0 ((x - (W ι).cech 0 y) t)).val =
        if t.val.card = 1 then algebraMap ℂ (D t) b else 0
  degreeZero : ∀ (ι : Type) [LinearOrder ι] (S : Face ι) (x : D S), x∈piece S 0 ↔ x∈U S
  functorial : ∀ (ι : Type) [LinearOrder ι] (S T : Face ι) (h : S ≤ T) (c : ℤ)
    (x : (W ι).localPiece c S.val),
    (read T c ((W ι).res c h x)).val = widen h (read S c x).val

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ => vanishes, fun _ _ _ _ => scalar_zero,
    fun _ _ S => chart S, fun _ _ _ _ => restrict⟩

end SharpPeriods.PureTwists
