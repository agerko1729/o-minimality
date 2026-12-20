module

public import PeriodMixedLanguage.Normalize

@[expose] public section

/-!
# Recovery of prescribed indexed Betti data on the canonical period bundle
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open GeometricPeriods MixedComparison PerversePeriods MixedFlags
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
  {n : Fin l → ℕ} (z : Data P n) (a : Fin l → ℤ)

variable (T : System P l k) (A B : Realization P d)

theorem equivalent : Accepted T A ↔ Accepted T B := by
  have e := HodgeFlags.independent A T.G B
  exact ⟨fun c => ⟨c.rising,c.parallel,e.mp c.filtered⟩,fun c => ⟨c.rising,c.parallel,e.mpr c.filtered⟩⟩

theorem reconstruct (u : Data P T.n) (b : Fin l → ℤ)
    (h : Induced u b) (r : RationalHodge.RationalData u)
    (iv : ∀ j,j+1 < l → k j < k (j+1)) (ix : ∀ i,2 * b i + T.n i = k i.val)
    (e : u = ⟨betti T.W T.G T.a,T.graded⟩) (f : b = T.a) : system u b h r iv ix = T := by
  subst u
  subst b
  rfl

theorem recover (h : Accepted T A) : extract A (moduleFlags T A h) = T :=
  reconstruct T _ _ _ _ _ _ (realizes T A h).2 (realizes T A h).1

theorem characterization : Accepted T A ↔ ∃ Y,extract B Y = T :=
  ⟨fun h => ⟨_,recover T B ((equivalent T A B).mp h)⟩,
    fun ⟨Y,e⟩ => (equivalent T A B).mpr (e ▸ accept B Y)⟩

end SharpPeriods.MixedLanguage
