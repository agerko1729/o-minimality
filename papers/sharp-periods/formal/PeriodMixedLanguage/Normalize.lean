module

public import PeriodMixedFlags

@[expose] public section

/-!
# Reading rational polarized Betti data from a filtered differential module
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open GeometricPeriods MixedComparison PerversePeriods MixedFlags
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
  {n : Fin l → ℕ} (z : Data P n) (a : Fin l → ℤ)

abbrev weights i x := z.1.W x i
abbrev hodge p x := z.1.G x p

def Induced := ∀ x i j,j ≤ n i+1 → z.1.H x i j = preimage (weights z) (hodge z) i (a i+j) x

/-- Outside the finite index interval only the two actual filtrations
matter. Use the induced filtration there too. -/
def normalized (h : Induced z a) : (betti (weights z) (hodge z) a).Polarization n where
  first := z.2.first
  last := z.2.last
  H := z.2.H
  induced x i j hj v := by
    change v.val ∈ preimage _ _ _ _ _ ↔ _
    rw [← h x i j hj]
    exact z.2.induced x i j hj v
  flat := z.2.flat

def system (h : Induced z a) (r : RationalHodge.RationalData z)
    (iv : ∀ j,j+1 < l → k j < k (j+1)) (ix : ∀ i,2 * a i + n i = k i.val) : System P l k where
  W := weights z
  G := hodge z
  n := n
  a := a
  graded := normalized z a h
  rational := ⟨r.rational,r.conjugation,r.values⟩
  increasing := iv
  index := ix

variable (A : Realization P d) (Y : PerverseMorphisms.Flags A l k)

theorem induces : Induced (data Y.graded) Y.steps.shift := fun x i j hj =>
  MixedStrictness.induced (Y.steps.induced i j hj)
    (MixedStrictness.lift_all A.image Y.steps Y.graded x (Y.steps.shift i+j) i.succ)

def extract := system (data Y.graded) _ (induces A Y) Y.rational Y.indexed.1 Y.indexed.2

theorem accept : Accepted (extract A Y) A := by
  have w := RationalHodge.weights Y.graded
  let H := FilteredAction.filtered A.L (F:=A.image.F) rfl Y.steps
  exact ⟨fun i x => w.le x i,w.parallel,(HodgeFlags.variation A _).mpr
    ⟨H.G,fun _ _ => rfl,H.decreases,H.compatible⟩⟩

end SharpPeriods.MixedLanguage
