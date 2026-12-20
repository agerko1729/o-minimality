module

public import PeriodPrimitiveBetti.Rational

@[expose] public section

/-!
# Primitive decomposition and scalar comparison on the actual cohomology stalk
-/

noncomputable section

namespace SharpPeriods.PrimitiveBetti

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedComparison (V)
open MixedFlags (betti)
open MixedSubobjects (ofMixed)
open RationalHodge (fractions)
open AdmissibleBetti (NC)
open scoped Schemes Classical ComplexOrder
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (s : Schemes.Point S) (i : Fin l)
variable {s} (γ : Path s s) (Z : Mixed (P.lattice.carrier s)) (j : ℕ)
local notation "A" => MixedFlags.System.W T (Fin.castSucc i) s
local notation "B" => upper T s i
local notation "L" => ofMixed Z
local notation "N" => NC P γ
local notation "u" => k (Fin.val i)


open BoundaryMixed (weights)
open KashiwaraDisc (centers)

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d),MixedFlags.Accepted T D →
    ∀ (s : Schemes.Point S) (γ : Path s s) (Z : Mixed (P.lattice.carrier s)),
      SaitoNearby.Stalk γ (weights T) (centers k) Z → ∀ i j,
        Decomposition T i γ Z j ∧ Comparison T i γ Z j ∧ (Relations T i γ Z j ↔ Polarized T i γ Z j)

theorem verified : Claims := fun T D h _ g z a i j =>
  ⟨decomposition T D h i j a,comparison T D h i g z j a,polarized T D h i g z j a,Polarized.relations⟩


end SharpPeriods.PrimitiveBetti
