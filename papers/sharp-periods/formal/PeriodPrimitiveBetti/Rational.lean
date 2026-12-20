module

public import PeriodPrimitiveBetti.Change
public import PeriodPrimitiveBetti.Polarization

@[expose] public section

/-!
# The primitive numerator and its denominator over the original rational field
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
open KashiwaraWeights (Chain)
open AdmissibleBetti (NQ MQ)
open RelativeBetti.Monodromy (scalar)

abbrev qspace := space (AdmissibleBetti.rational (weights T) s) (MQ γ (weights T) (centers k)) (centers k) (NQ P γ) i j
abbrev qlow := low (AdmissibleBetti.rational (weights T) s) (MQ γ (weights T) (centers k)) (centers k) i j

def Comparison :=
  SaitoNearby.Matches (scalar P s).toAddMonoidHom (qspace T i γ j) (primitive T i γ Z j) ∧
  SaitoNearby.Matches (scalar P s).toAddMonoidHom (qlow T i γ j) (base T i Z j)

variable (p : SaitoNearby.Stalk γ (weights T) (centers k) Z)
include h p
theorem comparison : Comparison T i γ Z j := by
  have t := BoundaryMixed.admissibleWeights T h
  have r := t.stalk γ
  let c : Chain (weights T s) (centers k) := ⟨t.first _,t.last _,t.increases _,SaitoNearby.strict_centers T⟩
  let q : Chain (AdmissibleBetti.rational (weights T) s) (centers k) :=
    ⟨r.first,r.last,fun _ _ e _ v => t.increases _ e v,c.strict⟩
  obtain ⟨_,b,e,m⟩ := AdmissibleBetti.bases P s
  have f := AdmissibleScalars.expansion b e (scalar P s) m (AdmissibleBetti.compare P γ) (t.scalar_space (s:=s))
  exact agrees q c (q.reverse p.rational.direct.nearby) (c.reverse p.nearby.relative) i j f


end SharpPeriods.PrimitiveBetti
