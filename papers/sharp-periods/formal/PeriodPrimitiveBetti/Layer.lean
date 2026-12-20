module

public import PeriodPrimitiveBetti.Form

@[expose] public section

/-!
# Monodromy and primitive decomposition on the actual limiting relative cohomology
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


abbrev layer := KashiwaraPrimitive.layer L B (u+j)
abbrev base := KashiwaraPrimitive.below L A B (u+j)
abbrev primitive := KashiwaraPrimitive.primitive L A B u N j
abbrev types := KashiwaraPrimitive.hodge L A B u N j
abbrev Decomposition := KashiwaraPrimitive.Decomposition L A B u N j

def form (x y : V P s) := (-Complex.I)^j * value T s i x ((N^j) y)

variable {γ Z} (p : SaitoNearby.Stalk γ (BoundaryMixed.weights T) (KashiwaraDisc.centers k) Z)
include p h
theorem total : KashiwaraPrimitive.Data L A B N ∧ KashiwaraPrimitive.Lefschetz L A B u N := by
  have c := BoundaryMixed.admissibleWeights T h
  let r : KashiwaraWeights.Chain (BoundaryMixed.weights T s) (KashiwaraDisc.centers k) :=
    ⟨c.first _,c.last _,c.increases _,SaitoNearby.strict_centers T⟩
  have t := r.reverse p.nearby.relative
  refine ⟨⟨MixedSubobjects.finite _,?_,?_,r.mono (Fin.castSucc_le_succ _),t.stable _,t.stable _,p.nearby.operate⟩,
    t.injective i,t.surjective i⟩
  · exact Eq.mp (congrArg (MixedSubobjects.System.Sub L) (r.previous i)) <| p.nearby.steps _
  exact Eq.mp (congrArg (MixedSubobjects.System.Sub L) (r.exact_step i)) <| p.nearby.steps _

theorem decomposition : Decomposition T i γ Z j := by
  obtain ⟨a,b⟩ := total T D h i p
  exact a.decompose j b

theorem stable_power {x : V P s} (hx : x∈B) : (N^j) x∈B :=
  KashiwaraGlue.stable_power (total T D h i p).1.stable' j hx


end SharpPeriods.PrimitiveBetti
