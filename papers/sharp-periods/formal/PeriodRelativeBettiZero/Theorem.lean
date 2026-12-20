module

public import PeriodRelativeBettiZero.Form
public import PeriodRelativeBettiZero.Topology

@[expose] public section

/-!
# Finite degree-zero monodromy with the integral positive permutation pairing
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open AlgebraicGeometry GeometricPeriods RationalHodge FiniteHodge
open scoped Schemes

structure Claims : Prop where
  components : ∀ T : TopPair.{0}, Nonempty (indices T ≃ Unmarked T) ∧
    ∀ i : indices T, inc T 0 (integers T i) = generators T i
  transport : ∀ {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (F : Family A X)
    (h : Local.Stable F) {s t : A} (γ : Path s t) (u : unitInterval) {x : A} (hx : γ u = x),
    ∃ g : indices (F.pair s) ≃ indices (F.pair x),
    RationalHodge.chain F 0 h γ u hx = (generators (F.pair s)).equiv (generators (F.pair x)) g
  geometric : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S), P.degree = 0 →
    FiniteMonodromy P ∧ Nonempty (Form P) ∧
      ∀ a b : Schemes.Point S, (Set.range (fun γ : Path a b => Move P γ)).Finite

theorem verified : Claims where
  components T := ⟨⟨unmarked T⟩,inc_basis T⟩
  transport F h _ _ γ u _ hx := permutation F h γ u hx
  geometric P h := ⟨finite P h,⟨form P h⟩,between P h⟩

end SharpPeriods.RelativeBetti.Zero
