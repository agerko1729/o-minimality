module

public import PeriodPureAll.Marking

@[expose] public section

/-! # Canonical mixed Hodge structures on smooth open curves in all degrees -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PureAll
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

open PurePunctured PurePunctured.Compactification
structure Claims:Prop where
  finite :∀{U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)(k:ℕ),
    DeligneEffective.Effective (D.mixed m k) ∧ DeligneGradedPolarization.All (D.mixed m k) ∧
    (k≠1 → ∀j:ℤ,(D.mixed m k).W j=(if j<k then ⊥ else ⊤) ∧ (D.mixed m k).F j=(if 2*j≤k then ⊤ else ⊥)) ∧
    (D.Z.Nonempty → Subsingleton (betti M 2)) ∧ Subsingleton (betti M (k+3))
  pairs :∀{U Y:Space}(D:Compactification U)(b:Y⟶U)[IsClosedImmersion b.left](k:ℕ),
    DeligneEffective.Effective (D.relative (D.marking b) k) ∧
    DeligneGradedPolarization.All (D.relative (D.marking b) k)
  independent :∀{U:Space}(D E:Compactification U){M:Mark U}(s:Allowed M)(k:ℕ),E.relative s k=D.relative s k
  maps :∀{U V:Space}(D:Compactification U)(E:Compactification V){M:Mark U}{N:Mark V}(s:Allowed M)(t:Allowed N)
    (f:U⟶V)(u:MapsTo (along f) M N)(k:ℕ),
    (E.relative t k).Maps (D.relative s k) (RelativeBetti.pull k (DeligneMarked.arrow f u))

theorem verified:Claims where
  finite D _ m k:=⟨D.effective m k,D.graded m k,D.even m k,D.two m,D.above m k⟩
  pairs D b _ k:=⟨D.relative_effective (D.marking b) k,D.relative_graded (D.marking b) k⟩
  independent D E _ s k:=D.relative_independent s E k
  maps D E _ _ s t f u k:=D.all_maps E s t f u k

end SharpPeriods.PureAll
