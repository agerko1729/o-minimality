module

public import PeriodFiniteHodge.Transport

@[expose] public section

/-!
# A global parallel integral polarization from finite monodromy
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open AlgebraicBundle
variable {s t u : Schemes.Point S} (γ : Path s t) (δ : Path t u)

open Filter RelativeBetti
open scoped Topology

def center {X : Type} [TopologicalSpace X] (x : X) : X := (ZerothHomotopy.mk_surjective (ZerothHomotopy.mk x)).choose

theorem reaches {X : Type} [TopologicalSpace X] (x : X) : Joined x (center x) :=
  Quotient.exact (ZerothHomotopy.mk_surjective (ZerothHomotopy.mk x)).choose_spec.symm

theorem centers {X : Type} [TopologicalSpace X] {a b : X} (w : Path a b) : center a = center b := by
  have h : ZerothHomotopy.mk a = ZerothHomotopy.mk b := Quotient.sound ⟨w⟩
  exact congrArg (fun x => (ZerothHomotopy.mk_surjective x).choose) h

def form (h : FiniteMonodromy P) : Form P where
  B x := sum P h x (center x)
  good x := positive P h (reaches x)
  flat γ a b := by rw [← centers γ,invariant]

theorem Form.local (b : Form P) (a c : ∀ x, V P x) (ha : a ∈ P.germs s) (hc : c ∈ P.germs s) :
    ∀ᶠ t in 𝓝 s, b.B t (RationalHodge.conjugate (P.lattice.full t) (a t)) (c t) =
      b.B s (RationalHodge.conjugate (P.lattice.full s) (a s)) (c s) := by
  obtain ⟨U,hU,hu⟩ := ha
  obtain ⟨W,hW,hw⟩ := hc
  filter_upwards [(contracts_scheme S).joins s _ (inter_mem hU hW)] with t ht
  obtain ⟨γ,hγ⟩ := ht
  have m : MapsTo (Move P γ).toLinearMap (P.lattice.carrier s) (RationalHodge.fractions (P.lattice.carrier t)) :=
    fun v hv => RationalHodge.integral _ ((RationalHodge.lattice P γ 1 γ.target v).mpr hv)
  have e := RationalHodge.natural (P.lattice.full s) (P.lattice.full t) (Move P γ).toLinearMap m (a s)
  rw [follows P γ hu (fun i => (hγ i).1),follows P γ hw (fun i => (hγ i).2)]
  exact (congrArg (fun z => b.B t z (Move P γ (c s))) e).trans (b.flat γ _ _)

end SharpPeriods.FiniteHodge
