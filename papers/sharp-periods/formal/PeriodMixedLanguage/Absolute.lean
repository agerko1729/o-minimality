module

public import PeriodMixedLanguage.Intrinsic

@[expose] public section

/-!
# Intrinsic generators on locally trivial smooth affine absolute families
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open AlgebraicBundle GeometricPeriods GeometricScalar PerversePeriods SharpLN.LN SharpLN.Filtration Converse
open LocalPeriods.LocalClass (Section values)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {j : ℕ}

inductive Absolute : ∀ n,Set (RealSpace n) → Prop
  | period {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    {d : ℕ} (stratum : GeometricLanguage.Stratum S d)
    (base : IsAffine S.left) (family : GeometricProducts.Absolute P.p P.i) (products : P.space.Trivializes)
    {j : ℕ} (W : Window S j) (z : Section P.p P.i P.degree W.U.val) (f : RealSpace (j+j) → ℂ)
    (branch : Intrinsic W z f) : Absolute _ (Cycles.mapGraph W.Y (scalar ∘ f))

theorem absolute {n : ℕ} {X : Set (RealSpace n)} :
    Absolute n X ↔ GeometricScalar.Graph GeometricProducts.selection n X := by
  constructor
  · intro h
    cases h with
    | @period S _ P _ _ d stratum base family products j W z f hb =>
      let C := (PerversePeriods.canonical P d).image
      have e : GeometricProducts.selection C := ⟨⟨d,stratum,rfl⟩,base,family,products⟩
      let J := AlgebraicBundleClasses.realizes C (GeometricProducts.sufficient.regular e)
      exact .scalar C e W (J.apply z) f ((agrees W z f C _ (J.evaluates z)).mp hb)
  intro h
  cases h with
  | @scalar S _ P D hD j W s f hb =>
    have h := GeometricProducts.sufficient.regular hD
    obtain ⟨⟨d,stratum,_⟩,base,family,products⟩ := hD
    let _ := family.affine
    let _ := family.smooth
    let _ := family.empty
    obtain ⟨z,hz⟩ := (smooth (P:=P) W f D h).mpr ⟨s,hb⟩
    exact .period stratum base family products W z f hz

end SharpPeriods.MixedLanguage
