module

public import PeriodGeometricProducts.Families

@[expose] public section

/-!
# Recovering the sphere periods from smooth locally trivial affine families alone
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open GeometricPeriods GeometricStrata RelativeBetti.Geometric
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open SharpLN.LN SharpLN.Filtration Converse AlgebraicBundle

variable {S : Schemes.Space} [Smooth S.hom] [CompactSpace S.left] {P : Pair S}
  (D : Image P) {k v : ℕ} {U : Locus.Domain S k} {a : Reading P k v} {g : RealSpace k → Hodge.Vec v}

theorem read (hp : Absolute P.p P.i) (hr : RegularSingular D.F)
    (ha : D.Algebraic U a) (hb : Branch P U a g) :
    Def periods (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ g)) := by
  let _ := hp.affine
  obtain ⟨Z,hZ⟩ := RelativeBetti.Perverse.partition ⊤
    ((RelativeBetti.Geometric.selectable P.p P.i).both (selectable P.p P.i))
  apply GeometricStrata.assemble U Z
  intro T hT
  obtain ⟨⟨d,hd⟩,h,hw⟩ := hZ T hT
  let E := PerversePeriods.canonical (family P.p P.i P.degree T h) d
  let C := compatible P T h
  let _ := noetherian T.space
  exact GeometricScalar.graph E.image (GeometricScalar.reads selection) (canonical P T h hp hw d hd)
    (PerversePeriods.algebraic C D E.image hr E.rational ha) (PerversePeriods.branch C hb)

theorem spheres : Sphere.Contains periods := by
  intro a n q P hn
  let Q := GeometricDirect.spheres GeometricDirect.gaussManin P hn
  obtain ⟨Z,hZ⟩ := Q.all (RelativeBetti.Geometric.selectable _ _)
  rw [← GeometricSphere.graph P]
  apply GeometricStrata.assemble (GeometricSphere.locus P) Z
  intro T hT
  obtain ⟨h,E,hE,hA⟩ := (hZ T hT).1
  exact read E ((sphere P).pull _ _ T.enter) ((GeometricComparison.verified.arithmetic E).mpr hE)
    hA ((GeometricSphere.continued P hn).branch T.enter h E)

end SharpPeriods.GeometricProducts
