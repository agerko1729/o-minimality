module

public import PeriodRelativeBettiRealization.Pull
public import PeriodGeometricScalar.Theorem

@[expose] public section

/-!
# It suffices to read scalar periods on pure-dimensional smooth affine strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard


open Set SharpLN.Filtration SharpLN.LN Converse GeometricStrata
open scoped Classical RelativeBetti.Geometric

/-- At least one regular comparison on every smooth affine stratum
of pure dimension is available. -/
def Available (R : Selection) : Prop :=
  ∀ {S : Schemes.Space} [Smooth S.hom] [IsAffine S.left] (d : ℕ), SmoothOfRelativeDimension d S.hom →
    ∀ P : Pair S, ∃ E : Realization P d, R E.image

variable {R : Selection} (h : Available R) {S : Schemes.Space} [Smooth S.hom]
  {P : Pair S} (D : Image P) (hD : RegularSingular D.F)
  {k v : ℕ} {U : Locus.Domain S k} {a : Reading P k v} {g : RealSpace k → Hodge.Vec v}

include h hD in
theorem overFinite {V : Schemes.Space} [LocallyOfFiniteType V.hom] [CompactSpace V.left] (u : V ⟶ S)
    (ha : D.Algebraic U a) (hb : Branch P U a g) :
    Def (GeometricScalar.language R) (Cycles.mapGraph (Locus.domain (restrict U u)) (Grid.split ∘ g)) := by
  let p := Schemes.pr₂ P.p u
  let i := Schemes.pullMap P.p u P.i
  obtain ⟨T,hT⟩ := RelativeBetti.Perverse.partition ⊤ (RelativeBetti.Geometric.selectable p i)
  apply assemble (restrict U u) T
  intro L hL
  obtain ⟨⟨d,hd⟩,hs⟩ := hT L hL
  let Q := family p i P.degree L hs
  obtain ⟨E,hE⟩ := h d hd Q
  let C := composite u L hs
  have e : restrict (restrict U u) L.enter = restrict U (L.enter ≫ u) := by
    unfold GeometricStrata.restrict
    rw [Schemes.along_comp]
    rfl
  rw [e]
  let _ := RelativeBetti.Geometric.noetherian L.space
  exact GeometricScalar.graph E.image (GeometricScalar.reads R) hE (algebraic C D E.image hD E.rational ha)
    (branch C hb)

include h hD in
theorem window {j : ℕ} (W : GeometricScalar.Window S j) (s : Op.sections W.U D.M)
    (g : RealSpace (j+j) → ℂ) (hb : GeometricScalar.Single D W s g) :
    Def (GeometricScalar.language R) (Cycles.mapGraph W.Y (GeometricScalar.scalar ∘ g)) := by
  let A := Op.chart W.U
  let _ : LocallyOfFiniteType (Schemes.affine A.ring).hom :=
    A.enter.w ▸ inferInstanceAs (LocallyOfFiniteType (A.enter.left ≫ S.hom))
  have hw : W.Y = Locus.domain (restrict W.locus A.enter) := by
    ext z
    constructor
    · intro hz
      let x := W.inc ⟨z,hz⟩
      have hp : Schemes.origin x.val.2 ∈ A.support := by
        rw [show A.support = W.U.val from Schemes.Chart.support_open_eq _ _]
        exact x.property.1
      obtain ⟨t,ht⟩ := A.image.superset hp
      refine ⟨(z,Schemes.specMap t),?_,rfl⟩
      change Schemes.along A.enter (Schemes.specMap t) = x.val.2 at ht
      change (z,Schemes.along A.enter (Schemes.specMap t)) ∈ W.locus
      rw [ht]
      exact x.prop
    rintro ⟨⟨a,x⟩,hp,rfl⟩
    exact (W.fst ⟨(a,Schemes.along A.enter x),hp⟩).prop
  rw [hw]
  exact overFinite h D hD A.enter (GeometricScalar.section_charted D W s) hb

include h in
theorem Available.contains : Included GeometricScalar.periods (GeometricScalar.language R) := by
  refine of_atoms fun _ _ _ _ t => ?_
  cases t.2.2 with
  | scalar D hD W a g hg => exact window h D hD W a g hg

end SharpPeriods.PerversePeriods
