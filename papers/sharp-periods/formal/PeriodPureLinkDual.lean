module

public import PeriodPureLinkDual.Filtrations

@[expose] public section

/-! # Filtered cup duality on the actual Betti space of the algebraic open curve -/

noncomputable section
open CategoryTheory Set Function AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLinkDual
open PureLink PureMarks PureCup PureDisk
open PureRiemann (Oriented Z2)
open RelativeBetti (lattice)
open Cycles.Transport (pair)
open PureCharts (Algebraic SpaceOf)
open Schemes (Point)
open scoped Schemes
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
attribute [local instance] PureCompactPair.pure PureIndex.pathConnected
variable {X:Schemes.Space} [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
  {A:Atlas (SpaceOf X)}(a:Algebraic A){M:Finset (Point X)}(S:System A M)
  {z:Z2 (SpaceOf X)}(h:Oriented (periods A) z)


attribute [local instance] compactFinite openFinite
open PurePunctured (Compactification)
variable {U:Schemes.Space}(D:Compactification U)
local notation "L" => PureCup.V (SpaceOf U) 1
local notation "N" => (PurePunctured.Compactification.Z D:Set (SpaceOf (PurePunctured.Compactification.X D)))
local notation "K" => DeligneMarked.mixed (X:=PurePunctured.Compactification.X D) (M:=N) (Finset.finite_toSet (PurePunctured.Compactification.Z D)) 1
local notation "J" => PurePunctured.Compactification.degreeOne D (M:=∅) finite_empty
local notation "G" => PureRelative.base (PurePunctured.Compactification.open_curve D)

theorem bijective:Function.Bijective (D.q ∅):=by
  have q:Function.Bijective (DeligneRelativeCup.strip (X:=SpaceOf U) ∅ 1):=
    RelativeBetti.Local.bijective_pull _ _ (DeligneFiniteMarks.one (empty_subset _) Set.subsingleton_empty)
  exact (PureRelative.equiv (X:=SpaceOf D.X) (Y:=SpaceOf U) D.points).symm.bijective.comp q

def transport:L≃ₗ[ℂ]Open N:=LinearEquiv.ofBijective _ (bijective D)

theorem steps (p:ℤ):(J).F p=((G).F p).comap (transport D).toLinearMap ∧
    (J).W p=((G).W p).comap (transport D).toLinearMap:=by
  have:=D.discrete (M:=∅) finite_empty
  have v:(J).Maps (G) (transport D).toLinearMap:=(D.result finite_empty).projected
  obtain ⟨a,b⟩:=v.identifies (transport D).surjective p
  rw [←a,←b,Submodule.comap_map_eq_of_injective (transport D).injective, Submodule.comap_map_eq_of_injective (transport D).injective]
  exact ⟨rfl,rfl⟩

variable {s:Z2 (SpaceOf D.X)}(k:Oriented (periods D.atlas) s)
def actual:L≃ₗ[ℂ]Module.Dual ℂ (Rel N):=(transport D).trans (equivalence D.algebraic D.circles k)
theorem actual_step (p:ℤ):(J).F p=ann (actual D k) ((K).F (2-p))∧
    (J).W p=ann (actual D k) ((K).W (1-p)):=by
  have e:=steps D p
  have r:(G).F p=ann (equivalence D.algebraic D.circles k) ((K).F (2-p)):=hodge _ _ k p
  have w:(G).W p=ann (equivalence D.algebraic D.circles k) ((K).W (1-p)):=weights _ _ k p
  rw [r,w] at e
  exact e

theorem actual_integer (u:L)(v:Rel N)(m:u∈lattice (P (SpaceOf U)) 1)(n:v∈lattice (pair N) 1):
    actual D k u v∈RationalHodge.ZC:=by
  have q:transport D u∈lattice (P D.openSpace) 1:= (PurePairLattice.image D (M:=∅) finite_empty).le ⟨_,m,rfl⟩
  exact integer D.algebraic D.circles k _ v q n

end SharpPeriods.PureLinkDual
end

noncomputable section
open CategoryTheory Set Function AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLinkDual
open PureLink PureMarks PureCup PureDisk
open PureRiemann (Oriented Z2)
open RelativeBetti (lattice)
open Cycles.Transport (pair)
open PureCharts (Algebraic SpaceOf)
open Schemes (Point)
open scoped Schemes
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
attribute [local instance] PureCompactPair.pure PureIndex.pathConnected
variable {X:Schemes.Space} [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
  {A:Atlas (SpaceOf X)}(a:Algebraic A){M:Finset (Point X)}(S:System A M)
  {z:Z2 (SpaceOf X)}(h:Oriented (periods A) z)


attribute [local instance] compactFinite openFinite
open PurePunctured (Compactification)
variable {U:Schemes.Space}(D:Compactification U)
local notation "L" => PureCup.V (SpaceOf U) 1
local notation "N" => (PurePunctured.Compactification.Z D:Set (SpaceOf (PurePunctured.Compactification.X D)))
local notation "K" => DeligneMarked.mixed (X:=PurePunctured.Compactification.X D) (M:=N) (Finset.finite_toSet (PurePunctured.Compactification.Z D)) 1
local notation "J" => PurePunctured.Compactification.degreeOne D (M:=∅) finite_empty
local notation "G" => PureRelative.base (PurePunctured.Compactification.open_curve D)

def Result:= (∃s:Z2 (SpaceOf D.X),Oriented (periods D.atlas) s) ∧
    ∀(s:Z2 (SpaceOf D.X))(_k:Oriented (periods D.atlas) s),
    ∃e:L≃ₗ[ℂ]Module.Dual ℂ (Rel N),
      (∀v u,e v u=PureRiemann.eval s ((curve D.circles).cup u (D.q ∅ v))) ∧
      (∀v∈lattice (P (SpaceOf U)) 1,∀u∈lattice (pair N) 1,e v u∈RationalHodge.ZC) ∧
      (∀p:ℤ,(J).F p=ann e ((K).F (2-p)) ∧(J).W p=ann e ((K).W (1-p)))

theorem result:Result D:=by
  obtain ⟨s,r,_⟩:=D.open_curve.first
  exact ⟨⟨s,r⟩,fun _ k=>⟨actual D k,fun _ _=>rfl,fun v m u n=>actual_integer D k v u m n,actual_step D k⟩⟩

structure Claims :Prop where
  punctures:∀{U:Schemes.Space}(D:Compactification U),Result D

theorem verified :Claims := ⟨@result⟩

end SharpPeriods.PureLinkDual
