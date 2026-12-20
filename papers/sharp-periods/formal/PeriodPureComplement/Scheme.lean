module

public import PeriodPureMarks
public import PeriodPureIntrinsic

@[expose] public section

/-! # Complex points of a finite complement -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureComplement
open PureCharts (SpaceOf)
open Schemes
open scoped Schemes
variable {X:Space} [LocallyOfFiniteType X.hom] (M:Finset (Point X))

def opens : X.left.Opens:=⟨(origin '' (M:Set (Point X)))ᶜ,by
  rw [image_eq_iUnion]
  exact (M.finite_toSet.isClosed_biUnion (fun x _=>origin_closed x)).isOpen_compl⟩

abbrev scheme:Space:=Over.mk ((opens M).ι ≫ X.hom)
def inclusion:scheme M ⟶ X:=Over.homMk (opens M).ι rfl
instance immersion:IsOpenImmersion (inclusion M).left:=inferInstanceAs (IsOpenImmersion (opens M).ι)
instance finite:LocallyOfFiniteType (scheme M).hom:=by rw [←(inclusion M).w];infer_instance
instance compact [QuasiCompact X.hom]:CompactSpace (scheme M).left:=by
  have:=Strata.noetherian X
  exact isCompact_univ_iff.mp ((opens M).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    (TopologicalSpace.NoetherianSpace.isCompact _))

theorem image :range (along (inclusion M)) =PureMarks.W (X:=SpaceOf X) M:=by
  ext x
  rw [origin_mem,show (inclusion M).left=(opens M).ι from rfl,Scheme.Opens.range_ι]
  exact not_congr (origin_injective.mem_set_image)

def points: Point (scheme M) ≃ₜ PureMarks.Space (X:=SpaceOf X) M:=
  (along_embedding (inclusion M)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (image M))

theorem appears (x:Point (scheme M)):(points M x).val=along (inclusion M) x:=rfl

end SharpPeriods.PureComplement
