module

public import PeriodApparentArcs.Theorem
public import PeriodFreeConnection.Horizontal

@[expose] public section

/-!
# Horizontal pairings along one-dimensional probes
-/

namespace SharpPeriods.ApparentFrames

open Set Function Filter ApparentMeromorphic AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Analytic one-dimensional probes on an affine scheme
-/

section iProbe

open scoped Classical Topology AlgebraicGeometry Schemes Matrix AffineRings
open SharpLN.LN FreeConnection RationalEtale
variable {B : Type} [CommRing B] [Algebra ℂ B]

def axis : Space 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
def diagonal : ℂ →L[ℂ] Space 1 := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)

theorem derivative {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ (f ∘ axis) (diagonal z)) :
    AnalyticAt ℂ f z ∧ HasDerivAt f (fderiv ℂ (f ∘ axis) (diagonal z) (diagonal 1)) z :=
  ⟨h.comp (diagonal.analyticAt z),h.differentiableAt.hasFDerivAt.comp_hasDerivAt z diagonal.hasFDerivAt.hasDerivAt⟩

variable (y : ℂ → Pt B) (z : ℂ)
def place := Schemes.specMap ∘ y
def path := place y ∘ axis

theorem read (b : B) : Op.value (full B) (fromRing (full B) b) ∘ path y = (fun z => y z b) ∘ axis := by
  funext t
  rw [comp_apply,evaluate _ (at_full _),path,place,comp_apply,comp_apply,FreeConnection.read,AffineArithmetic.map_spec]
  rfl

theorem continuous (hy : ApparentArcs.Analytic y z) : ContinuousAt (place y) z := by
  apply Schemes.continuous_spec.continuousAt.comp
  rw [ContinuousAt,AffineRings.character_embedding.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.mpr fun a => (hy a).continuousAt

theorem probe (hy : ApparentArcs.Analytic y z) : Probe (path y) (diagonal z) := by
  refine check_probe (full B) _ _ (at_full _) ((continuous y z hy).comp axis.continuous.continuousAt) ?_
  intro a
  obtain ⟨b,rfl⟩ := fromRing_bijective.2 a
  rw [read]
  exact (hy b).comp (axis.analyticAt (diagonal z))

local instance : Algebra ℂ (Op.ring (full B)) := (Op.chart (full B)).algebra

theorem tangent (hy : ApparentArcs.Analytic y z) (D : Derivation ℂ B B) (hd : ApparentArcs.Moves y z D) :
    ∃ δ, FormalConnection.Related (fromRing (full B)) D δ ∧ Tangent (full B) (path y) (diagonal z) (diagonal 1) δ := by
  let L := Op.ring (full B)
  let f := fromRing (full B)
  let _ : Algebra B L := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ B L := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.Etale B L := RingHom.etale_algebraMap.mp (ApparentArcs.etale (full B))
  let δ := ApparentLattice.prolong B L D
  have he : FormalConnection.Related f D δ := ApparentLattice.prolong_eq B L D
  refine ⟨δ,he,fun a => ?_⟩
  obtain ⟨b,rfl⟩ := fromRing_bijective.2 a
  rw [read,he,evaluate _ (at_full _)]
  change fderiv ℂ _ _ _ = FreeConnection.read (Schemes.specMap (y z)) _
  rw [FreeConnection.read,AffineArithmetic.map_spec]
  exact (derivative ((hy b).comp (axis.analyticAt (diagonal z)))).2.unique (hd b)

end iProbe

/-!
## Horizontal pairings along one-dimensional probes
-/

section iRead

open scoped Classical Topology AlgebraicGeometry Schemes Matrix AffineRings
open SharpLN.LN FreeConnection RationalEtale
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable {r n : ℕ} (E : Coframe.Coordinates ℂ B (Fin n)) (F : FormalConnection.Flat B (Fin r → B))
  (D : Derivation ℂ B B)

theorem lifts (U : Op (space B)) (δ : Derivation ℂ (Op.ring U) (Op.ring U))
    (he : FormalConnection.Related (fromRing U) D δ) (w : Fin r → B) :
    ((model E F).affine U).apply δ (FreeConnection.lift U w) = FreeConnection.lift U (F.apply D w) := by
  rw [formula,Fields.expand (AffineArithmetic.coordinates E) D,map_sum,AddMonoidHom.finsetSum_apply]
  simp only [FreeConnection.lift,map_sum,map_smul,AddMonoidHom.smul_apply,copy_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [he]

variable (y : ℂ → Pt B) {O : Set (Schemes.Point (space B))}
  (u : DualSection (sheaf B r)) (w : Fin r → B)

def scalar (z : ℂ) := (u (place y z)).eval (section_ w)

theorem equation (hu : Horizontal (model E F) O u) {z : ℂ} (hz : place y z ∈ O)
    (hy : ApparentArcs.Analytic y z) (hd : ApparentArcs.Moves y z D) :
    AnalyticAt ℂ (scalar y u w) z ∧ HasDerivAt (scalar y u w) (scalar y u (F.apply D w) z) z := by
  have hp := probe y z hy
  obtain ⟨δ,he,ht⟩ := tangent y z hy D hd
  have ha : AnalyticAt ℂ (scalar y u w ∘ axis) (diagonal z) :=
    hu.analytic _ _ hp hz (full B) (at_full _) _
  have hr := hu.rule _ _ hp hz (full B) (at_full _) _ δ ht (FreeConnection.lift (full B) w)
  rw [lifts E F D _ _ he] at hr
  exact ⟨(derivative ha).1,(derivative ha).2.congr_deriv hr⟩

theorem scalar_eq (z : ℂ) :
    scalar y u w z = ∑ j, y z (w j) * row (place y z) r (u (place y z)) j := by
  rw [scalar,section_eval,FreeConnection.value,show FreeConnection.read (place y z) = y z from AffineArithmetic.map_spec _]

theorem standard_eq (i : Fin r) (z : ℂ) :
    scalar y u (standard B r i) z = row (place y z) r (u (place y z)) i := by
  let _ : Algebra ℂ (Op.ring (full B)) := (Op.chart (full B)).algebra
  rw [scalar,section_,FreeConnection.lift,copy_standard,gen_eval _ _ (at_full _)]

end iRead

end
end SharpPeriods.ApparentFrames
