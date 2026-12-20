module

public import PeriodLogarithmicLimit.Filtrations

@[expose] public section

/-!
# Both Deligne specializations compute the Betti limit on every cover
-/

noncomputable section

namespace SharpPeriods.LogarithmicLimit

namespace Marked
open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)
open MarkedAdmissibility (basis)


open BoundaryTransport (Tube)
open AlgebraicBundle (Chart)
variable {d : ℤ} (D : PerversePeriods.Realization (pair M) d) (C : Chart D.image.M)
  {c : ℝ} (T : Tube C.ring c) (Y : BoundaryMixed.Solution D C T.toGerm c)
  (p : MarkedDisc.Parts ((basis M).values D.image C T.toGerm)) (hp : p.Valid c)
  {b : ℕ} {hb : 0<b} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y hb) {0}) {z : ℂ} (hz : 0<z.im)

open Filter
open RelativeBetti.DiscMonodromy (Germ)

structure Result : Prop where
  betti : MarkedLimit.Result M (path D C T) p
  covers : ∀ (e : ℕ) (he : 0<e),Nonempty (BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  specializes : ∀ (e : ℕ) (he : 0<e) (J : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    (s : ℂ) (hs : 0<s.im),
    (∀ k,specializeFlag M D C T Y J s ((system M).G k)=(mixed M D C T p hs).F k) ∧
    (∀ i,specializeFlag M D C T Y J s ((system M).W i)=W M (point D C T s) i) ∧
    (∀ k,(mixed M D C T p hs).W k=
      AdmissibleGraded.level (fun i => specializeFlag M D C T Y J s ((system M).W i)) MarkedWeights.centers k)

theorem result (hp : p.Valid c) : Result M D C T Y p := by
  refine ⟨MarkedLimit.result _ _ _ hp (reads M D C T),?_,?_⟩
  · intro e he
    let a := (basis M).slots D.image C (T.point 0)
    obtain ⟨U,hU,h⟩ := (basis M).observed_eq _ _ T Y a p hp
    have t := (basis M).square _ _ T Y a p h hU
    exact BoundaryLattice.zero_chart ((BoundaryRegular.logarithmic T.toGerm (BoundaryMixed.rational D C) Y).1.ramify he)
      ⟨2,AdmissibleLog.power_nil t e⟩
  intro e he J s hs
  have k := weight M D C T Y p hp J hs
  refine ⟨hodge M D C T Y p hp J hs,k,fun i => ?_⟩
  rw [funext k]
  exact MarkedVariation.weights M _ _ i

def All (G : Germ C.ring) : Prop :=
  ∃ f : MarkedDisc.Parts ((basis M).values D.image C G),∀ᶠ s in atBot,
    ∃ a : BoundaryTransport.Wide G s,f.Valid s ∧ Nonempty (BoundaryMixed.Solution D C G s) ∧
      ∀ L : BoundaryMixed.Solution D C G s,Result M D C ⟨G,a⟩ L f

theorem all (G : Germ C.ring) : All M D C G := by
  let f := (basis M).parts D.image C G
  refine ⟨f,?_⟩
  filter_upwards [MarkedDisc.small G.analytic,f.valid,BoundaryRegular.solutions G C.t (C.matrix D.image.F)] with s ha hf hl
  exact ⟨fun z h₁ h₂ => ha ⟨z,h₁,h₂⟩,hf,hl,fun _ => result _ _ _ _ _ _ hf⟩

end Marked

open AlgebraicGeometry DeligneKummer
open Schemes (affine)
open scoped Schemes

def Claims : Prop := ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Smooth (affine B).hom]
  {n m : ℕ} {P : Poles B n} (M : Marks P m) {d : ℤ} (D : PerversePeriods.Realization (MarkedScheme.pair M) d)
  (C : AlgebraicBundle.Chart D.image.M) (G : RelativeBetti.DiscMonodromy.Germ C.ring),Marked.All M D C G

theorem verified : Claims := fun M _ D C G => Marked.all M D C G

end SharpPeriods.LogarithmicLimit
