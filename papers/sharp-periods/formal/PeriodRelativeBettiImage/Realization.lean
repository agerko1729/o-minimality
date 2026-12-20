module

public import PeriodRelativeBettiImage.Scheme

@[expose] public section

/-!
# Evaluation and flat transport from an isomorphism realizing the relative derived image
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped Schemes AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {S X Y : Schemes.Space} [Smooth S.hom] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left] (k : ℕ) (hb : (family p f).Trivializes)
  {M : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (D : AlgebraicBundle.Connection M) {d : ℤ} (e : AnalyticDR.Realizes D (cohomology p f k) d)

theorem agrees_on_sections {U : Opens (Schemes.Point S)} (u : (cohomology p f k).presheaf.obj (op U))
    {x : Schemes.Point S} (hx : x ∈ U) :
    (fromImage p f k hb D e).toDR x
      (((localSystem p f k hb).hom.hom.app (op U) u : ((family p f).rule k).sections U).val x) =
        ((AnalyticDR.sheafIso D e).hom.hom.app (op U) u : (HodgeSheaf.solutions D).sections U).val x := by
  let j := localSystem p f k hb
  let l := AnalyticDR.sheafIso D e
  have eq := HodgeSheaf.compare_image D ((family p f).system k hb (contracts_scheme S).joins)
    (j.symm ≪≫ l) (j.hom.hom.app (op U) u) hx
  have he : j.hom ≫ (j.symm ≪≫ l).hom = l.hom := j.hom_inv_id_assoc _
  have hv := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun t : cohomology p f k ⟶ (HodgeSheaf.solutions D).sheaf => t.hom) he) (op U)) u
  exact eq.trans (congrArg (fun s : (HodgeSheaf.solutions D).sections U => s.val x) hv)

/-- The dual of the given comparison is defined on all complex
relative Betti cycles modulo boundaries. -/
def dual (x : Schemes.Point S) : Schemes.betti p f x k ≃ₗ[ℂ] AlgebraicBundle.Dual M x :=
  comparison p f k (finite_fibers p f k) (fromImage p f k hb D e) x

theorem evaluation {O : S.left.Opens} (a : Γ(M,O)) (x : Schemes.Point S) (z : Schemes.betti p f x k) :
    (dual p f k hb D e x z).eval a = (fromImage p f k hb D e).sectionClass a x z :=
  eval p f k (finite_fibers p f k) _ a x z

theorem transport {x y : Schemes.Point S} (γ : Path x y) (w : ∀ i, Schemes.betti p f (γ i) k) :
    AlgebraicBundle.Along D γ (fun i => dual p f k hb D e (γ i) (w i)) ↔
      ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
        Variation.Paths.includeClass p f k γ j rfl (w j) :=
  along_iff p f k hb (finite_fibers p f k) γ w _

end SharpPeriods.RelativeBetti.Image
