module

public import PeriodRelativeBetti.Finite
public import PeriodRelativeBetti.Complex
public import PeriodAnalyticDR.Resolution

@[expose] public section

/-!
# Realizations of the comparison on actual relative Betti cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open AlgebraicGeometry CategoryTheory Set Filter Opposite TopologicalSpace
open scoped Schemes Topology AlgebraicGeometry

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ)
  {M : S.left.Modules} (D : AlgebraicBundle.Connection M)
  [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

abbrev sheaf : HodgeSheaf.Sheaves S := (family p f).cochainSheaves.homology k

variable (hb : (family p f).Trivializes)

def flatIso : sheaf p f k ≅ ((family p f).rule k).sheaf :=
  (family p f).cohomologySheaf k hb (contracts_scheme S)

variable {d : ℤ} (e : AnalyticDR.Realizes D (sheaf p f k) d)

/-- From the shifted derived comparison, identify the cohomology
of the actual fibers and their flat germs. -/
def fromDerived : HodgeComparison.Comparison ((family p f).rule k).atPoint D :=
  HodgeSheaf.compare D ((family p f).system k hb (contracts_scheme S).joins)
    ((flatIso p f k hb).symm ≪≫ AnalyticDR.sheafIso D e)


theorem local_image {U : Opens (Schemes.Point S)} (u : (sheaf p f k).presheaf.obj (op U))
    {x : Schemes.Point S} (hx : x ∈ U) :
    (fromDerived p f k D hb e).toDR x
      (((flatIso p f k hb).hom.hom.app (op U) u : ((family p f).rule k).sections U).val x) =
        ((AnalyticDR.sheafIso D e).hom.hom.app (op U) u : (HodgeSheaf.solutions D).sections U).val x := by
  let j := flatIso p f k hb
  let l := AnalyticDR.sheafIso D e
  have eq := HodgeSheaf.compare_image D ((family p f).system k hb (contracts_scheme S).joins)
    (j.symm ≪≫ l) (j.hom.hom.app (op U) u) hx
  have he : j.hom ≫ (j.symm ≪≫ l).hom = l.hom := j.hom_inv_id_assoc _
  have hv := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun t : sheaf p f k ⟶ (HodgeSheaf.solutions D).sheaf => t.hom) he) (op U)) u
  exact eq.trans (congrArg (fun s : (HodgeSheaf.solutions D).sections U => s.val x) hv)

include hb in
theorem realizable_iff (i : ℤ) :
    Nonempty (AnalyticDR.Realizes D (sheaf p f k) i) ↔
      Nonempty (HodgeComparison.Comparison ((family p f).rule k).atPoint D) := by
  refine ⟨fun ⟨h⟩ => ⟨fromDerived p f k D hb h⟩,fun ⟨C⟩ => ?_⟩
  exact ⟨AnalyticDR.realize D i (flatIso p f k hb ≪≫ HodgeSheaf.Rule.ofFiber C.toDR C.flat)⟩

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion f.left]

/-- All actual complex relative homology classes are allowed. -/
def dual (x : Schemes.Point S) : Schemes.betti p f x k ≃ₗ[ℂ] AlgebraicBundle.Dual M x :=
  comparison p f k (finite_fibers p f k) (fromDerived p f k D hb e) x

theorem eval_class {O : S.left.Opens} (a : Γ(M,O)) (x : Schemes.Point S) (z : Schemes.betti p f x k) :
    (dual p f k D hb e x z).eval a = (fromDerived p f k D hb e).sectionClass a x z :=
  eval p f k (finite_fibers p f k) _ a x z

theorem parallel_iff {x y : Schemes.Point S} (γ : Path x y) (w : ∀ i, Schemes.betti p f (γ i) k) :
    AlgebraicBundle.Along D γ (fun i => dual p f k D hb e (γ i) (w i)) ↔
      ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
        Variation.Paths.includeClass p f k γ j rfl (w j) :=
  along_iff p f k hb (finite_fibers p f k) γ w _

end SharpPeriods.RelativeBetti
