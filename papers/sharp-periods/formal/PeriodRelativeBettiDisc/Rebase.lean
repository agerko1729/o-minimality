module

public import PeriodRelativeBettiDisc.Change
public import PeriodSchemes.Identification

@[expose] public section

/-!
# The original relative loop diagram before and after base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Function CategoryTheory AlgebraicGeometry Monodromy Schemes
open scoped Schemes

variable {S X Y T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom]
  (p : X ⟶ S) (i : Y ⟶ X) (u : T ⟶ S) {x : Point T} (γ : Path x x)

theorem ends (j : unitInterval) (hj : γ j = x) :
    entry (family (pr₂ p u) (pullMap p u i)) γ j hj ≫ ((Schemes.geometric p i u).pathIso γ).hom =
      (Canonical.comparison p i u x).hom ≫ entry (family p i) (γ.map (continuous_along u)) j
        (congrArg (along u) hj) := by
  change ((pointIso _ _ _).hom ≫ (Schemes.points (pr₂ p u) (pullMap p u i)).includeAt γ j hj) ≫ _ =
    _ ≫ (pointIso p i _).hom ≫ _
  rw [Category.assoc,BaseChange.endpoint,← Category.assoc,← Canonical.comm,Category.assoc]
  rfl

def transport : (diagram (family (pr₂ p u) (pullMap p u i)) γ).Change
    (diagram (family p i) (γ.map (continuous_along u))) :=
  ⟨Canonical.comparison p i u x,(Schemes.geometric p i u).pathIso γ,ends p i u γ 0 γ.source,ends p i u γ 1 γ.target⟩

theorem rebase [LocallyOfFiniteType (Schemes.pull p u).hom] [CompactSpace (Schemes.pull p u).left]
    [IsClosedImmersion i.left] (k : ℕ) (h : (diagram (family (pr₂ p u) (pullMap p u i)) γ).Good k) :
    (diagram (family p i) (γ.map (continuous_along u))).Good k := by
  let _ : Module.Finite ℤ ((diagram (family (pr₂ p u) (pullMap p u i)) γ).Z k) :=
    finite_fibers (pr₂ p u) (pullMap p u i) k x
  exact (transport p i u γ).transfer k h

end SharpPeriods.RelativeBetti.DiscMonodromy
