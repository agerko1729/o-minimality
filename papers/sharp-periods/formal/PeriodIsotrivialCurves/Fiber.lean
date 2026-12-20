module

public import PeriodIsotrivialCurves.Variation

@[expose] public section

/-!
# Finiteness and local product structure imply integral projective fibers
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}


variable {p : L ⟶ S} [LocallyOfFiniteType S.hom]
theorem Local.fibers (w : Local p) (x : Point S) :
    PureIntrinsic.Projective (fiber p x) ∧ IsIntegral (fiber p x).left := by
  obtain ⟨T,f,_,_,⟨v,e⟩,X,a,_,_,⟨d⟩⟩ := w (origin x)
  have : LocallyOfFiniteType T.hom := by rw [←f.w];infer_instance
  obtain ⟨y,_,rfl⟩ := (OrderedMarks.image f x isClosed_univ).mp ⟨v,mem_univ _,e⟩
  let b := (Schemes.Canonical.iso p f y).symm.trans (d.fiberIso y)
  obtain ⟨j,u,_⟩ := a.presentation
  exact ⟨⟨j,b.hom ≫ u,inferInstanceAs (IsClosedImmersion (b.hom.left ≫ u.left))⟩,
    IsIntegral.of_isIso b.inv.left⟩

theorem Local.curves {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {q : L ⟶ Schemes.affine K} (w : Local q) : DeligneProjectiveCurves.Curves q := by
  have := Schemes.locallyFinite (𝟙 (Schemes.affine K))
  exact fun x => w.fibers (Schemes.specMap x)


end SharpPeriods.IsotrivialCurves
