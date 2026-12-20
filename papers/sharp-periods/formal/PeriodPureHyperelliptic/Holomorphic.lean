module

public import PeriodPureHyperelliptic.Strict
public import PeriodPureHyperelliptic.Highest

@[expose] public section

/-! # Global one-form coordinates in de Rham cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open PureCurve
open PureDouble LaurentPolynomial
open PureTwoRows
open PureForms
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule
namespace Data
variable {g : ℕ} (H : Data g)


def toSections (s : ℤ) : (deltas s (-2)).ker ≃ₗ[ℂ] Sections s := by
  have : Unique (Sections (-2)) := inferInstanceAs (Unique (Fin 0 → ℂ))
  exact ((kernels s _).trans ((kernel s).symm.prodCongr (kernel (-2)).symm)).trans LinearEquiv.prodUnique

theorem toSections_eq (s : ℤ) (z : (deltas s (-2)).ker) :
    toSections s z = readLow s z.val.1.1 := by
  let x := (kernels s (-2) z).1
  change (kernel s).symm x = readLow s x.val.1
  have e := congrArg (fun w : (delta s).ker => w.val.1) ((kernel s).apply_symm_apply x)
  change low s ((kernel s).symm x) = x.val.1 at e
  rw [←e,read_low]

variable {A : AlgebraicPairs.Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)] [PureSpan.Compatible A]
  (W : PureSpan.Charts A H.u H.v)

/-- Coordinates in the basis x^j dx/y of holomorphic classes. -/
def holomorphic : F (PureSpan.S A) 1 1 ≃ₗ[ℂ] Sections (canonical g) :=
  (Pure.top (H.forms.model W) (H.strict W)).trans (toSections _)

abbrev westForm (n : ℕ) := @PureSpan.pullIso ℂ _ _ _ _ _ (A.alg PureSpan.west) _ W.w n

theorem holomorphic_eq (z : PureGraded.cycles (filtration (PureSpan.S A)) 1 1) :
    H.holomorphic W (PureGraded.cls _ 1 1 z) =
      readLow (canonical g) (H.B.coeff (H.westForm W 1 (z.val.val PureSpan.west 1))).re := by
  rw [holomorphic,LinearEquiv.trans_apply,toSections_eq]
  exact congrArg (fun p : (P×P)×(P×P) => readLow _ p.1.1)
    (Pure.top_eq (H.forms.model W) (H.strict W) z)

end Data
end SharpPeriods.PureHyperelliptic
