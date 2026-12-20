module

public import PeriodGeometricComparison.Unique
public import PeriodAlgebraicBundleAction
public import PeriodArithmeticPullback

@[expose] public section

/-! # Comparison through the full algebraic differential action -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry AlgebraicBundleAction
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {M N : X.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

theorem comparison (b : RationalTransport.Iso F G) (hF : Rational F) (hG : RegularSingular G) :
    ∃! e : N ≅ M,RationalMorphism.Identifies b e ∧ Isomorphism (lift F) (lift G) e :=
  (uniquely F G _).mpr (RationalMorphism.regular_iso b hF hG)

open GeometricPeriods
def Matches {P : Pair X} (D E : Image P) (e : E.M ≅ D.M) :=
  (GeometricComparison.Matches D E e.hom ∧ GeometricComparison.Matches E D e.inv) ∧
  Isomorphism (lift D.F) (lift E.F) e
theorem matches_iff {P : Pair X} (D E : Image P) (e : E.M ≅ D.M) :
    Matches D E e ↔ GeometricComparison.IsComparison D E e :=
  and_congr Iff.rfl (iso D.F E.F e)
theorem geometric {P : Pair X} (D E : Image P) (hD : Rational D.F) (hE : RegularSingular E.F) :
    ∃! e : E.M ≅ D.M, Matches D E e := by
  simp only [matches_iff]
  exact GeometricComparison.unique D E hD hE

end SharpPeriods.AlgebraicBundleRestriction


end

/-! ## Transposing a comparison of free connections on an affine base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open FreeConnection
theorem sections (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) :
    Surjective (section_ (A := A) (r := r)) := by
  intro x
  let _ : Algebra ℂ (Op.ring (full A)) := (Op.chart (full A)).algebra
  let e := localFrame (full A) r
  choose w hw using fun i => (fromRing_bijective (A := A)).2 (e.repr x i)
  refine ⟨w,e.repr.injective ?_⟩
  ext i
  exact (copy_repr (fromRing (full A)) e w i).trans (hw i)
variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] {n r : ℕ}
    {D : Connection (sheaf A n)} {E : Connection (sheaf A r)} (e : RationalTransport.Iso D E)
    (hD : Rational D) (hE : RegularSingular E)
include hD hE in
theorem transposed (v : Fin r → A) :
    ∃ w : Fin n → A, ∀ x : Schemes.Point (space A),∀ b : Dual (sheaf A n) x,
      value x (row x n b) w = value x (row x r (e.equiv x b)) v := by
  obtain ⟨k,hk,_⟩ := comparison e hD hE
  obtain ⟨w,hw⟩ := sections A n (k.hom.app ⊤ (section_ v))
  refine ⟨w,fun x b => ?_⟩
  have t := hk.1.1 ⊤ (section_ v) x (by trivial) b
  rw [← hw] at t
  exact (lift_eval b _ (at_full x) w).symm.trans (t.trans (lift_eval _ _ (at_full x) v))

end SharpPeriods.AlgebraicBundleRestriction


end

/-! ## Matching arbitrary sections in two charts over a ring homomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open AffineArithmetic ArithmeticPullback
variable (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring)
    (e : Identifies F G (inclusion D) (base C q))

namespace Local
abbrev V := restriction D F
abbrev W := FreeConnection.model (coframe D.coordinates) (connection C q G)
abbrev U := restricted D F
abbrev B := affine C q (coframe D.coordinates) G
def iso := compare (restricted D F) (B (G := G) D C q) e
theorem left (hF : Rational F) : Rational (V (F := F) D) :=
  (chart_rational D F).mpr ((AlgebraicBundle.rational_iff F).mp hF D)
omit [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem right (hG : RegularSingular G) : RegularSingular (W (G := G) D C q) :=
  singular _ _ _ _ ((chart_regular C G).mpr ((AlgebraicBundle.singular_iff G).mp hG C))
omit [Smooth Y.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem convert (x : Schemes.Point (FreeConnection.space D.ring)) (b : Dual M (inclusion D x)) :
    (iso D C q e).equiv x ((restricted D F).equiv x b) =
    (B (G := G) D C q).equiv x (e.equiv x b) := by
  change (B (G := G) D C q).equiv x (e.equiv x (((restricted D F).equiv x).symm ((restricted D F).equiv x b))) = _
  rw [LinearEquiv.symm_apply_apply]
end Local

end SharpPeriods.AlgebraicBundleRestriction


end

/-! ## Evaluating the transpose on ordinary sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped Topology AlgebraicGeometry Schemes AffineArithmetic
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {M : X.left.Modules} {N : Y.left.Modules}
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {F : Connection M} {G : Connection N}

open AffineArithmetic ArithmeticPullback
variable (D : Chart M) (C : Chart N) (q : C.ring →ₐ[ℂ] D.ring)
    (e : Identifies F G (inclusion D) (base C q))

namespace Local
variable {A : Type} [CommRing A] [Algebra ℂ A] (f : C.ring →ₐ[ℂ] A)
    (x : Schemes.Point (FreeConnection.space A)) (b : Dual N (base C f x))
omit [Smooth Y.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem supplied (t : Fin C.r → C.ring) :
    b.eval (∑i,t i • C.frame i) = FreeConnection.value x (C.linear _ (mem C f x) b) (f ∘ t) := by
  rw [b.linear C.U (mem C f x)]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· * b.eval (C.frame i)) (ArithmeticPullback.value C f x (t i))

omit [Smooth Y.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem represented (v : C.sections) :
    b.eval v = FreeConnection.value x (C.linear _ (mem C f x) b) (f ∘ C.frame.repr v) :=
  (congrArg b.eval (C.frame.sum_repr v).symm).trans (supplied C f x b _)

theorem realizes (hF : Rational F) (hG : RegularSingular G) (v : C.sections) :
    ∃ t : D.sections,∀ x,∀ b : Dual M (inclusion D x),b.eval t = (e.equiv x b).eval v := by
  obtain ⟨w,hw⟩ := transposed (iso D C q e) (left D hF) (right D C q hG) (q ∘ C.frame.repr v)
  refine ⟨∑i,w i • D.frame i,fun x b => ?_⟩
  have h := hw x ((restricted D F).equiv x b)
  rw [convert] at h
  change FreeConnection.value x (FreeConnection.row x _ ((FreeConnection.row x _).symm _)) w =
    FreeConnection.value x (FreeConnection.row x _ ((FreeConnection.row x _).symm _)) _ at h
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact (supplied D (AlgHom.id ℂ _) x b w).trans (h.trans (represented C q x (e.equiv x b) v).symm)
end Local

end SharpPeriods.AlgebraicBundleRestriction
