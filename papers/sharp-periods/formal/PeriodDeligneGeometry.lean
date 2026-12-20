module

public import PeriodDeligneGeometry.Model

@[expose] public section

/-! # The geometric mixed Hodge complex criterion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGeometry
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module CategoryTheory AlgebraicGeometry
open scoped Schemes

structure Claims : Prop where
  purity : ∀{V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (M : Mixed L) (n : ℤ),
    (M.induced n).Pure n
  joint : ∀{V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L : Set V} {K : Set U} {M : Mixed L} {N : Mixed K} {f : V →ₗ[ℂ] U}, M.Maps N f →
      ∀ n p, (M.F p ⊓ M.W n).map f = (N.F p ⊓ N.W n) ⊓ f.range
  independent : ∀{V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {k : ℕ} {A B : Model L k},
    A.Connected B → A.structure'=B.structure'
  geometric : ∀ {N : ℕ} {X Y U : Schemes.Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N}
    {p : X ⟶ U} {W : Type} {a : W → Schemes.Point U} {L : Diagram.Bundle (Hyperdescent.Pair.shape N) W}
    (F : Hyperdescent.Pair.Frame C p a L) (t : W) {k : ℕ}
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType U.hom] [CompactSpace U.left]
    [IsClosedImmersion (a t).left] (hk : k+2 ≤ N) (c : (L.fiber t).Cancel)
    (T : Resolution (L.fiber t) c (DeligneRational.shape N)),
      ∃ M : Mixed (RelativeBetti.lattice (Schemes.actual p i (a t)) k),∀n:ℤ,
        M.W n=(T.B.onWeight k (cut (k+T.b) T.l n)).map (DeligneRational.fiber F t hk c).toLinearMap ∧
        M.F n=(T.F.on k n).map ((T.total k).trans (DeligneRational.fiber F t hk c)).toLinearMap
  integration : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {G : Diagram.Shape}
    (S : Rings A G) (E : S.Presentation) [∀i,Algebra.Smooth ℂ (S.R i)]
    (q : DeligneRational.Defined G) (F : Forms S.abs.split) (t : DeligneColumns.Purity (DeligneColumns.actual S E q.real) F)
    (k : ℕ), ((ordinary S E q F t).total k).toLinearMap = S.graded E k

theorem verified : Claims where
  purity := Mixed.pure
  joint := Mixed.Maps.joint
  independent := Model.Connected.agree
  geometric := by
    intro _ _ _ _ _ _ _ _ _ _ F t _ _ _ _ _ _ _ hk c T
    exact ⟨(geometric F t hk c T).structure',fun n => ⟨weight F t hk c T n,hodge F t hk c T n⟩⟩
  integration := computes

end SharpPeriods.DeligneGeometry
