module

public import PeriodPureActions.Functorial
public import PeriodPureActions.Charts

@[expose] public section

/-! # Integral filtered pullback for regular maps of smooth pairs -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


open RationalHodge PureDegeneration
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {L : Set V} {M : Set W} {h : Hodge.Full L} {g : Hodge.Full M}
    {U : ℤ → Submodule ℂ V} {Z : ℤ → Submodule ℂ W} {k : ℕ}

theorem pure_strict (a : Opposed h k U) (b : Opposed g k Z) (f : V →ₗ[ℂ] W)
    (t : MapsTo f L (fractions M)) (d : ∀j,U j ≤ (Z j).comap f) (j : ℤ) :
    (U j).map f = Z j ⊓ f.range := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨d j hx,x,rfl⟩
  rintro _ ⟨e,x,rfl⟩
  let l := (k:ℤ)+1-j
  have p : x ∈ U j ⊔ (U l).comap (conjugate h) := by rw [(a j).sup_eq_top];trivial
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp p
  rw [map_add] at e ⊢
  have r : f v ∈ (Z l).comap (conjugate g) := by
    change conjugate g (f v)∈Z l
    rw [RationalHodge.natural h g f t]
    exact d l hv
  have q : f v ∈ Z j := by
    simpa only [add_sub_cancel_left] using (Z j).sub_mem e (d j hu)
  rw [Submodule.disjoint_def.mp (b j).disjoint _ q r,add_zero]
  exact ⟨u,hu,rfl⟩

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes
variable {X Y Z W : Space}
    {p : X ⟶ affine ℂ} {b : Y ⟶ X}
    {q : Z ⟶ affine ℂ} {f : W ⟶ Z}

namespace Regular
variable (a : Regular p b q f)
  [CompactSpace X.left] [CompactSpace Z.left]
  [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
  [IsClosedImmersion f.left] [Smooth q.left] [Smooth (f ≫ q).left] [IsSeparated q.left]
    (k : ℕ)

open PureDegeneration PureFibers
theorem strict (h : Opposed (PureAtlas.full p b k) k (canonical p b k))
    (g : Opposed (PureAtlas.full q f k) k (canonical q f k)) (j : ℤ) :
    (canonical p b k j).map (a.pull k) = canonical q f k j ⊓ (a.pull k).range :=
  pure_strict h g (a.pull k) (fun _ e => ⟨1,by omega,by rw [one_smul];exact a.integral k e⟩) (a.filtered k) j

end Regular
end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes
variable {X Y Z W : Space}
    {p : X ⟶ affine ℂ} {b : Y ⟶ X}
    {q : Z ⟶ affine ℂ} {f : W ⟶ Z}

open PureFibers PureDegeneration
structure Naturality (a : Regular p b q f) [CompactSpace X.left] [CompactSpace Z.left]
  [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
  [IsClosedImmersion f.left] [Smooth q.left] [Smooth (f ≫ q).left] [IsSeparated q.left]
  (k : ℕ) : Prop where
  geometric : Acts a.pairMap a.main
  lattice : MapsTo (a.pull k) (PureAtlas.integral p b k) (PureAtlas.integral q f k)
  filters : ∀j,canonical p b k j ≤ (canonical q f k j).comap (a.pull k)
  strict : Opposed (PureAtlas.full p b k) k (canonical p b k) →
    Opposed (PureAtlas.full q f k) k (canonical q f k) →
    ∀j,(canonical p b k j).map (a.pull k) = canonical q f k j ⊓ (a.pull k).range
  intrinsic : ∀{m} {C : Cover X m} {D : Cover Z m} (g : CoverMap p b C q f D (AlgHom.id ℂ ℂ)),
    g.proj=a.main → a.pairMap = mapPair g origin origin target

structure Claims : Prop where
  regular : ∀{X Y Z W : Space} {p : X ⟶ affine ℂ} {b : Y ⟶ X} {q : Z ⟶ affine ℂ} {f : W ⟶ Z}
    (a : Regular p b q f) [CompactSpace X.left] [CompactSpace Z.left]
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [IsClosedImmersion f.left] [Smooth q.left] [Smooth (f ≫ q).left] [IsSeparated q.left] (k : ℕ),
      Naturality a k
  id : ∀ {X Y : Space} [CompactSpace X.left] (p : X ⟶ affine ℂ) (b : Y ⟶ X) (k : ℕ),
    (Regular.identity p b).pull k = LinearMap.id
  comp : ∀ {X Y Z W P Q : Space} [CompactSpace X.left] [CompactSpace Z.left] [CompactSpace P.left]
    {p : X ⟶ affine ℂ} {b : Y ⟶ X} {q : Z ⟶ affine ℂ} {f : W ⟶ Z}
    {t : P ⟶ affine ℂ} {e : Q ⟶ P} (a : Regular p b q f) (c : Regular q f t e) (k : ℕ),
    (a.comp c).pull k = (c.pull k).comp (a.pull k)
  charts : ∀ {X Y : Space} {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    {u v : R →ₐ[ℂ] A} (F : PureAtlas.Two X u v) (a b : affine R ⟶ Y),
      specMap u ≫ a = specMap v ≫ b → ∃! t : X ⟶ Y,F.l ≫ t = a ∧ F.r ≫ t = b

theorem verified : Claims where
  regular a _ _ _ _ _ _ _ _ _ _ k := ⟨a.acts,a.integral k,a.filtered k,a.strict k,fun g t => a.computes g t⟩
  id _ _ k := Regular.pull_id k
  comp a c k := Regular.pull_comp k a c
  charts := glue

end SharpPeriods.PureActions
