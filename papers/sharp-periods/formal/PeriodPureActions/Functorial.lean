module

public import PeriodPureActions.Regular

@[expose] public section

/-! # Functoriality of the intrinsic action on singular cohomology -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes
variable {X Y Z W : Space}
    {p : X ⟶ affine ℂ} {b : Y ⟶ X}
    {q : Z ⟶ affine ℂ} {f : W ⟶ Z}

variable {P Q : Space} {t : P ⟶ affine ℂ} {e : Q ⟶ P}
    {s : Point (affine ℂ)} (v : Schemes.actual q f s ⟶ Schemes.actual p b s)

def Acts (g : Z ⟶ X) : Prop := ∀x : Point (fiber q s),
  along (inclusion p s) (v.hom.right x) = along g (along (inclusion q s) x)

variable {v} {g : Z ⟶ X} (a : Acts v g)

include a in
theorem Acts.unique {u : Schemes.actual q f s ⟶ Schemes.actual p b s} (c : Acts u g) : v = u := by
  apply Cycles.Transport.pair_ext
  ext x
  exact fiber_ext p s ((a x).trans (c x).symm)

theorem Acts.identity : Acts (𝟙 (Schemes.actual p b s)) (𝟙 X) := fun _ => (Category.comp_id _).symm

include a in
theorem Acts.comp {w : Schemes.actual t e s ⟶ Schemes.actual q f s} {l : P ⟶ Z} (c : Acts w l) :
    Acts (w ≫ v) (l ≫ g) := by
  intro x
  exact (a (w.hom.right x)).trans ((congrArg (along g) (c x)).trans (Category.assoc _ _ _))

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


open Schemes
variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space} {p : X ⟶ affine K} {b : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {f : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (a : CoverMap p b C q f D u) (T : Regions C b) (U : Regions D f)
  {k : ℕ} {j : ℤ}


theorem map_at (s : Point (affine L)) (t : Point (affine K)) (e : CoverMap.target (u:=u) s = t)
    (x : Point (fiber q s)) :
    along (inclusion p t) ((mapPair a s t e).hom.right x) = along a.proj (along (inclusion q s) x) := by
  subst t
  exact a.applies s x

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

variable {P Q : Space} {t : P ⟶ affine ℂ} {e : Q ⟶ P}

def identity (p : X ⟶ affine ℂ) (b : Y ⟶ X) : Regular p b p b := ⟨𝟙 _,𝟙 _,by simp⟩
def comp (a : Regular p b q f) (c : Regular q f t e) : Regular p b t e :=
  ⟨c.main ≫ a.main,c.marked ≫ a.marked,by rw [←Category.assoc,c.pair,Category.assoc,a.pair,Category.assoc]⟩



theorem actsNamed {m} {A : Cover X m} {D : Cover Z m} (a : CoverMap p b A q f D (AlgHom.id ℂ ℂ))
    (s : Point (affine ℂ)) (h : CoverMap.target (u:=AlgHom.id ℂ ℂ) s = s) :
    Acts (mapPair a s s h) a.proj := map_at a s s h

variable [CompactSpace X.left] [CompactSpace Z.left] [CompactSpace P.left]

theorem acts (a : Regular p b q f) : Acts a.pairMap a.main :=
  a.names.some.agrees ▸ actsNamed a.names.some.map origin target

theorem one : (identity p b).pairMap = 𝟙 _ :=
  (acts (identity p b)).unique Acts.identity

theorem compose (a : Regular p b q f) (c : Regular q f t e) :
    (a.comp c).pairMap = c.pairMap ≫ a.pairMap :=
  (acts (a.comp c)).unique (a.acts.comp c.acts)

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

namespace Regular
open Cycles.Transport
variable {U V T : TopPair.{0}} (k : ℕ)

theorem dual_id : RelativeBetti.pull k (𝟙 U) = LinearMap.id := by
  unfold RelativeBetti.pull;rw [CategoryTheory.Functor.map_id];rfl

theorem dual_comp (a : U ⟶ V) (b : V ⟶ T) :
    RelativeBetti.pull k (a ≫ b) = (RelativeBetti.pull k a).comp (RelativeBetti.pull k b) := by
  unfold RelativeBetti.pull;rw [CategoryTheory.Functor.map_comp];rfl

variable {P Q : Space} {t : P ⟶ affine ℂ} {e : Q ⟶ P}
    [CompactSpace X.left] [CompactSpace Z.left] [CompactSpace P.left]

theorem pull_id : (identity p b).pull k = LinearMap.id := by
  rw [pull,one,dual_id]

theorem pull_comp (a : Regular p b q f) (c : Regular q f t e) :
    (a.comp c).pull k = (c.pull k).comp (a.pull k) := by
  rw [pull,compose,dual_comp]

end Regular
end SharpPeriods.PureActions
