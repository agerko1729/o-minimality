module

public import PeriodRelativeBettiLocalSystem.Fields

@[expose] public section

/-!
# Restriction of neighborhood cohomology to rational Betti classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped Classical Topology

variable {P T : TopPair.{0}} (k : ℕ) (f : P ⟶ T)

theorem pull_bijective (h : Function.Bijective (pull k f)) : Function.Bijective (Scalar.pull ℚ k f) := by
  constructor
  · intro x y he
    apply Scalar.injective T k
    apply h.1
    rw [← Scalar.embedding_natural,← Scalar.embedding_natural,he]
  intro v
  obtain ⟨a,ha⟩ := h.2 (Scalar.embedding P k v)
  refine ⟨Scalar.retraction T k a,?_⟩
  have he : Scalar.retraction P k (pull k f a) = Scalar.pull ℚ k f (Scalar.retraction T k a) :=
    Scalar.post_natural P k Scalar.projectQ.toAddMonoidHom f a
  rw [← he,ha]
  exact Scalar.left P k v

theorem reflects (h : Function.Bijective (pull k f)) (z : Cohomology T k) :
    pull k f z ∈ (Scalar.embedding P k).range ↔ z ∈ (Scalar.embedding T k).range := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨v,rfl⟩ := (pull_bijective k f h).2 a
    exact ⟨v,h.1 ((Scalar.embedding_natural P k f v).symm.trans ha)⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,Scalar.embedding_natural P k f v⟩

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
  (U : Opens S) {x : S} (hx : x ∈ U)

abbrev localCohomology : TopCat.Presheaf (ModuleCat.{0} ℚ) (TopCat.of S) :=
  F.tubes.op ⋙ cochainFunctor ℚ ⋙ homologyFunctor _ _ k

def onOpen : cohom ℚ (F.tube U) k →ₗ[ℚ] sections F k U :=
  ((F.restrictTo k U).toAddMonoidHom.toRatLinearMap.comp (Scalar.includeQ (F.tube U) k)).codRestrict
    (sections F k U) (fun s x hx => by
      change (F.restrictTo k U (Scalar.includeQ (F.tube U) k s)).val x ∈ _
      rw [F.restrict_value k U hx]
      exact ⟨_,Scalar.embedding_natural (F.pair x) k (F.insert hx) (Scalar.identify ℚ _ k s)⟩)

theorem onOpen_value (v : cohom ℚ (F.tube U) k) :
    (value F k hx (onOpen k F U v)).val = Scalar.includeQ (F.pair x) k
      (homologyMap ((cochainFunctor ℚ).map (F.insert hx).op) k v) :=
  (F.restrict_value k U hx _).trans (Scalar.include_natural _ k _ _).symm

def onOpens : localCohomology k F ⟶ fields F k where
  app W := ModuleCat.ofHom (onOpen k F W.unop)
  naturality U W f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (v : cohom ℚ (F.tube U.unop) k) => Subtype.ext ?_
    let h := leOfHom f.unop
    change F.restrictTo k W.unop (Scalar.includeQ _ k (homologyMap ((cochainFunctor ℚ).map (F.enlarge h).op) k v)) =
      (F.rule k).res h (F.restrictTo k U.unop (Scalar.includeQ _ k v))
    rw [Scalar.include_natural,F.restrict_natural]

theorem value_bijective (h : Function.Bijective (pull k (F.insert hx))) :
    Function.Bijective ((value F k hx).comp (onOpen k F U)) := by
  have he (v : cohom ℚ (F.tube U) k) : (value F k hx (onOpen k F U v)).val =
      Scalar.embedding (F.pair x) k (Scalar.pull ℚ k (F.insert hx) (Scalar.identify ℚ _ k v)) :=
    (F.restrict_value k U hx _).trans (Scalar.embedding_natural _ k _ _).symm
  let a := (Scalar.identify ℚ (F.tube U) k).trans
    (LinearEquiv.ofBijective _ (pull_bijective k _ h))
  let b := LinearEquiv.ofInjective (Scalar.embedding (F.pair x) k) (Scalar.injective _ _)
  have eq : (value F k hx).comp (onOpen k F U) = (a.trans b).toLinearMap :=
    LinearMap.ext fun v => Subtype.ext (he v)
  rw [eq]
  exact (a.trans b).bijective

end SharpPeriods.RelativeBetti.LocalSystem
