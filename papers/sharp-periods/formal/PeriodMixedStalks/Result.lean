module

public import PeriodMixedStalks.Detection
public import PeriodMixedStalks.Filtered

@[expose] public section

/-!
# Filtered lifting criteria for algebraic sections and exact sequences
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

variable (f : M ⟶ N) (X Y : Part M) (A B : Part N)

def required := fun x => tests A B x ⊓ (Map.fiber f x).range

structure Result : Prop extends Strict f X Y A B where
  affine : OnAffine f X Y A B
  fibers : ∀ U : S.left.Opens, IsAffineOpen U →
    (piece X U ⊓ piece Y U).map (Map.app f U) = allowed (required f A B) U

variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {F : Connection M} {G : Connection N}

theorem result (hf : RationalMorphism.Flat G F f) (h : Strict f X Y A B) (a : Into f X A) (b : Into f Y B) :
    Result f X Y A B := by
  have e := h.affine f X Y A B a b
  refine ⟨h,e,fun U hU => ?_⟩
  rw [e U hU,← allowed_iff A B U]
  ext v
  rw [Submodule.mem_inf,affine_image f hf hU]
  exact ⟨fun t x hx => ⟨t.1 x hx,t.2 x hx⟩,fun t => ⟨fun x hx => (t x hx).1,fun x hx => (t x hx).2⟩⟩

variable {L : S.left.Modules} (g : N ⟶ L) [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]

theorem Result.exact (h : Result f X Y A B) (hc : f ≫ g = 0)
    (hg : ∀ x : Schemes.Point S, Function.Exact (Map.fiber f x) (Map.fiber g x)) :
    (∀ s, partImage f X Y s = step s A ⊓ step s B ⊓ (Map.stalk g s).ker) ∧
    ∀ U : S.left.Opens, IsAffineOpen U →
      (piece X U ⊓ piece Y U).map (Map.app f U) = piece A U ⊓ piece B U ⊓ (Map.app g U).ker := by
  constructor
  · intro s
    rw [LinearMap.exact_iff.mp (exact_stalks f g hc hg s)]
    exact h.stalks s
  intro U hU
  rw [LinearMap.exact_iff.mp (exact_affine f g hc hg hU)]
  exact h.affine U hU

end SharpPeriods.MixedStalks
