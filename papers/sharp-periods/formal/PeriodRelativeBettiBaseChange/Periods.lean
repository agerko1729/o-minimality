module

public import PeriodRelativeBettiBaseChange.Evaluation
public import PeriodRelativeBettiRealization.Language

@[expose] public section

/-!
# Algebraic scalar readings transported in the original pair give definable period graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes AlgebraicBundle
open scoped Schemes Geometric AlgebraicGeometry
open SharpLN.LN SharpLN.Filtration Converse Set
attribute [local instance] HasDerivedCategory.standard

namespace Regular
variable {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
  {A : Node S} {u : T ⟶ S} {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
  (D : represented A u hg k d) {n v : ℕ} (U : Locus.Domain T n) (a : Locus.Reading D.M n v)
  (f : RealSpace n → Hodge.Vec v)

/-- Transport is in the original scheme pair over the image path. -/
def Branch := ∀ x : U, ∃ b : betti A.p A.i (along u x.val.2) k,
    ∀ (y : U) (γ : Path x y) (c : betti A.p A.i (along u y.val.2) k),
      Schemes.Travels A.p A.i k ((γ.map (Locus.up U).continuous).map (continuous_along u)) b c →
        a y.val.1 y.val.2 (dual D y.val.2 c) = f y.val.1

def rephrase : GeometricPeriods.Reading (P A u hg k) n v := fun t x c => a t x (D.dual x c)

omit [LocallyOfFiniteType S.hom] in
theorem read : D.image.reading (rephrase D a) = a := by
  funext t x b
  exact congrArg (a t x) ((D.dual x).apply_symm_apply b)

theorem branch_iff : Branch D U a f ↔ GeometricPeriods.Branch (P A u hg k) U (rephrase D a) f := by
  constructor
  · intro h x
    obtain ⟨b,hb⟩ := h x
    obtain ⟨v,rfl⟩ := (rebase A.p A.i k u x.val.2).surjective b
    refine ⟨v,fun y γ c hc => ?_⟩
    have e := hb y γ _ ((base_travels A.p A.i k u _ v c).mp hc)
    rw [rebased] at e
    exact e
  · intro h x
    obtain ⟨v,hv⟩ := h x
    refine ⟨rebase A.p A.i k u x.val.2 v,fun y γ c hc => ?_⟩
    obtain ⟨w,rfl⟩ := (rebase A.p A.i k u y.val.2).surjective c
    erw [rebased D _ w]
    exact hv y γ w ((base_travels A.p A.i k u _ v w).mpr hc)

theorem graphs (ha : Locus.Charted U a) (hb : Branch D U a f) :
    Def PerversePeriods.constructed (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) := by
  apply PerversePeriods.graphs D _ ((branch_iff D U a f).mp hb)
  rwa [D.image.algebraic_iff,read]

end Regular

end SharpPeriods.RelativeBetti.BaseChange
