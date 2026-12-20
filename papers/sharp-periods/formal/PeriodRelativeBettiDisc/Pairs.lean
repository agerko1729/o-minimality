module

public import PeriodRelativeBettiDisc.Rebase
public import PeriodRelativeBettiDisc.Stratum

@[expose] public section

/-!
# Local monodromy for arbitrary finite families of scheme pairs in every degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle Monodromy
open scoped Classical Topology Schemes RelativeBetti.Geometric

variable {S T X Y : Schemes.Space} [LocallyOfFiniteType S.hom] {c : ℝ}
  (p : X ⟶ S) (i : Y ⟶ X)

/-- This concerns the original fibers and the original total pair over the path. -/
def Controls (f : C(punctured c,Schemes.Point S)) : Prop :=
  ∀ (k : ℕ) (a : punctured c) (δ : Path a a), (diagram (family p i) (δ.map f.continuous)).Good k

theorem controls_rebase [LocallyOfFiniteType T.hom] (u : T ⟶ S) (f : C(punctured c,Schemes.Point T))
    [LocallyOfFiniteType (Schemes.pull p u).hom] [CompactSpace (Schemes.pull p u).left]
    [IsClosedImmersion i.left] (hc : Controls (Schemes.pr₂ p u) (Schemes.pullMap p u i) f) :
    Controls p i ((points u).comp f) :=
  fun k a γ => rebase p i u (γ.map f.continuous) k (hc k a γ)

variable {J : Type*} (V W : J → Schemes.Space) (q : ∀ j, V j ⟶ S) (b : ∀ j, W j ⟶ V j)
  (u : S ⟶ T) (g : ℂ → Schemes.Point T)

def Computes (c : ℝ) (f : C(punctured c,Schemes.Point S)) : Prop :=
  (∀ z : punctured c, points u (f z) = g z) ∧ ∀ j, Controls (q j) (b j) f

def Simultaneous := ∀ᶠ c in atBot, ∃! f, Computes V W q b u g c f

variable [CompactSpace S.left] [Finite J]
  [∀ j, LocallyOfFiniteType (V j).hom] [∀ j, CompactSpace (V j).left]
  [∀ j, IsClosedImmersion (b j).left] [LocallyOfFiniteType T.hom] [IsImmersion u.left]

theorem simultaneous (h : MeromorphicMap g) (hv : Visits g u) : Simultaneous V W q b u g := by
  let _ := Fintype.ofFinite J
  obtain ⟨B,hB⟩ := Local.simultaneous Finset.univ V W q b
  obtain ⟨D,hD,hd⟩ := lies u B g h hv
  have hr (j : J) := (hB D hD D.space D.enter Subset.rfl j (Finset.mem_univ _)).1.stable
  filter_upwards [hd] with c hc
  obtain ⟨f,hf,_⟩ := hc
  let a := (points D.enter).comp f
  have he (z : punctured c) : points u (a z) = g z := (Category.assoc (f z) D.enter u).trans (hf.1 z)
  refine ⟨a,⟨he,fun j => ?_⟩,fun e h' => ContinuousMap.ext fun z => Schemes.along_inj u ((h'.1 z).trans (he z).symm)⟩
  apply controls_rebase (q j) (b j) D.enter f
  intro k x γ
  let P : GeometricPeriods.Pair D.space :=
    ⟨_,_,Schemes.pr₂ (q j) D.enter,Schemes.pullMap (q j) D.enter (b j),k,hr j⟩
  exact actual P (γ.map f.continuous) (hf.2.2 P x γ).homology

end SharpPeriods.RelativeBetti.DiscMonodromy
