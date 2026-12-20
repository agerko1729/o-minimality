module

public import PeriodGeometricProducts.Product

@[expose] public section

/-!
# Products of a pair under arbitrary base change into the tested locus
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open Schemes (Point along)
open RelativeBetti.Geometric

variable {S X Y V : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X) (u : V ⟶ S)

def Whole (W : Set S.left) : Prop :=
  ∀ (B : Type) [MetricSpace B] [ContractibleSpace B] (g : C(B,Point S)),
    (∀ b, Schemes.origin (g b) ∈ W) → Nonempty (Trivialization p i g)

def rebase {B : Type} [TopologicalSpace B] (g : C(B,Point V)) (T : Trivialization p i (along u ∘ g)) :
    Trivialization (Schemes.pr₂ p u) (Schemes.pullMap p u i) g where
  M := T.M
  A := T.A
  map := T.map.trans (changed p u g).symm
  proj := T.proj
  relative z := by
    change ((changed p u g).symm (T.map z)) ∈ locus _ _ (range (along (Schemes.pullMap p u i))) ↔ _
    rw [changed_locus,Homeomorph.apply_symm_apply]
    exact T.relative z

theorem Whole.restricted (h : Whole p i (range u.left)) :
    Whole (Schemes.pr₂ p u) (Schemes.pullMap p u i) univ := by
  intro B _ _ g _
  obtain ⟨T⟩ := h B ⟨along u ∘ g,(Schemes.continuous_along u).comp g.continuous⟩ fun b =>
    ⟨Schemes.origin (g b),rfl⟩
  exact ⟨rebase p i u g T⟩

theorem Whole.trivializes [LocallyOfFiniteType S.hom] (h : Whole p i univ) :
    (RelativeBetti.family p i).Trivializes := by
  intro s
  obtain ⟨U,hx,_,hm,hc⟩ := RelativeBetti.Local.metric_basis s univ Filter.univ_mem
  let _ := hm
  let _ := hc
  let _ := TopologicalSpace.metrizableSpaceMetric (U : Set (Point S))
  obtain ⟨L⟩ := h (U : Set (Point S)) ⟨Subtype.val,continuous_subtype_val⟩ (fun _ => mem_univ _)
  exact ⟨U,L.localProduct,U.isOpen.mem_nhds hx,L.joint⟩

end SharpPeriods.GeometricProducts
