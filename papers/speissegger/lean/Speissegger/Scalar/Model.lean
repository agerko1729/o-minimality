module

public import Hilbert16.Interior.SceneLocal

@[expose] public section

/-!
# Analytic representatives on tested patches

The representatives need only agree on the patch itself. In the
phase interior their agreement extends to a neighbourhood, hence
the given velocity really is analytic at each such point.
-/

noncomputable section
open Set Filter Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Scalar
open Dulac

variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Model (U : Generic α) (f : Point α → E) :=
  ∃ g : Point α → E, f =ᶠ[U.tested] g ∧
    ∀ᶠ x in U.tested, AnalyticAt ℝ (fun y => g (x.1,y)) x.2

namespace Model
variable {U : Generic α} {f g : Point α → E}

theorem of_analytic (h : ∀ᶠ x in U.tested, AnalyticAt ℝ (fun y => f (x.1,y)) x.2) :
    Model U f := ⟨f,.rfl,h⟩

theorem parameter (U : Generic α) (v : α → E) : Model U (fun x => v x.1) :=
  of_analytic (.of_forall fun x => (show AnalyticAt ℝ (fun _ : Plane => v x.1) x.2 from analyticAt_const))

theorem const (U : Generic α) (c : E) : Model U (fun _ => c) := parameter U (fun _ => c)

theorem congr (h : Model U f) (he : f =ᶠ[U.tested] g) : Model U g := by
  obtain ⟨v,hv,ha⟩ := h
  exact ⟨v,he.symm.trans hv,ha⟩

theorem pair {v : Point α → F} (h : Model U f) (k : Model U v) :
    Model U (fun x => (f x,v x)) := by
  obtain ⟨u,hu,ha⟩ := h
  obtain ⟨w,hw,hb⟩ := k
  refine ⟨fun x => (u x,w x),(hu.and hw).mono fun _ e => congrArg₂ Prod.mk e.1 e.2,?_⟩
  exact (ha.and hb).mono fun _ e => e.1.prod e.2

theorem pi {ι : Type} [Fintype ι] {v : Point α → ι → ℝ}
    (h : ∀ i, Model U (fun x => v x i)) : Model U v := by
  choose g he ha using h
  exact ⟨fun x i => g i x,(eventually_all.mpr he).mono fun _ hh => funext hh,
    (eventually_all.mpr ha).mono fun _ hh => AnalyticAt.pi hh⟩

theorem comp (h : Model U f) {v : E → F} (hv : ∀ᶠ x in U.tested, AnalyticAt ℝ v (f x)) :
    Model U (v ∘ f) := by
  obtain ⟨g,he,ha⟩ := h
  refine ⟨v ∘ g,he.mono fun _ h => congrArg v h,?_⟩
  filter_upwards [he,ha,hv] with x he ha hv
  exact hv.comp_of_eq ha he.symm

theorem patch (h : Model U f) {ok : Point α → Prop} (he : ∀ᶠ x in U.tested, ok x) :
    ∃ I : Patch U, (∀ a x, x ∈ region I.test a → ok (a,x)) ∧
      ∀ a, AnalyticOnNhd ℝ (fun x => f (a,x)) (interior (region I.test a)) := by
  obtain ⟨g,hg,ha⟩ := h
  obtain ⟨I,hi⟩ := U.patch (he.and (hg.and ha))
  refine ⟨I,fun a x hx => (hi a x hx).1,fun a x hx => ?_⟩
  apply (hi a x (interior_subset hx)).2.2.congr
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (hi a y hy).2.1.symm

end Model
end Speissegger.Scalar
