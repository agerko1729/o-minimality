module

public import Speissegger.Frechet.Frame

@[expose] public section

/-! # A uniform subdivision bound in a translated chart -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet.Frame
open Itinerary

set_option autoImplicit false

variable (F : Frame) {A : Type} {V : A × Plane → Plane} {E : Set (A × Ends)} {r : ℝ}

def ends (E : Set (A × Ends)) : Set (A × Ends) :=
  {w | (w.1,F.out w.2.1,F.out w.2.2) ∈ E}

theorem inverse_ball {z : Plane} (hz : z ∈ Metric.ball F.center r) :
    F.inv z ∈ Metric.ball 0 (r/F.radius) :=
  (F.out_ball _ _).mp (by rwa [F.out_inv])

theorem suitable (hr : 0 < r) (h : Suitable V E (ballBlock r F.center)) :
    Suitable (F.model V) (F.ends E) (ballBlock (r/F.radius) 0) := by
  intro a x y he
  rcases h a (F.out x) (F.out y) he with ⟨i,hi⟩ | ⟨_,_,hx,hy,_⟩
  · refine .inl ⟨i,fun z hz => (F.axis_model V a z i).mpr (hi _ (.inr ?_))⟩
    apply (F.out_ball _ _).mpr
    rcases hz with (h | h) | h <;> exact h
  exact .inr ⟨Metric.isOpen_ball,plane_boundary _ (div_pos hr F.pos),
    fun h => hx ((F.out_ball _ _).mpr h),fun h => hy ((F.out_ball _ _).mpr h),Subset.rfl⟩

theorem push_depth {n : ℕ} (hd : SplitDepth (F.model V) (F.ends E) (ballBlock (r/F.radius) 0) n) :
    SplitDepth V E (ballBlock r F.center) n := by
  intro a η T s t X hv he hs hst ht hx hi hy
  have he' : (a,F.inv (η 0),F.inv (η T)) ∈ F.ends E := by
    change (a,F.out (F.inv (η 0)),F.out (F.inv (η T))) ∈ E
    rwa [F.out_inv,F.out_inv]
  exact F.push_split (hd a (F.inv ∘ η) T s t (F.pull_segment hv) he' hs hst ht
    (F.inverse_ball hx) (fun q hq => F.inverse_ball (hi q hq)) (F.inverse_ball hy))

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {B : Set A}

theorem depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall F.center F.radius)) (he : E ⊆ Prod.fst ⁻¹' B)
    (hr : 0 < r) (hs : r < F.radius) (hd : Suitable V E (ballBlock r F.center)) :
    ∃ n, SplitDepth V E (ballBlock r F.center) n := by
  let b := ballBlock (A := A) (r/F.radius) 0
  have hcl : closure (Metric.ball (0:Plane) (r/F.radius)) ⊆ Metric.ball 0 1 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ((div_lt_one F.pos).mpr hs))
  have hsq := subset_closure.trans hcl
  have hx : Analytic.Boxed B b := ⟨fun _ _ => hsq,fun _ _ => hsq,fun _ _ => hsq,fun _ _ => hcl⟩
  have he' : F.ends E ⊆ Prod.fst ⁻¹' B := fun w h => @he (w.1,F.out w.2.1,F.out w.2.2) h
  obtain ⟨n,hn⟩ := analytic_split hB hb (F.model_analytic ha) he' (bs := [b]) (by
    simp only [List.mem_singleton,forall_eq]
    exact ⟨ballBlock_named _ _,hx,F.suitable hr hd⟩)
  exact ⟨n,F.push_depth (hn b (by simp))⟩

end Speissegger.Frechet.Frame
