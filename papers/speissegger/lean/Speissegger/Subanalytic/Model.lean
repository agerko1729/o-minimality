module

public import Speissegger.Scalar.Model
public import Speissegger.Subanalytic.Compatible
public import Speissegger.Subanalytic.Scene

@[expose] public section

/-! # The algebra of functions with analytic patch representatives -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Subanalytic.Phase
open Dulac Prepare Scalar

variable {α : Type} {U : Generic α}

def models (K : Algebra (place U)) : Algebra (place U) where
  mem f := K.mem f ∧ Model U f
  congr hf he := ⟨K.congr hf.1 he,hf.2.congr he⟩
  const a := ⟨K.const a,Model.const U a⟩
  add hf hg := ⟨K.add hf.1 hg.1,(hf.2.pair hg.2).comp (v := fun z : Plane => z.1+z.2)
    (.of_forall fun _ => analyticAt_fst.add analyticAt_snd)⟩
  mul hf hg := ⟨K.mul hf.1 hg.1,(hf.2.pair hg.2).comp (v := fun z : Plane => z.1*z.2)
    (.of_forall fun _ => analyticAt_fst.mul analyticAt_snd)⟩
  div hf hg := by
    refine ⟨K.div hf.1 hg.1,?_⟩
    rcases K.either hg.1 with hz | hn
    · exact (Model.const U 0).congr (hz.mono fun _ h => by simp [h])
    exact (hf.2.pair hg.2).comp (v := fun z : Plane => z.1/z.2)
      (hn.mono fun _ h => analyticAt_fst.div analyticAt_snd h)
  power hf q := by
    refine ⟨K.power hf.1 q,?_⟩
    rcases K.either hf.1 with hz | hn
    · exact (Model.const U ((0:ℝ)^(q:ℝ))).congr (hz.mono fun _ h => by simp [h])
    exact hf.2.comp (v := fun z : ℝ => |z|^(q:ℝ))
      (hn.mono fun _ h => analytic_absPower h _)
  comp hf ht ha :=
    ⟨K.comp (fun i => (hf i).1) ht ha,
      (Model.pi (fun i => (hf i).2)).comp (ht.eventually ha.eventually_analyticAt)⟩
  positive hf := K.positive hf.1
  zero hf := K.zero hf.1

theorem models_lift {K : Algebra (place U)} (hK : ∀ f, (algebra U).mem f → K.mem f)
    {f : Point α → ℝ} (hf : (algebra U).mem f) : (models K).mem f := by
  refine ⟨hK _ hf,?_⟩
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨g ∘ project,he,?_⟩
  filter_upwards [U.from_base.eventually hg.analytic] with x hx
  exact hx.comp_of_eq analyticAt_fst rfl

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : α → A)
  {V : A × Plane → Plane}

def position (x : Point α) : A × Plane := (a x.1,x.2)

theorem position_mem {K : Algebra (place U)} (hK : ∀ f, (algebra U).mem f → K.mem f)
    (hy : K.mem last) : K.Maps (position a) := by
  have hb : K.Maps (fun x : Point α => a x.1) :=
    fun L => hK _ (project_factor (Factor.parameter U (L ∘ a)))
  have hx : K.mem (fun x : Point α => x.2.1) := hK _ (project_factor (Factor.expr (.point U)))
  exact K.maps_pair hb (K.maps_pair (K.maps_real hx) (K.maps_real hy))

theorem velocity_model {K : Algebra (place U)} (hK : ∀ f, (algebra U).mem f → K.mem f)
    (hy : K.mem last) (hV : Respects V) : Model U (V ∘ position a) := by
  let L := models K
  have hy' : L.mem last := ⟨hy,Model.of_analytic (.of_forall fun _ => analyticAt_snd)⟩
  have hv := hV L (position_mem a (fun _ hf => models_lift hK hf) hy')
  exact (hv (ContinuousLinearMap.fst ℝ ℝ ℝ)).2.pair (hv (ContinuousLinearMap.snd ℝ ℝ ℝ)).2

end Speissegger.Subanalytic.Phase
