module

public import PeriodEtale.Unique
public import PeriodEtale.Homotopy

@[expose] public section

/-!
# The local system of germs on a smooth étale chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN AlgebraicChart Descent Horizontal Matrix Exponential

open scoped Topology Classical
variable {n a r : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}

namespace Chart
variable {x : A.part} (C : Chart A Y x)

def frame (z : A.part) : Horizontal.Vector r ≃ Horizontal.Vector r :=
  if h : z.val ∈ C.U then Equiv.ofBijective _ (C.bij z.val ⟨z.prop,h⟩) else Equiv.refl _

theorem frame_eq (z : A.part) (h : z.val ∈ C.U) (v : Horizontal.Vector r) :
    C.frame z v = C.F v z.val := by rw [frame,dite_eq_left h]; rfl

end Chart

variable (h : Descent.Regular A Y)

def selected (i : A.part) := (chart_exists h i).some

def system : Atlas A.part (Horizontal.Vector r) where
  U i := Subtype.val ⁻¹' (selected h i).U
  isOpen i := (selected h i).op.preimage continuous_subtype_val
  center i := (selected h i).mem
  frame i := (selected h i).frame
  uniq i j x hi hj c d he := by
    let C := selected h i
    let D := selected h j
    rw [C.frame_eq x hi,D.frame_eq x hj] at he
    have hu := C.op.mem_nhds hi
    have hv := D.op.mem_nhds hj
    have hh := agree h (C.solves c) (D.solves d) x.prop hu hv he
    have ht : Tendsto (Subtype.val : A.part → _) (𝓝 x) (𝓝 x.val) := continuous_subtype_val.tendsto x
    filter_upwards [ht hu,ht hv,ht.eventually hh] with y hy hy' he'
    rw [C.frame_eq y hy,D.frame_eq y hy',he' y.prop]

variable {T : Type} [TopologicalSpace T] {p : T → A.part} {w : T → Horizontal.Vector r}

theorem along_iff (hp : Continuous p) :
    (system h).Along p w ↔ Germs A Y (Subtype.val ∘ p) w := by
  have hv : Continuous (Subtype.val ∘ p) := continuous_subtype_val.comp hp
  constructor
  · intro hw t
    obtain ⟨i,c,hi,he⟩ := hw t
    let C := selected h i
    refine ⟨C.U,C.op,hi,C.F c,C.solves c,?_⟩
    filter_upwards [he,hv.continuousAt (C.op.mem_nhds hi)] with z hz hU
    exact hz.trans (C.frame_eq _ hU c)
  intro hw t
  obtain ⟨U,ho,hu,X,hX,he⟩ := hw t
  let i := p t
  let C := selected h i
  let c := (C.frame i).symm (X i.val)
  have h0 : X i.val = C.F c i.val := ((C.frame i).apply_symm_apply _).symm.trans (C.frame_eq i C.mem c)
  have hh := agree h hX (C.solves c) i.prop (ho.mem_nhds hu) (C.op.mem_nhds C.mem) h0
  refine ⟨i,c,C.mem,?_⟩
  filter_upwards [he,hv.continuousAt (C.op.mem_nhds C.mem),hv.continuousAt.eventually hh] with y hy hv' hh'
  exact (hy.trans (hh' (p y).prop)).trans (C.frame_eq _ hv' c).symm

theorem continuous_along (hp : Continuous p) (hw : (system h).Along p w) : Continuous w := by
  have hh := (along_iff h hp).mp hw
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨U,_,hu,X,hX,he⟩ := hh t
  have hc : ContinuousAt X (p t).val :=
    continuousAt_pi.mpr fun i => (hX.1 i _ ⟨(p t).prop,hu⟩).continuousAt
  exact (hc.comp (f := Subtype.val ∘ p) (continuous_subtype_val.comp hp).continuousAt).congr_of_eventuallyEq he

end SharpPeriods.Etale
