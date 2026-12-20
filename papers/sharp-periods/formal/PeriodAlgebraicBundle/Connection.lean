module

public import PeriodAlgebraicBundle.Stalk
public import PeriodAlgebraicBundle.Chart

@[expose] public section

/-! # Algebraic connections and holomorphic horizontal duals -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open CategoryTheory AlgebraicGeometry SharpLN.LN
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} (M : X.left.Modules)

/-- A flat algebraic connection on the affine site of a scheme. -/
structure Connection where
  affine (U : Op X) : FormalConnection.Flat (Op.ring U) (Op.sections U M)
  res : ∀ {U V : Op X} (h : V ≤ U) {D E}, FormalConnection.Related (Op.res U V h) D E →
    ∀ w, Stalk.cut M (show V.val ≤ U.val from h) ((affine U).apply D w) =
      (affine V).apply E (Stalk.cut M (show V.val ≤ U.val from h) w)

/-- A section of the complex dual. Its values outside a specified open
will never enter the horizontal equations. -/
abbrev DualSection := (x : Schemes.Point X) → Dual M x

variable {M} (F : Connection M)

/-- Holomorphic horizontal duals differentiate the evaluation of every
local section by applying the connection to that section. -/
structure Horizontal (O : Set (Schemes.Point X)) (w : DualSection M) : Prop where
  analytic : ∀ {n} (p : Space n → Schemes.Point X) (x : Space n), Probe p x → p x ∈ O →
    ∀ U : Op X, p x ∈ Op.locus U → ∀ s : Op.sections U M, AnalyticAt ℂ (fun z => (w (p z)).eval s) x
  rule : ∀ {n} (p : Space n → Schemes.Point X) (x : Space n), Probe p x → p x ∈ O →
    ∀ U : Op X, p x ∈ Op.locus U → ∀ v δ, Tangent U p x v δ → ∀ s : Op.sections U M,
    fderiv ℂ (fun z => (w (p z)).eval s) x v = (w (p x)).eval ((F.affine U).apply δ s)

def Along {Z : Type} [TopologicalSpace Z] (γ : Z → Schemes.Point X) (w : ∀ t, Dual M (γ t)) :=
  ∀ t, ∃ V, IsOpen V ∧ γ t ∈ V ∧ ∃ g : DualSection M, Horizontal F V g ∧ ∀ᶠ y in 𝓝 t, w y = g (γ y)

namespace Chart

variable (C : Chart M) (s : C.Pieces)

def matrix : Fin C.n → Matrix (Fin C.r) (Fin C.r) C.ring :=
  Variation.matrix (F.affine C.U) C.d C.frame

def system : Point.Equation (C.part s) C.r := equation C.Q _ (matrix F C)

def repr (a : C.sections) (i : Fin C.r) := fraction C.Q (C.frame.repr a i)

theorem regular : Descent.Regular (C.part s) (system F C s).localMatrix :=
  integrable C.Q C.coordinates rfl (C.generic s) (F.affine C.U) C.frame

theorem eval_matrix {z : C.Ambient} (hz : z ∈ C.full.part) (i j k) :
    (system F C s).localMatrix i z j k = Op.value C.U (matrix F C i j k) (C.enter s z) :=
  (value_fraction C.Q _ _).trans (C.enter_value s hz _).symm

def vector (x : Schemes.Point X) (w : Dual M x) := w.vec C.U C.basis

theorem eval_repr {z : C.Ambient} (hz : z ∈ C.full.part) (a : C.sections) (w : Dual M (C.enter s z)) :
    w.eval a = ∑ i, (C.repr a i).value z * C.vector _ w i := by
  simp only [repr,value_fraction,← C.enter_value s hz]
  exact Dual.coordinates _ _ (C.mem s z) _ _

def read (g : DualSection M) (z : C.Ambient) := C.vector (C.enter s z) (g (C.enter s z))

end Chart

end SharpPeriods.AlgebraicBundle


end

/-! ## Étale equations of a horizontal dual section -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Chart
open CategoryTheory AlgebraicGeometry SharpLN.LN Metric
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M} (C : Chart M)
    (s : C.Pieces) {O : Set (Schemes.Point X)} {g : DualSection M} (hg : Horizontal F O g)

include hg in
theorem on_ball (D : (C.part s).Disc) (b : ℝ) (hi : ball 0 b ⊆ Etale.zone D)
    (ho : MapsTo (C.path s D) (ball 0 b) O) :
    SharpPeriods.Horizontal.Section (ball 0 b) (Etale.coeff D (C.system F s).localMatrix)
      (C.read s g ∘ Etale.back D) := by
  constructor
  · intro j x hx
    exact hg.analytic _ _ (C.probe s D (hi hx)) (ho hx) C.U (C.mem s _) (C.frame j)
  intro i x hx
  funext j
  let a := (F.affine C.U).apply (C.d i) (C.frame j)
  have h := hg.rule _ _ (C.probe s D (hi hx)) (ho hx) C.U (C.mem s _) _ _ (C.tangent s D (hi hx) i) (C.frame j)
  have e := C.eval_repr s (C.part_sub s (Etale.back_into D (hi hx))) a (g (C.path s D x))
  exact h.trans e

include hg in
theorem solves (ho : IsOpen O) {z : C.Ambient} (hz : z ∈ (C.part s).part) (he : C.enter s z ∈ O) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ ∃ Y, Descent.Solves (C.part s) (C.system F s).localMatrix W Y ∧
      EqOn (C.read s g) Y ((C.part s).part ∩ W) := by
  obtain ⟨D,hD⟩ := (C.part s).disc_exists hz
  have hO : C.path s D 0 ∈ O := by rwa [Chart.path,comp_apply,Etale.back_zero D D.inside,hD]
  have hn : Etale.zone D ∩ (C.path s D ⁻¹' O) ∈ 𝓝 0 :=
    inter_mem ((Etale.zone_open D).mem_nhds (Etale.zone_zero D))
      (C.path_cont s D (Etale.zone_zero D) (ho.mem_nhds hO))
  obtain ⟨b,hb,ht⟩ := Metric.mem_nhds_iff.mp hn
  have hi := ht.trans inter_subset_left
  have hy := on_ball C s hg D b hi (fun _ h => (ht h).2)
  refine ⟨Etale.window D b,Etale.window_open ..,hD ▸ Etale.window_center D hb,_,Etale.push D hi hy,fun y hy => ?_⟩
  simp only [comp_apply,Etale.back_input D hy.1 hy.2.1]

theorem germs {Z : Type} [TopologicalSpace Z] (p : Z → C.Ambient) (hp : Continuous p)
    (hm : ∀ t, p t ∈ (C.part s).part) (w : ∀ t, Dual M (C.enter s (p t)))
    (hw : Along F (C.enter s ∘ p) w) :
    Descent.Germs (C.part s) (C.system F s).localMatrix p (fun t => C.vector _ (w t)) := by
  intro t
  obtain ⟨O,ho,hx,g,hg,h⟩ := hw t
  obtain ⟨W,hW,ht,Y,hY,he⟩ := C.solves s hg ho (hm t) hx
  refine ⟨W,hW,ht,Y,hY,?_⟩
  filter_upwards [h,hp.continuousAt (hW.mem_nhds ht)] with y h₁ h₂
  rw [h₁]
  exact he ⟨hm y,h₂⟩

end SharpPeriods.AlgebraicBundle.Chart
