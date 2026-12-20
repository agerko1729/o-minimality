module

public import PeriodLogarithmicRows.Analytic
public import PeriodMarkedDisc

@[expose] public section

/-!
# Evaluation of horizontal classes against actual disc solutions
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


open RelativeBetti.Monodromy (left)
open BoundaryTransport (Tube)
variable (D : Image P) (C : Chart D.M)
variable {c : ℝ} (G : Tube C.ring c) (Y : Disc.LogSolution (G.matrix C.t (C.matrix D.F)) c)

abbrev point (w : left c) := BoundaryTransport.base C G w.val
abbrev column (w : left c) (v : Fin C.r → ℂ) := BoundaryTransport.frame C D.F G Y w.val v

theorem track_continuous : Continuous (point D C G) := by
  refine (Op.embedding C.U).continuous.comp ((AffineRings.continuous_iff _).mpr ?_)
  intro a
  refine continuous_iff_continuousAt.mpr fun w => ?_
  exact (BoundaryTransport.analytic C G w.2 a).continuousAt.comp_of_eq
    (Complex.continuous_exp.comp continuous_subtype_val).continuousAt rfl

def pairing (b : Sect P) (v : Fin C.r → ℂ) (w : left c) :=
  D.identify.toDR (point D C G w) (b (point D C G w)) (column D C G Y w v)

theorem locally (b : Sect P) (v : Fin C.r → ℂ) (w : left c)
    (h : b∈P.germs (point D C G w)) :
    ∀ᶠ t in 𝓝 w,pairing D C G Y b v t=pairing D C G Y b v w := by
  obtain ⟨O,ho,hx,s,hs,t⟩ := BoundaryTransport.along C D.F G Y v w.2
  have e : ∀ᶠ z in 𝓝 w,column D C G Y z v=s (point D C G z) := by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually t] with z hz
    apply (C.linear _ (Op.mem C.U _)).injective
    exact (BoundaryTransport.coords C D.F G Y z.2 v).trans hz
  have f := (D.identify.flat _ b).mp h O (ho.mem_nhds hx) s hs
  filter_upwards [e,(track_continuous D C G).continuousAt.tendsto.eventually f] with z ez fz
  rw [pairing,pairing,ez,e.self_of_nhds]
  exact fz

theorem solution (b : Sect P) (w : left c) (j : Fin C.r) :
    pairing D C G Y b (Pi.single j 1) w=
      ∑ k,RegularSections.row D C b k (G.point (Complex.exp w.val)) * Y.Y w.val k j := by
  refine (BoundaryTransport.pairing D C (Op.mem _ _) _ _).trans ?_
  have h := BoundaryTransport.coords C D.F G Y w.2 (Pi.single j 1)
  rw [BoundaryTransport.col,Matrix.mulVec_single_one] at h
  exact congrArg (dotProduct (fun k => RegularSections.row D C b k (G.point (Complex.exp w.val)))) h


end SharpPeriods.LogarithmicRows
