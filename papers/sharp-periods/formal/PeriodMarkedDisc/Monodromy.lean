module

public import PeriodMarkedDisc.Expansion
public import PeriodMarkedWeights.Operator

@[expose] public section

/-!
# Integral logarithmic residues from actual transport on the disc
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m)
variable {r : ℝ} (g : C(punctured r,S))
variable {f : Data n m} (p : Parts f) (h : p.Valid r) (e : Reads F g f)
include h e

theorem path {x y : S} {u v : left r} {δ : Path x y}
    (a : Lifted (g.comp (parameter r)) u v δ) : F.period δ=p.log v.val-p.log u.val := by
  obtain ⟨l,hl⟩ := a
  funext i j
  let s : PathCocycles.Arc ℂ := ⟨fun t => p.log (l t).val i j,
    (continuous_apply _).comp ((continuous_apply _).comp ((p.continuous h).comp l.continuous))⟩
  have a (t) : Complex.exp (s t)=F.ratio i j (δ t) := by
    rw [hl t]
    exact (p.exp h (l t) i j).trans (e (parameter r (l t)) i j).symm
  rw [F.log_of_path δ i j s a]
  change p.log (l 1).val i j-p.log (l 0).val i j=_
  rw [l.source,l.target]
  rfl

theorem around (w : left r) :
    F.period ((AdmissibleBetti.turn w).map g.continuous)=Exponential.turn • p.order := by
  rw [← p.deck w]
  apply path F g p h e
  obtain ⟨v,hv⟩ := (RelativeBetti.Monodromy.connector (parameter r) rfl (periodic r w).symm).choose_spec
  exact ⟨v,fun t => congrArg g (hv t)⟩

theorem monodromy (w : left r) :
    AdmissibleLog.normalized 2 1 (MarkedWeights.T F ((AdmissibleBetti.turn w).map g.continuous))=
      Exponential.turn • MarkedWeights.shear F (g (parameter r w)) p.order := by
  rw [MarkedWeights.logarithm,MarkedWeights.N,around F g p h e,MarkedWeights.homogeneous]


end SharpPeriods.MarkedDisc
