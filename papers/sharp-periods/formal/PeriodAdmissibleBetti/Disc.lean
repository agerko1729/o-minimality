module

public import PeriodAdmissibleBetti.Loop
public import PeriodRelativeBettiDisc

@[expose] public section

/-!
# A finite rational criterion on every meromorphic disc
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {γ : Path s s}

theorem result (w : Weights W c) (h : Monodromy.Conclusion P γ) : Result γ W c := by
  have he := (Monodromy.positive (rank P s)).ne'
  have q := AdmissibleOperator.result (w.stalk γ) he h.rational
  have p := AdmissibleOperator.result (w.complex γ) he h.complex
  have v := (w.expansion γ).difference (e P s)
  have t := v.passes c (rank P s)
  have u : C2 γ W c ↔ Test γ W c :=
    ⟨fun ⟨_,a⟩ => ((q.exact _).mp a).1,fun a => ⟨_,(q.exact _).mpr ⟨a,rfl⟩⟩⟩
  exact ⟨q,p,u,t,fun H => (p.exact H).trans (and_congr_left' (t.symm.trans u.symm)),
    fun H => (q.exact H).trans (and_congr_left' u.symm),
    fun k => (v.stage c (Fin.last l) k).1, fun k => (v.stage c (Fin.last l) k).2⟩

theorem Result.complex_iff (h : Result γ W c) :
    C2 γ W c ↔ ∃ M,Relative (NC P γ) (W s) c M :=
  ⟨fun a => ⟨_,(h.solution _).mpr ⟨a,rfl⟩⟩,fun ⟨_,g⟩ => ((h.solution _).mp g).1⟩

open Monodromy
variable {a : ℝ} (f : C(punctured a,Schemes.Point S))

theorem disc (w : Weights W c) (h : DiscMonodromy.Meromorphic f)
    {b : punctured a} (u : Path b b) : Result (u.map f.continuous) W c :=
  result w (DiscMonodromy.verified.localSystem S P a f h b u)


end SharpPeriods.AdmissibleBetti
