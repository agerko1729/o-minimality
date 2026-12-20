module

public import PeriodAdmissibleBetti.Winding

@[expose] public section

/-!
# One turn tests every loop of the punctured disc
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

open Monodromy (punctured parameter translate left periodic Lifted)
variable {r : ℝ} (f : C(punctured r,Schemes.Point S))

def All (W : Filtration P l) (c : Fin l → ℤ) :=
  ∀ (b : punctured r) (δ : Path b b), C2 (δ.map f.continuous) W c

def turn (z : left r) : Path (parameter r z) (parameter r z) :=
  (Monodromy.connector (parameter r) rfl (periodic r z).symm).choose

omit [Smooth S.hom] in
theorem turns (z : left r) :
    Lifted (f.comp (parameter r)) z (translate r z) ((turn z).map f.continuous) := by
  obtain ⟨v,h⟩ := (Monodromy.connector (parameter r) rfl (periodic r z).symm).choose_spec
  exact ⟨v,fun i => congrArg f (h i)⟩

theorem propagate (w : Weights W c) {z : left r} (hg : Lifted (f.comp (parameter r)) z (translate r z) γ)
    (h : Monodromy.Bound P γ) (v : C2 γ W c) : All f W c := by
  intro b δ
  obtain ⟨a,t,p⟩ := Monodromy.lift r δ
  obtain ⟨m,j⟩ := Monodromy.jump r (p.source.symm.trans p.target)
  obtain ⟨u,hu⟩ := p
  exact (winding (f.comp (parameter r)) (translate r) (fun x => congrArg f (periodic r x))
    hg w h ⟨u,fun i => congrArg f (hu i)⟩ j).mpr (.inr v)

theorem generator (w : Weights W c) (h : DiscMonodromy.Meromorphic f) (z : left r) :
    All f W c ↔ Test ((turn z).map f.continuous) W c := by
  have t := DiscMonodromy.verified.localSystem S P r f h _ (turn z)
  rw [← (result w t).test]
  exact ⟨fun p => p _ _,propagate f w (turns f z) t.homology⟩

theorem nonzero (w : Weights W c) (h : DiscMonodromy.Meromorphic f)
    {v u : left r} (hγ : Lifted (f.comp (parameter r)) v u γ)
    {m : ℕ} (hm : m≠0) (j : u=(translate r)^[m] v ∨ v=(translate r)^[m] u) :
    All f W c ↔ C2 γ W c := by
  have q := DiscMonodromy.verified.localSystem S P r f h _ (turn v)
  have p := winding (f.comp (parameter r)) (translate r) (fun x => congrArg f (periodic r x))
    (turns f v) w q.homology hγ j
  rw [p,or_iff_right hm,(result w q).test]
  exact generator f w h v


end SharpPeriods.AdmissibleBetti
