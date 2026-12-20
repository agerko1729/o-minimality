module

public import PeriodAdmissibleBetti.Generator

@[expose] public section

/-!
# Invariance of the disc condition under a nonzero change of winding number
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
variable {r q : ℝ} (f : C(punctured r,Schemes.Point S)) (g : C(punctured q,Schemes.Point S))
variable (w : Weights W c) (h : DiscMonodromy.Meromorphic f)

include w h

theorem pullback (a : C(left q,left r)) (he : ∀ x,g (parameter q x)=f (parameter r (a x)))
    (z : left q) {m : ℕ} (hm : m≠0)
    (j : a (translate q z)=(translate r)^[m] (a z) ∨ a z=(translate r)^[m] (a (translate q z))) :
    All g W c ↔ All f W c := by
  let δ := (turn z).map g.continuous
  have hd : Lifted (f.comp (parameter r)) (a z) (a (translate q z)) δ := by
    obtain ⟨u,hu⟩ := turns g z
    exact ⟨u.map a.continuous,fun t => (hu t).trans (he _)⟩
  have x := DiscMonodromy.verified.localSystem S P r f h _ (turn (a z))
  have b := Monodromy.winding P (f.comp (parameter r)) (translate r)
    (fun t => congrArg f (periodic r t)) (turns f (a z)) x.homology hd ⟨m,j⟩
  rw [nonzero f w h hd hm j]
  exact ⟨fun p => p _ _,propagate g w (turns g z) b⟩

theorem shrink (b : q≤r) : All (f.comp (DiscMonodromy.widen b)) W c ↔ All f W c :=
  pullback f _ w h (DiscMonodromy.widenLog b) (fun _ => rfl)
    ⟨↑(q-1),show q-1<q by linarith⟩ one_ne_zero (.inl rfl)


end SharpPeriods.AdmissibleBetti
