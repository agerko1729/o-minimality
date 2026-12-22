module

public import Speissegger.Subanalytic.Alternatives
public import Speissegger.Subanalytic.Approx
public import Speissegger.Subanalytic.Separated

@[expose] public section

/-! # The extension by one order cut -/

noncomputable section
open Set Filter
namespace Speissegger.Subanalytic
variable {X : Type} {p : Place X} {K : Algebra p} {v : X → ℝ}

theorem Offset.member (A : Offset K v) : A.gap.extension.mem v := by
  let J := A.gap.extension
  have hb : J.mem A.b := A.gap.includes A.hb
  have hw : J.mem A.w := A.gap.member
  exact J.congr (J.add hb (J.mul (J.const A.sign) hw)) (.of_forall A.recover)

theorem Cuts.algebra (hc : Cuts K v) (hne : ∀ f, K.mem f → ¬ v =ᶠ[p.u] f) :
    ∃ J : Algebra p, (∀ f, K.mem f → J.mem f) ∧ J.mem v := by
  rcases hc.alternatives hne with h | h
  · obtain ⟨J,hJ,hv,_⟩ := h.algebra
    exact ⟨J,hJ,hv⟩
  obtain ⟨A⟩ := h
  exact ⟨A.gap.extension,fun _ hf => A.gap.includes hf,A.member⟩

end Speissegger.Subanalytic
