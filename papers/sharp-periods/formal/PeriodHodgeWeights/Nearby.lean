module

public import PeriodHodgeWeights.Minors

@[expose] public section

/-!
# Horizontal frames of the quotient on analytic neighborhoods
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}

theorem moves {O : Set (Schemes.Point S)} (ho : IsOpen O) (γ : Path x y)
    (h : ∀ t,γ t ∈ O) {w : DualSection D.M} (hw : Horizontal D.F O w) :
    parallel D.F (.mk γ) (w x) = w y := by
  have ha : Along D.F γ (fun t => w (γ t)) :=
    fun t => ⟨O,ho,h t,w,hw,Eventually.of_forall fun _ => rfl⟩
  have ht := along_monodromy D.F γ _ ha (congr_arg_heq w γ.source)
  exact eq_of_heq (ht.symm.trans (congr_arg_heq w γ.target))

variable {W : Flag P} (hw : RationalFlat W)
include hw

theorem nearby {b : Fin r → Dual D.M x} (hb : Fits D W b) :
    ∃ O ∈ 𝓝 x, ∃ w : Fin r → DualSection D.M, (∀ i,Horizontal D.F O (w i)) ∧
      (∀ i,w i x = b i) ∧ ∀ᶠ y in 𝓝 x,Fits D W (fun i => w i y) := by
  obtain ⟨A,hx,_⟩ := solutions D.F x univ_mem
  let w := fun i => A.family ((A.basis x hx).symm (b i))
  have he (i) : w i x = b i := (A.eqn x hx _).symm.trans ((A.basis x hx).apply_symm_apply _)
  have ho := A.opened.mem_nhds hx
  refine ⟨_,ho,w,fun _ => A.flat _,he,?_⟩
  filter_upwards [(RelativeBetti.contracts_scheme S).joins x A.O ho] with y hy
  obtain ⟨γ,hγ⟩ := hy
  have hm : move D γ b = fun i => w i y := by
    funext i
    rw [move,comp_apply,← he]
    exact moves D A.opened γ hγ (A.flat _)
  exact hm ▸ fits_move D hw γ b hb

theorem missing (h : ¬ Available D W r x) : ∀ᶠ y in 𝓝 x,¬ Available D W r y := by
  filter_upwards [(RelativeBetti.contracts_scheme S).joins x univ univ_mem] with y hy
  obtain ⟨γ,_⟩ := hy
  exact fun he => h ((available_move D hw γ).mpr he)

end SharpPeriods.HodgeWeights
