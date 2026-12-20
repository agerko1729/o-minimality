module

public import PeriodRelativeBettiMonodromy.Matrix

@[expose] public section

/-!
# The deck generator acts on the actual relative cycles of the scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Matrix Module Exponential CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods
open scoped Schemes Topology
open Set Filter Function

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : GeometricPeriods.Image P)
  {r : ℕ} {M : Mat r} (Y : DiscTransport D.F M) {z : ℂ}

abbrev upper {u v : ℂ} (a : Path u v) := ∀ t, 0 < (a t).im

def straight (w : ℂ) : Path w (w+1) where
  toFun t := w + (t.val:ℂ)
  continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
  source' := by simp
  target' := by simp

theorem straight_upper {w : ℂ} (hw : 0 < w.im) : upper (straight w) := by
  intro t
  change 0 < (w + (t.val:ℂ)).im
  simpa using hw

variable (a : Path z (z+1)) (ha : upper a)

def project : Path (Y.p z) (Y.p z) where
  toFun t := Y.p (a t)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (HodgeComparison.curve_continuous (Y.analytic _ (ha t))).comp a.continuous.continuousAt
  source' := by rw [a.source]
  target' := by rw [a.target,Y.periodic z (a.source ▸ ha 0)]

def cycleFrame (w : ℂ) : (Fin r → ℂ) ≃ₗ[ℂ] P.cycles (Y.p w) := (Y.b w).trans (D.dual (Y.p w)).symm

abbrev cycles (P : Pair S) {x y : Schemes.Point S} (γ : Path x y) :=
  RationalHodge.chain P.space P.degree P.stable γ 1 γ.target

abbrev forms (P : Pair S) {x y : Schemes.Point S} (γ : Path x y) :=
  RationalHodge.fiber P γ 1 γ.target

theorem agrees {x y : Schemes.Point S} (γ : Path x y) (v : P.cycles x) :
    D.dual y (cycles P γ v) = parallel D.F (.mk γ) (D.dual x v) :=
  D.travel γ (RationalHodge.enters P.space P.degree P.stable γ 1 γ.target v).symm

theorem deck (v : Fin r → ℂ) :
    parallel D.F (.mk (project D Y a ha)) (Y.b z v) = Y.b z (M *ᵥ v) := by
  let γ := project D Y a ha
  let s : ∀ t, AlgebraicBundle.Dual D.M (γ t) := fun t => Y.b (a t) v
  have h : Along D.F γ s := by
    intro t
    obtain ⟨O,ho,hx,f,hf,hs⟩ := Y.flat (a t) (ha t) v
    exact ⟨O,ho,hx,f,hf,a.continuous.continuousAt.eventually hs⟩
  have h₀ : HEq (s 0) (Y.b z v) := by
    change HEq (Y.b (a 0) v) _
    rw [a.source]
  have h₁ : HEq (s 1) (Y.b z (M *ᵥ v)) := by
    change HEq (Y.b (a 1) v) _
    rw [a.target]
    exact Y.shift z (a.source ▸ ha 0) v
  exact eq_of_heq ((along_monodromy D.F γ s h h₀).symm.trans h₁)

theorem cycles_deck (v : Fin r → ℂ) :
    cycles P (project D Y a ha) (cycleFrame D Y z v) = cycleFrame D Y z (M *ᵥ v) := by
  apply (D.dual (Y.p z)).injective
  rw [agrees D]
  simp only [cycleFrame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact deck D Y a ha v

end SharpPeriods.RelativeBetti.Monodromy
