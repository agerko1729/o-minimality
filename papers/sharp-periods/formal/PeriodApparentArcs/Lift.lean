module

public import PeriodApparentArcs.Line

@[expose] public section

/-!
# Lifting analytic arcs to a principal open
-/

namespace SharpPeriods.ApparentArcs

open Set Function Filter ApparentDivisor ApparentMeromorphic RationalEtale

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  (q : A) [IsLocalization.Away q B]

def lift (x : Pt A) (hx : x q ≠ 0) : Pt B :=
  IsLocalization.Away.liftAlgHom q (isUnit_iff_ne_zero.mpr hx)

def down (y : Pt B) : Pt A := y.comp (IsScalarTower.toAlgHom ℂ A B)

include q in
theorem down_injective : Injective (down (A := A) (B := B)) :=
  fun _ _ he => IsLocalization.algHom_ext (Submonoid.powers q) he

theorem down_lift (x : Pt A) (hx : x q ≠ 0) : down (lift (B := B) q x hx) = x :=
  AlgHom.ext (fun a => IsLocalization.Away.lift_eq q (isUnit_iff_ne_zero.mpr hx) a)

theorem exists_lift {w : ℂ → Pt A} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), w z q ≠ 0) :
    ∃ y : ℂ → Pt B, down ∘ y =ᶠ[𝓝[≠] (0 : ℂ)] w := by
  obtain ⟨z,hz⟩ := h.exists
  let y := fun b => if hb : w b q ≠ 0 then lift (B := B) q (w b) hb else lift q (w z) hz
  refine ⟨y,h.mono fun b hb => ?_⟩
  rw [comp_apply,show y b = _ from dite_eq_left hb,down_lift]

include q in
theorem lift_analytic {y : ℂ → Pt B} {w : ℂ → Pt A} {z : ℂ} (hy : down ∘ y =ᶠ[𝓝 z] w)
    (hw : Analytic w z) : Analytic y z := by
  have he (a : A) : AnalyticAt ℂ (fun u => y u (algebraMap A B a)) z :=
    (hw a).congr (hy.symm.fun_comp (fun f => f a))
  have hq (u : ℂ) : y u (algebraMap A B q) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit q).map (y u)).ne_zero
  intro b
  obtain ⟨l,a,ha⟩ := IsLocalization.Away.surj q b
  apply ((he a).fun_div ((he q).fun_pow l) (pow_ne_zero l (hq z))).congr
  refine .of_forall fun u => ?_
  rw [div_eq_iff (pow_ne_zero _ (hq u)),← map_pow,← map_mul,ha]

include h q in
theorem lift_moves [Algebra.FormallyEtale A B] {y : ℂ → Pt B} {w : ℂ → Pt A} {z : ℂ} (hy : down ∘ y =ᶠ[𝓝 z] w)
    (hw : Analytic w z) {D : Derivation ℂ A A} (hd : Moves w z D) : Moves y z (ApparentLattice.prolong A B D) := by
  apply moves (AlgebraicBundle.Fields.transported (L := B) h) _ _ _ (lift_analytic q hy hw)
  intro i
  rw [comp_apply,ApparentLattice.prolong_eq,show y z (algebraMap A B (D (t i))) = w z (D (t i)) from congrArg (fun f : Pt A => f (D (t i))) hy.eq_of_nhds]
  exact (hd (t i)).congr_of_eventuallyEq (hy.fun_comp fun f => f (t i))

end
end SharpPeriods.ApparentArcs
