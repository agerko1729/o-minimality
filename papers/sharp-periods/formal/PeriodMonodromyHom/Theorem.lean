module

public import PeriodMonodromyHom.Action

@[expose] public section

/-!
# Fixed-part rigidity for maps between graded-polarized mixed Hodge structures
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

open DeligneGeometry (Mixed)
open MixedSubobjects (ofMixed)
open SchmidCoordinates (Frame)
open Hodge (Vec)
variable {L : Set V} {K : Set U} (M : Mixed L) (N : Mixed K)
  (g : V ≃ₗ[ℂ] V) (h : U ≃ₗ[ℂ] U)
theorem rigid (u : IsNilpotent (g.toLinearMap-1)) (v : IsNilpotent (h.toLinearMap-1))
    (m : ∀k,Grade M g k) (n : ∀k,Grade N h k) (C : (V →ₗ[ℂ] U) → Prop)
    (q : ∀f,C f → M.Maps N f) (d : ∀f,C f → C (diff g h f)) {f} (a : C f) : Fixed g h f := by
  apply first g h (nil g h u v) d _ a
  intro w b e
  have t := q _ (d _ b)
  exact (fixed g h w).mp (zero t (fun k => lowers (q _ b) t e k (m k) (n k)))

def Claims := ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} (M : Mixed L) (N : Mixed K) (g : V ≃ₗ[ℂ] V) (h : U ≃ₗ[ℂ] U),
    IsNilpotent (g.toLinearMap-1) → IsNilpotent (h.toLinearMap-1) →
    (∀k,Grade M g k) → (∀k,Grade N h k) → ∀ (C : (V →ₗ[ℂ] U) → Prop),
    (∀f,C f → M.Maps N f) → (∀f,C f → C (diff g h f)) → ∀{f},C f → Fixed g h f

theorem verified : Claims := @rigid


end SharpPeriods.MonodromyHom
