module

public import PeriodKashiwaraDisc
public import PeriodKashiwaraNumbers.Theorem

@[expose] public section

/-!
# Upper semicontinuity and symmetry force constant Hodge numbers
-/

noncomputable section

namespace SharpPeriods.KashiwaraRank

open Set Function Filter AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm



section
variable {I E : Type} [AddCommGroup E] [Module ℂ E] (f : Filter I)
  (V : ℤ → Submodule ℂ E) (W : Fin (l+1) → Submodule ℂ E)
  (B : I → ℤ → Submodule ℂ E) (U : I → Fin (l+1) → Submodule ℂ E) (u : Fin l → ℤ)

theorem rigidity (w : W 0=⊥) (v : ∀ i : Fin l,Balanced V (W i.castSucc) (W i.succ) (u i))
    (t : ∀ᶠ z in f,∀ i : Fin l,Balanced (B z) (U z i.castSucc) (U z i.succ) (u i))
    (fixed : ∀ i,∀ᶠ z in f,dim (U z i)=dim (W i))
    (bounded : ∀ i p,∀ᶠ z in f,dim (B z p ⊓ U z i) ≤ dim (V p ⊓ W i))
    (j : Fin (l+1)) : ∀ p,∀ᶠ z in f,dim (B z p ⊓ U z j)=dim (V p ⊓ W j) := by
  induction j using Fin.induction with
  | zero =>
    intro p
    filter_upwards [bounded 0 p] with z a
    exact le_antisymm a (by rw [w,inf_bot_eq];simp [dim])
  | succ i ih =>
    intro p
    let q := u i+1-p
    filter_upwards [t,fixed i.succ,fixed i.castSucc,ih p,ih q,bounded i.succ p,bounded i.succ q]
      with z ht h₁ h₂ h₃ h₄ a b
    have r := v i p
    have s := ht i p
    dsimp only [jump,q] at *
    omega

variable {A : Type} [AddCommGroup A] [Module ℂ A] (F : ℤ → Submodule ℂ E) (L M : Submodule ℂ E)
  (φ : E ≃ₗ[ℂ] A)

theorem transport (a : ℤ) :
    Balanced (fun i => (F i).map φ.toLinearMap) (L.map φ.toLinearMap) (M.map φ.toLinearMap) a ↔ Balanced F L M a := by
  have t (U : Submodule ℂ E) : dim (U.map φ.toLinearMap)=dim U := congrArg Int.ofNat (φ.finrank_map_eq U)
  have q (U V : Submodule ℂ E) : dim (U.map φ.toLinearMap ⊓ V.map φ.toLinearMap)=dim (U ⊓ V) := by
    rw [← Submodule.map_inf φ.toLinearMap φ.injective,t]
  simp only [KashiwaraNumbers.Balanced,jump,q,t]
end


end SharpPeriods.KashiwaraRank
