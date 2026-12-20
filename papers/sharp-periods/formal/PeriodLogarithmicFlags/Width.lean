module

public import PeriodLogarithmicFlags.Adapted
public import PeriodTateVariation

@[expose] public section

/-!
# Griffiths transversality for flags supported in two consecutive steps
-/

noncomputable section

namespace SharpPeriods.LogarithmicFlags

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}



variable (D : Image P) (F : ℤ → HodgeWeights.Flag P)

def Narrow := ∀ p,(∀ x,F p x=⊤) ∨ (∀ x,F (p+1) x=⊥)

theorem transverse (h : Narrow F) (p : ℤ) : HodgeFlags.Transverse D (F (p+1)) (F p) := by
  intro L k q z hq hl v _ hv w
  rcases h p with a | a
  · rw [a];exact Submodule.mem_top
  have he : v=ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hv,hq.continuous.eventually (L.opened.eventually_mem hl)] with y h₁ h₂
    rw [a,HodgeBundles.Flat.equiv _ _ h₂,Submodule.mem_bot] at h₁
    exact (D.identify.coframe (L.basis _ h₂)).map_eq_zero_iff.mp h₁
  rw [he.fderiv_eq]
  simp

open AdmissibleBetti (Filtration Weights)
variable {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
  (w : Weights W c) (b : TateVariation.Bounded w) (a : ℕ → ℤ) (u : TateVariation.Cuts W F a)
  (A : Frame P m n) {d : ℤ} (R : PerversePeriods.Realization P d)

theorem tate (h : Adapted A (TateVariation.system w b F a u)) (v : Narrow F) :
    MixedFlags.Accepted (TateVariation.system w b F a u) R ∧
    BoundaryMixed.Both (TateVariation.system w b F a u) R := by
  have k := (TateVariation.accepted w b F a u R).mpr
    ⟨fun p => u.decreasing (le_add_of_nonneg_right zero_le_one : p ≤ p+1),h.filtered R,transverse R.image F v⟩
  exact ⟨k,fun _ g hg => ⟨h.arcs R k _ g hg,TateVariation.all w b F a u g hg⟩⟩


end SharpPeriods.LogarithmicFlags
