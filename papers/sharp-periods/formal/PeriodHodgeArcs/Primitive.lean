module

public import PeriodHodgeArcs.Germ

@[expose] public section

/-!
# A single primitive element separates all sheets away from finitely many parameters
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)

def changeBasis (a : R) (z : ℂ) : Matrix (Fin T.m) (Fin T.m) ℂ :=
  fun j i => vector T γ (a^i.val) z j

theorem vandermonde (a : R) {z : ℂ} (hz : γ z ∈ principal T.H) (x : Fin T.m → Pt R)
    (hx : ∀ i,coords t (x i) = γ z) :
    T.mat x * changeBasis T γ a z = Matrix.vandermonde (fun i => x i a) := by
  ext i j
  change (∑ k,x i (T.b k) * vector T γ (a^j.val) z k) = (x i a)^j.val
  rw [← map_pow,← T.represents (fun x => x (a^j.val)) hz _ (hx i)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem separates {z : ℂ} (hz : γ z ∈ principal T.H) : ∃ a : R,(changeBasis T γ a z).det ≠ 0 := by
  let e := T.enum hz
  let x := fun i => (e i).val
  obtain ⟨u,hu⟩ := (T.solve _ hz).2 (fun y => ((e.symm y).val : ℂ))
  let a := ∑ j,u j • T.b j
  have he (i) : x i a = (i.val : ℂ) := by
    unfold a
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    simpa only [Equiv.symm_apply_apply] using congrFun hu (e i)
  have hi : Injective (fun i => x i a) := fun i j h =>
    Fin.ext (Nat.cast_injective ((he i).symm.trans (h.trans (he j))))
  have hp := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  rw [← vandermonde T γ a hz x (fun i => (e i).prop),Matrix.det_mul] at hp
  exact ⟨a,right_ne_zero_of_mul hp⟩

theorem det_sphere {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (u : ∀ i j,Sphere (fun z => M z i j)) :
    Sphere (fun z => (M z).det) :=
  ⟨fun z => HodgeCoordinates.determinant (fun i j => (u i j).1 z),
    HodgeCoordinates.determinant (M:=fun z => M z⁻¹) (fun i j => (u i j).2)⟩

theorem primitive (h : Curve T γ) : ∃ a : R,∀ᶠ z in cofinite,(changeBasis T γ a z).det ≠ 0 := by
  obtain ⟨z,hz,hc⟩ := h.center
  obtain ⟨a,ha⟩ := separates T γ hz
  have hs : Sphere (fun z => (changeBasis T γ a z).det) := det_sphere fun i j => h.sphere _ _
  have u : ContinuousAt (changeBasis T γ a) z :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hc _ _
  exact ⟨a,away hs (continuous_id.matrix_det.continuousAt.comp u) ha⟩

end SharpPeriods.HodgeArcs
