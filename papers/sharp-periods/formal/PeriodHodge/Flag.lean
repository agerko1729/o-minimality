module

public import PeriodHodge.Layers

@[expose] public section

/-!
# Orthogonal projections of the Hodge filtration
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r n : ℕ} {U : Set ℂ} {z : ℂ}

theorem Adjoint.unique {H A B C : Mat r} (h : Adjoint H A B) (k : Adjoint H A C)
    (hu : IsUnit H) : B = C := hu.mul_left_cancel (h.symm.trans k)

theorem Adjoint.differentiate {Q : Mat r} {X : ℂ → Mat r} (hx : Smooth X z)
    (he : ∀ᶠ w in 𝓝 z, Adjoint Q (X w) (X w)) : Adjoint Q (dz X z) (db X z) := by
  have h := w_congr I (show (fun w => (X w)ᴴ * Q) =ᶠ[𝓝 z] fun w => Q * X w from he)
  have hq : Smooth (fun _ : ℂ => Q) z := contDiffAt_const
  rw [w_mul _ hx.star.diff hq.diff, w_mul _ hq.diff hx.diff, w_const, mul_zero, zero_mul, zero_add,
    add_zero, w_star I hx, Complex.star_def, conj_I] at h
  exact h

def parity (k : ℕ) : ℝ := (-1)^k

def index (k : ℕ) : ℝ := k

/-- The flat frame, a constant polarization and the orthogonal
projections onto the filtration steps. The two differential conditions
are holomorphicity and Griffiths transversality on their ranges. -/
structure Flag (U : Set ℂ) (r n : ℕ) where
  isOpen : IsOpen U
  Q : Mat r
  unit : IsUnit Q
  herm : Q.IsHermitian
  P : ℕ → ℂ → Mat r
  first : ∀ z ∈ U, P 0 z = 1
  last : ∀ z ∈ U, P (n+1) z = 0
  smooth : ∀ z ∈ U, ∀ i ≤ n+1, Smooth (P i) z
  nested : ∀ z ∈ U, ∀ i j, i ≤ j → j ≤ n+1 → P i z * P j z = P j z
  orth : ∀ z ∈ U, ∀ i ≤ n+1, Adjoint Q (P i z) (P i z)
  hol : ∀ z ∈ U, ∀ i ≤ n+1, db (P i) z * P i z = 0
  trans : ∀ z ∈ U, ∀ i ≤ n, P i z * (dz (P (i+1)) z * P (i+1) z) = dz (P (i+1)) z * P (i+1) z
  pos : ∀ z ∈ U, (Q * layers n (fun i => P i z) parity).PosDef

namespace Flag

variable (F : Flag U r n) (hz : z ∈ U) {i j : ℕ}

def operator (a : ℕ → ℝ) (x : ℂ) := layers n (fun k => F.P k x) a

abbrev G := F.operator index

abbrev J := F.operator parity

def H (x : ℂ) := F.Q * F.J x

include hz

theorem reverse (hij : i ≤ j) (hj : j ≤ n+1) : F.P j z * F.P i z = F.P j z := by
  have h := (F.orth z hz i (hij.trans hj)).mul (F.orth z hz j hj)
  rw [F.nested z hz i j hij hj] at h
  exact h.unique (F.orth z hz j hj) F.unit

theorem commute (hi : i ≤ n+1) (hj : j ≤ n+1) : F.P i z * F.P j z = F.P j z * F.P i z := by
  rcases le_total i j with h | h
  · rw [F.nested z hz i j h hj, F.reverse hz h hj]
  · rw [F.nested z hz j i h hi, F.reverse hz h hi]

theorem adjoint (hi : i ≤ n+1) : Adjoint F.Q (dz (F.P i) z) (db (F.P i) z) :=
  Adjoint.differentiate (F.smooth z hz i hi)
    (Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun w hw => F.orth w hw i hi))

private theorem diff_nested (hij : i ≤ j) (hj : j ≤ n+1) :
    F.P i z * dz (F.P j) z + dz (F.P i) z * F.P j z = dz (F.P j) z := by
  have e : (fun w => F.P i w * F.P j w) =ᶠ[𝓝 z] F.P j :=
    Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun w hw => F.nested w hw i j hij hj)
  have h := w_congr (-I) e
  rw [w_mul _ (F.smooth z hz _ (hij.trans hj)).diff (F.smooth z hz _ hj).diff] at h
  exact h

theorem off_diagonal (hi : i ≤ n+1) : F.P i z * dz (F.P i) z = 0 := by
  have h := ((F.adjoint hz hi).flip F.herm).mul (F.orth z hz i hi)
  rw [F.hol z hz i hi] at h
  exact h.unique (by simp [Adjoint]) F.unit

theorem source (hi : i ≤ n+1) : dz (F.P i) z * F.P i z = dz (F.P i) z := by
  have h := F.diff_nested hz le_rfl hi
  rwa [F.off_diagonal hz hi, zero_add] at h

theorem target (hi : i ≤ n) : F.P i z * dz (F.P (i+1)) z = dz (F.P (i+1)) z := by
  have h := F.trans z hz i hi
  rwa [F.source hz (Nat.succ_le_succ hi)] at h

theorem deeper (hi : i ≤ n) : dz (F.P i) z * F.P (i+1) z = 0 := by
  have h := F.diff_nested hz (Nat.le_succ i) (Nat.succ_le_succ hi)
  rwa [F.target hz hi, add_eq_left] at h

end Flag

end SharpPeriods.Hodge
