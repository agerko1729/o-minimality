module

public import PeriodHodge.Transversality
public import PeriodHodge.Polarization

@[expose] public section

/-!
# Polarized complex Hodge filtrations on a curve
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r n : ℕ} {Q : Mat r}

/-- The decreasing filtration has been reindexed to start at zero.
`Q` is the flat Hermitian polarization, with its overall phase and
sign chosen so that the alternating form is positive. -/
structure Polarized (n : ℕ) (Q : Mat r) (P : ℕ → Mat r) : Prop where
  first : P 0 = 1
  last : P (n+1) = 0
  nested : ∀ i j, i ≤ j → j ≤ n+1 → P i * P j = P j
  orth : ∀ i ≤ n+1, Adjoint Q (P i) (P i)
  pos : (Q * layers n P parity).PosDef

/-- In a flat trivialization each step is locally the range of a
holomorphic projection. Deformation of its sections takes values
in the preceding step. The orthogonal projection itself need not
be holomorphic. -/
def Transverse (A P : ℂ → Mat r) (z : ℂ) : Prop :=
  ∃ R : ℂ → Mat r, AnalyticAt ℂ R z ∧ (∀ᶠ w in 𝓝 z, SameImage (P w) (R w)) ∧
    A z * (deriv R z * P z) = deriv R z * P z

/-- The conditions used on a complex polarized variation. Reality and
a choice of integral structure on individual pure pieces are unnecessary. -/
structure Pure (U : Set ℂ) (r n : ℕ) where
  isOpen : IsOpen U
  Q : Mat r
  unit : IsUnit Q
  herm : Q.IsHermitian
  P : ℕ → ℂ → Mat r
  polarized : ∀ z ∈ U, Polarized n Q (fun i => P i z)
  horizontal : ∀ z ∈ U, ∀ i ≤ n, Transverse (P i) (P (i+1)) z

namespace Pure

variable {U : Set ℂ} (F : Pure U r n) {z : ℂ}

private theorem transverse (hz : z ∈ U) (i : ℕ) (hi : i ≤ n+1) : Transverse (F.P (i-1)) (F.P i) z := by
  cases i with
  | zero =>
    have h : ∀ᶠ w in 𝓝 z, F.P 0 w = 1 :=
      Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun x hx => (F.polarized x hx).first)
    refine ⟨fun _ => 1, analyticAt_const, ?_, ?_⟩
    · filter_upwards [h] with w hw
      simp [SameImage, hw]
    · simp [h.self_of_nhds]
  | succ i =>
    simpa only [Nat.succ_sub_one] using F.horizontal z hz i (Nat.le_of_succ_le_succ hi)

theorem smooth (hz : z ∈ U) (i : ℕ) (hi : i ≤ n+1) : Smooth (F.P i) z := by
  obtain ⟨R, hr, he, _⟩ := F.transverse hz i hi
  apply smooth_orthogonal F.unit ((hr.restrictScalars (𝕜 := ℝ)).contDiffAt)
  filter_upwards [F.isOpen.mem_nhds hz, he] with w hw h
  exact ⟨(F.polarized w hw).orth i hi, h⟩

/-- All differential conditions on the orthogonal flag follow from
local holomorphicity and transversality on the subbundles. -/
def flag : Flag U r n where
  isOpen := F.isOpen
  Q := F.Q
  unit := F.unit
  herm := F.herm
  P := F.P
  first z h := (F.polarized z h).first
  last z h := (F.polarized z h).last
  smooth _ h := F.smooth h
  nested z h := (F.polarized z h).nested
  orth z h := (F.polarized z h).orth
  hol z h i hi := by
    obtain ⟨R, hr, he, _⟩ := F.transverse h i hi
    exact holomorphic_image (F.smooth h i hi) hr.differentiableAt he
  trans z h i hi := by
    obtain ⟨R, hr, he, ht⟩ := F.horizontal z h i hi
    exact transverse_image (F.smooth h (i+1) (by omega)) hr.differentiableAt he
      ((F.polarized z h).nested i (i+1) (by omega) (by omega)) ht
  pos z h := (F.polarized z h).pos

end Pure

end SharpPeriods.Hodge
