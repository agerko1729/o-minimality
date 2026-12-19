module

public import PeriodNearby.Integral
public import PeriodNearby.Ramification
public import PeriodGeometry.MatrixLattice

@[expose] public section

/-!
# Descending finite generation even across an infinite extension of valuation rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule IsDiscreteValuationRing

variable {R S K L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [Field L] [Algebra S L]
  [IsFractionRing S L] [IsDiscreteValuationRing S] [Algebra R S] [Algebra R L] [IsScalarTower R S L]
  (g : K →ₐ[R] L) {t : R} {w : S} (ht : Irreducible t) (hw : Irreducible w)
  {r : ℕ}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S] in
theorem nonunit_image {e : ℕ} (he : 0 < e) {u : Sˣ}
    (hu : algebraMap R S t = (u:S)*w^e) (hw : ¬ IsUnit w) : ¬ IsUnit (algebraMap R S t) := by
  rw [hu]
  intro h
  exact hw (isUnit_of_dvd_unit ((dvd_pow_self _ (Nat.ne_of_gt he)).trans (dvd_mul_left _ _)) h)

include hw in
omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra R L] [IsScalarTower R S L] in
theorem clears {e : ℕ} (he : 0 < e) {u : Sˣ}
    (hu : algebraMap R S t = (u:S)*w^e) {P : Submodule S (Row L r)} (hp : P.FG) :
    ∃ k : ℕ, ∀ x ∈ P, (algebraMap R S t)^k • x ∈ cleared S (1:L) := by
  have hf : span L (cleared (r := r) S (1:L) : Set (Row L r)) = ⊤ := by
    apply top_unique
    have hi : standards L r ⊆ (cleared (r := r) S (1:L) : Set (Row L r)) := by
      rw [← span_standards]; exact subset_span
    refine le_trans ?_ (span_mono hi)
    rw [span_standards]
    exact fun x _ i => ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := Lattice.integral_fg _ hw hf hp
  refine ⟨k,fun x hx => ?_⟩
  rw [hu,mul_pow,← pow_mul,mul_smul]
  exact Submodule.smul_mem _ _ (increase (hk x hx) (Nat.le_mul_of_pos_left k he))

include ht hw in
theorem bounded {e : ℕ} (he : 0 < e) {u : Sˣ} (hu : algebraMap R S t = (u:S)*w^e)
    {W : Submodule R (Row K r)} {P : Submodule S (Row L r)} (hp : P.FG)
    (h : ∀ x ∈ W, (fun i => g (x i)) ∈ P) : W.FG := by
  obtain ⟨k,hk⟩ := clears hw he hu hp
  have hn : algebraMap R K (t^k) ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero _ ht.ne_zero)
  refine fg_of_cleared hn (fun x hx i => ?_)
  apply (integral_iff g ht (nonunit_image he hu hw.not_isUnit) _).mp
  rw [map_mul,g.commutes,IsScalarTower.algebraMap_apply R S L,map_pow]
  have hb := hk _ (h x hx) i
  simpa only [one_mul,Pi.smul_apply,Algebra.smul_def] using hb

end SharpPeriods.Nearby
