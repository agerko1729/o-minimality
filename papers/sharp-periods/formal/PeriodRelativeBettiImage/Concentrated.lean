module

public import PeriodRelativeBettiImage.Quasi
public import PeriodRelativeBettiImage.Exact

@[expose] public section

/-!
# Recognizing a resolution on a neighborhood
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem short_zero (S : Kronecker.Short ℂ) (h : ∀ a : S.X₂, S.g a = 0 → a ∈ S.f.hom.range) :
    IsZero S.homology := by
  have hz (x : S.homology) : x = 0 := by
    obtain ⟨a,rfl⟩ := Kronecker.onto S x
    exact (Kronecker.cls_zero S a).mpr (h a.val a.2)
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem positive_quasi {K L : CochainComplex Mod ℕ} (f : K ⟶ L) (n : ℕ)
    (hk : IsZero (K.X (n+1)))
    (hl : ∀ v, L.d (n+1) (n+2) v = 0 → v ∈ (L.d n (n+1)).hom.range) :
    QuasiIsoAt f (n+1) := by
  rw [quasiIsoAt_iff' f n (n+1) (n+2) (sh.prev_eq' rfl) (sh.next_eq' rfl),ShortComplex.quasiIso_iff]
  have h : IsZero (K.sc' n (n+1) (n+2)).homology := by
    refine short_zero _ fun v _ => ?_
    have : v = 0 := (ModuleCat.subsingleton_of_isZero hk).elim _ _
    rw [this]
    exact Submodule.zero_mem _
  exact h.isIso (short_zero (L.sc' n (n+1) (n+2)) hl) _

theorem zero_quasi {K L : CochainComplex Mod ℕ} (f : K ⟶ L) (hk : IsZero (K.X 1))
    (hi : Function.Injective (f.f 0)) (hs : ∀ v, L.d 0 1 v = 0 → ∃ a, f.f 0 a = v) :
    QuasiIsoAt f 0 := by
  rw [quasiIsoAt_iff' f 0 0 1 (sh.prev_eq_self' _ (by simp)) (sh.next_eq' rfl)]
  apply short_bijective
  · change ∀ a, K.d 0 1 a = 0 → f.f 0 a ∈ (L.d 0 0).hom.range → a ∈ (K.d 0 0).hom.range
    rintro a _ ⟨b,hb⟩
    rw [L.shape 0 0 (by simp)] at hb
    have he : a = 0 := hi (hb.symm.trans (map_zero _).symm)
    rw [he]
    exact Submodule.zero_mem _
  · intro b hb
    obtain ⟨a,ha⟩ := hs b hb
    exact ⟨a,(ModuleCat.subsingleton_of_isZero hk).elim _ _,ha⟩

end SharpPeriods.RelativeBetti.Image
