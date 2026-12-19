module

public import PeriodAffineSphere.Cover

@[expose] public section

/-!
# The maps from the ambient algebra to all regions are quotient maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes CategoryTheory

namespace Single

variable {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R}
  (A : Regions (fullCover R) (cut I)) (i : Cech.Index 1)

def read := algebraMapOf (A i).into

theorem preserve : ideal I i ≤ RingHom.ker (read A i).toRingHom := by
  by_cases hi : relative i
  · rw [ideal,ite_eq_left hi]
    obtain ⟨v,hv⟩ := (A i).factors hi
    have he : read A i = (algebraMapOf v).comp (Ideal.Quotient.mkₐ ℂ I) := by
      apply spec_inj
      simp only [read,spec_comp,spec_recover]
      exact hv.symm
    intro x hx
    change read A i x = 0
    rw [he,AlgHom.comp_apply,show Ideal.Quotient.mkₐ ℂ I x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  rw [ideal,ite_eq_right hi]
  exact bot_le

def descent := Ideal.Quotient.liftₐ (ideal I i) (read A i) (preserve A i)

theorem descent_fac : (descent A i).comp (Ideal.Quotient.mkₐ ℂ (ideal I i)) = read A i := rfl

theorem back : ∃ w, w ≫ (A i).into = cut (ideal I i) := by
  apply (A i).universal _ _ (fun x _ => sectionAt R i x)
  intro hi
  have : ideal I i = I := ite_eq_left hi
  rw [this]
  exact ⟨𝟙 _,Category.id_comp _⟩

theorem closed : Function.Surjective (read A i) ∧ ideal I i = RingHom.ker (read A i).toRingHom := by
  obtain ⟨w,hw⟩ := back A i
  have he : (algebraMapOf w).comp (read A i) = Ideal.Quotient.mkₐ ℂ (ideal I i) := by
    apply spec_inj
    simpa only [read,spec_comp,spec_recover,cut] using hw
  have hg : (descent A i).comp (algebraMapOf w) = AlgHom.id ℂ _ := by
    apply spec_inj
    rw [spec_comp,spec_recover,spec_id]
    apply A.inject
    rw [Category.assoc,hw,Category.id_comp]
    change specMap (descent A i) ≫ specMap (Ideal.Quotient.mkₐ ℂ (ideal I i)) = _
    rw [← spec_comp,descent_fac,read,spec_recover]
  constructor
  · intro x
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (algebraMapOf w x)
    refine ⟨u,?_⟩
    change Ideal.Quotient.mkₐ ℂ (ideal I i) u = _ at hu
    rw [← descent_fac,AlgHom.comp_apply,hu,← AlgHom.comp_apply,hg,AlgHom.id_apply]
  refine le_antisymm (preserve A i) (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  change read A i x = 0 at hx
  change Ideal.Quotient.mkₐ ℂ (ideal I i) x = 0
  rw [← he,AlgHom.comp_apply,hx,map_zero]

end Single
end SharpPeriods.AlgSphere
