module

public import PeriodKoszul.Localization

@[expose] public section

/-!
# Functoriality of restriction and change of coefficients on principal opens
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

namespace Away
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem restrict_fraction {r s t : R} (h : r ∣ s) (he : s = t*r) (k : ℕ) (v : M) :
    restrict M h (fraction M r k v) = fraction M s k (t^k • v) := by
  apply inject M s k
  dsimp only
  rw [clear,map_smul,show s^k = t^k*r^k by rw [he,mul_pow],mul_smul,← map_smul,clear,restrict_unit]

theorem restrict_refl (r : R) (x : Loc r M) : restrict M (dvd_refl r) x = x := by
  obtain ⟨k,v,rfl⟩ := represent r x
  rw [restrict_fraction _ (one_mul r).symm,one_pow,one_smul]

theorem restrict_comp {r s t : R} (h : r ∣ s) (g : s ∣ t) (x : Loc r M) :
    restrict M g (restrict M h x) = restrict M (h.trans g) x := by
  obtain ⟨k,v,rfl⟩ := represent r x
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have he : t = (b*a)*r := by rw [hb,ha]; ac_rfl
  rw [restrict_fraction _ (ha.trans (mul_comm _ _)),
    restrict_fraction _ (hb.trans (mul_comm _ _)),restrict_fraction _ he,mul_pow,mul_smul]

def send (r : R) (f : M →ₗ[R] N) : Loc r M →ₗ[R] Loc r N :=
  IsLocalizedModule.map (Submonoid.powers r) (unit M r) (unit N r) f

theorem send_unit (r : R) (f : M →ₗ[R] N) (v : M) :
    send r f (unit M r v) = unit N r (f v) := IsLocalizedModule.map_apply _ _ _ _ _

theorem send_fraction (r : R) (f : M →ₗ[R] N) (k : ℕ) (v : M) :
    send r f (fraction M r k v) = fraction N r k (f v) := by
  apply inject N r k
  dsimp only
  rw [← map_smul,clear,send_unit,clear]

theorem send_restrict {r s : R} (h : r ∣ s) (f : M →ₗ[R] N) (x : Loc r M) :
    send s f (restrict M h x) = restrict N h (send r f x) := by
  obtain ⟨k,v,rfl⟩ := represent r x
  have he : s = h.choose*r := h.choose_spec.trans (mul_comm _ _)
  rw [restrict_fraction h he,send_fraction,send_fraction,restrict_fraction h he,map_smul]

theorem send_surj (r : R) (f : M →ₗ[R] N) (h : Function.Surjective f) :
    Function.Surjective (send r f) := by
  intro x
  obtain ⟨k,v,rfl⟩ := represent r x
  obtain ⟨w,rfl⟩ := h v
  exact ⟨_,send_fraction r f k w⟩

end Away

end SharpPeriods.Koszul
