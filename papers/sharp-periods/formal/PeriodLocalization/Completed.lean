module

public import PeriodLocalization.Etale
public import PeriodDeRham.Completion

@[expose] public section

/-! # Change of scalars and completion along an extended ideal -/

noncomputable section
set_option autoImplicit false
open Function Set SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Localization

variable {A : Type} (B : Type) [CommRing A] [CommRing B] [Algebra A B]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] [Module B N]
    [IsScalarTower A B N] (I : Ideal A) (e : M ≃ₗ[A] N)

abbrev ideal := I.map (algebraMap A B)

theorem extended_order (r : ℕ) : (Adic.power (ideal B I) N r).restrictScalars A = Adic.power I N r := by
  unfold Adic.power ideal
  rw [← Ideal.map_pow,Ideal.smul_restrictScalars]
  rfl

theorem forward : Adic.Respects I (ideal B I) 0 e.toLinearMap.toAddMonoidHom := by
  intro r x hx
  change e x ∈ (Adic.power (ideal B I) N r).restrictScalars A
  rw [extended_order]
  exact Adic.linear I e.toLinearMap r hx

theorem reverse : Adic.Respects (ideal B I) I 0 e.symm.toLinearMap.toAddMonoidHom := by
  intro r x hx
  change x ∈ (Adic.power (ideal B I) N r).restrictScalars A at hx
  rw [extended_order] at hx
  exact Adic.linear I e.symm.toLinearMap r hx

def completion : AdicCompletion I M ≃+ AdicCompletion (ideal B I) N where
  toFun := (forward B I e).extend
  invFun := (reverse B I e).extend
  map_add' := (forward B I e).extend.map_add
  left_inv x := by
    refine Adic.ext fun r => ?_
    obtain ⟨u,hu⟩ := Adic.exists_lift I r x
    have h := (reverse B I e).lifting ((forward B I e).lifting hu)
    exact ⟨e.symm (e u),h,by rw [e.symm_apply_apply];exact hu⟩
  right_inv x := by
    refine Adic.ext fun r => ?_
    obtain ⟨u,hu⟩ := Adic.exists_lift (ideal B I) r x
    have h := (forward B I e).lifting ((reverse B I e).lifting hu)
    exact ⟨e (e.symm u),h,by rw [e.apply_symm_apply];exact hu⟩

theorem completion_lift {r : ℕ} {x : AdicCompletion I M} {u : M} (h : Adic.Lifts I r x u) :
    Adic.Lifts (ideal B I) r (completion B I e x) (e u) := (forward B I e).lifting h

end SharpPeriods.Localization


end

/-! # Localized completed de Rham sections and naturality -/

noncomputable section
set_option autoImplicit false
open Function Set SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Localization

variable {A : Type} (K B : Type) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (S : Submonoid A) [IsLocalization S B] (I : Ideal A) (n : ℕ)

abbrev place := LocalizedModule.mkLinearMap S (Omega K A n)

def finite : LocalizedModule S (Omega K A n) ≃ₗ[A] Omega K B n := by
  have := localized K A B n S
  exact IsLocalizedModule.linearEquiv S (place K S n) (linear K A B n)

theorem finite_place (x : Omega K A n) : finite K B S n (place K S n x) = pull (into K A B) n x := by
  have := localized K A B n S
  exact IsLocalizedModule.linearEquiv_apply S (place K S n) (linear K A B n) x

def complete : AdicCompletion I (LocalizedModule S (Omega K A n)) ≃+ Completed K (ideal B I) n :=
  completion B I (finite K B S n)

theorem complete_lift {r : ℕ} {x : AdicCompletion I (LocalizedModule S (Omega K A n))}
    {u : LocalizedModule S (Omega K A n)} (h : Adic.Lifts I r x u) :
    Adic.Lifts (ideal B I) r (complete K B S I n x) (finite K B S n u) := completion_lift _ _ _ h

variable {K B} {C : Type} [CommRing C] [Algebra K C] [Algebra A C] [IsScalarTower K A C]
    (f : B →ₐ[K] C) (hf : f.comp (into K A B) = into K A C)

include hf in
theorem along : ideal B I ≤ (ideal C I).comap f := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change (f.comp (into K A B)) x ∈ ideal C I
  rw [hf]
  exact Ideal.mem_map_of_mem _ hx

variable (T : Submonoid A) [IsLocalization T C]
    (g : LocalizedModule S (Omega K A n) →ₗ[A] LocalizedModule T (Omega K A n))
    (hg : ∀ u, g (place K S n u) = place K T n u)

include hf hg in
theorem finite_pull (x : LocalizedModule S (Omega K A n)) :
    pull f n (finite K B S n x) = finite K C T n (g x) := by
  obtain ⟨⟨u,s⟩,he⟩ := IsLocalizedModule.surj S (place K S n) x
  change (s:A) • x = place K S n u at he
  have hc : f (algebraMap A B s) = algebraMap A C s := DFunLike.congr_fun hf (s:A)
  have hu := (IsLocalization.map_units B s).map f
  apply hu.smul_left_cancel.mp
  rw [← pull_smul,hc,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,
    ← map_smul,← map_smul,← map_smul,he,hg,finite_place,finite_place,← pull_comp,hf]

end SharpPeriods.Localization
