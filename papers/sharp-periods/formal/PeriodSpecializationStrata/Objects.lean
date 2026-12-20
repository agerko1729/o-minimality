module

public import PeriodSpecializationCategory.Theorem
public import PeriodSpecializationStrata.Family

@[expose] public section

/-!
# Generic restriction of singular objects followed by localization
-/

namespace SharpPeriods.SpecializationStrata

open Function

set_option autoImplicit false

noncomputable section

/-!
## Ordinary generic locus simultaneously for a finite family of objects
-/

section Basis

open SpecializationModules SpecializationEtale SpecializationFree SpecializationCategory

variable {A : Type} [CommRing A] [Algebra ℂ A] {ι : Type}

/-- Every member on a framed integral chart is generically free. -/
def FreeLocus (D : SpecializationCategory.Family) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] [IsDomain B] (k : ℕ)
    (_ : Frame ℂ B (Fin k)) (P : Differential B), Member D P → ∃ a : B, a ≠ 0 ∧ BasisOn a P.sections

def Holonomic (D : SpecializationCategory.Family) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] [IsDomain B] (k : ℕ)
    (F : Frame ℂ B (Fin k)) (P : Differential B), Member D P → SpecializationHolonomic.Holonomic F P

theorem Holonomic.free {D : SpecializationCategory.Family} (h : Holonomic D) : FreeLocus D :=
  fun k F P hp => SpecializationHolonomic.free_on F P (h k F P hp)

theorem enlarge (P : Differential A) {a b : A} (ha : BasisOn a P.sections) (h : a ∣ b) :
    BasisOn b P.sections := by
  obtain ⟨c,rfl⟩ := h
  obtain ⟨r,v,hi,he⟩ := ha
  refine ⟨r,v,hi,fun x => ?_⟩
  obtain ⟨j,hj⟩ := he x
  refine ⟨j,?_⟩
  rw [mul_pow,mul_comm,mul_smul]
  exact (Submodule.span A (Set.range v)).smul_mem (c^j) hj

theorem simultaneous [IsDomain A] [Finite ι] (P : ι → Differential A)
    (h : ∀ i, ∃ a : A, a ≠ 0 ∧ BasisOn a (P i).sections) :
    ∃ a : A, a ≠ 0 ∧ ∀ i, BasisOn a (P i).sections := by
  classical
  let _ := Fintype.ofFinite ι
  choose a ha he using h
  refine ⟨∏ i, a i,Finset.prod_ne_zero_iff.mpr (fun i _ => ha i),fun i => ?_⟩
  exact enlarge (P i) (he i) (Finset.dvd_prod_of_mem a (Finset.mem_univ i))

end Basis

/-!
## Generic restriction of singular objects followed by localization
-/

section Module

open SpecializationEtale SpecializationBoundary SpecializationFree SpecializationCategory SpecializationModules

variable {A : Type} [CommRing A] [Algebra ℂ A] (D : SpecializationCategory.Family)
  {ι : Type} (P : ι → Differential A)

/-- Each actual tensor pullback is represented by a finite free object. -/
def Ordinary : Rule A := fun {B} _ _ f => ∀ i, ∃ Q : Differential B,
  Member D Q ∧ Pullback f (P i) Q ∧ ∃ r, Nonempty (Module.Basis (Fin r) B Q.sections)

variable {D P} (H : SpecializationCategory.Operations D) (h : FreeLocus D) [Algebra.Smooth ℂ A]
  {k : ℕ} (F : Frame ℂ A (Fin k)) (hp : ∀ i, Stratum D (P i))

include H F hp in
theorem pull_family (W : Piece A) (i : ι) :
    ∃ Q, Member D Q ∧ Pullback W.map (P i) Q := by
  obtain ⟨S,hs,⟨g⟩⟩ := (hp i).realized H
  obtain ⟨Q,hq,hb⟩ := H.pullback hs F W.map
  exact ⟨Q,hq,by simpa only [AlgHom.comp_id] using g.pullback.comp hb⟩

include H h F hp in
theorem ordinary [Finite ι] : Generic (Ordinary D P) := by
  intro W
  choose Q hq hb using pull_family H F hp W
  obtain ⟨a,ha,he⟩ := simultaneous Q (fun i => h W.dimension W.frame _ (hq i))
  have : Algebra.Etale W.B (Open a) := Algebra.Etale.of_isLocalizationAway a
  have : Algebra.Smooth ℂ (Open a) := Algebra.Smooth.comp ℂ W.B _
  refine ⟨a,ha,fun i => ?_⟩
  obtain ⟨T,ht,hq'⟩ := H.pullback (hq i) W.frame (into a)
  exact ⟨T,ht,(hb i).comp hq',SpecializationHolonomic.localized _ (he i) T hq'⟩

include H h F hp in
theorem decompose [Finite ι] (I : Ideal A) (f : A) :
    Nonempty (SpecializationStrata.Family (Ordinary D P) (region I f)) :=
  families (ordinary H h F hp) I f

end Module

end
end SharpPeriods.SpecializationStrata
