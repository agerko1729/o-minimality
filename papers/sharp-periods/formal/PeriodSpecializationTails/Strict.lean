module

public import PeriodSpecializationTails.Filtration

@[expose] public section

/-!
# Uniform arithmetic strictness of the weight filtration
-/

namespace SharpPeriods.SpecializationTails

open Function SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Two ascending chains of leading kernels
-/

section vKernel

namespace Pair

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)

def low (B : Submodule R M) (j : ℤ) := B ⊓ (P.V B (j-1)).comap (P.shift j)

variable {B : Submodule R M} (h : Set.MapsTo P.E B B)
include h

theorem rising : Monotone (fun j : ℕ => P.low B j) := by
  apply monotone_nat_of_le_succ
  rintro j v ⟨hv,he⟩
  refine ⟨hv,?_⟩
  change (P.X^(j+1)) v ∈ P.V B (↑(j+1)-1)
  rw [pow_succ',show ((j+1:ℕ):ℤ)-1 = (j:ℤ)-1+1 by omega]
  exact P.higher h _ he

theorem falling : Monotone (fun j : ℕ => P.low B (-(j:ℤ))) := by
  apply monotone_nat_of_le_succ
  rintro j v ⟨hv,he⟩
  refine ⟨hv,?_⟩
  change P.shift (-(↑(j+1):ℤ)) v ∈ P.V B (-↑(j+1)-1)
  change P.shift (-(j:ℤ)) v ∈ P.V B (-↑j-1) at he
  rw [down] at he
  rw [down,pow_succ',show -((j+1:ℕ):ℤ)-1 = -(j:ℤ)-1-1 by omega]
  exact P.lower' h _ he

omit h in
theorem stable {t : Set (Module.End R M)} (ht : P.Free t) (hb : Stable (P.base t) B) (j : ℤ) :
    Stable (P.base t) (P.low B j) := by
  rintro f hf v ⟨hv,he⟩
  refine ⟨hb f hf v hv,?_⟩
  change P.shift j (f v) ∈ P.V B (j-1)
  have hp := P.fixed ht hb _ f hf _ he
  rcases hf with rfl | hh
  · have h' := (P.V B (j-1)).sub_mem hp ((P.V B (j-1)).toAddSubgroup.zsmul_mem he j)
    rwa [weight,add_sub_cancel_right] at h'
  · exact (DFunLike.congr_fun (P.move ht hh j).eq v) ▸ hp

end Pair

end vKernel

/-!
## Uniform arithmetic strictness of the weight filtration
-/

section vPure

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  {B : Submodule R M} {t : Set (Module.End R M)} (ht : P.Free t) (hb : Stable (P.base t) B)
  (hg : Noetherian (P.base t) B)
include ht hb hg

theorem bounded : ∃ i j : ℕ, (∀ k : ℕ, P.low B k ≤ P.low B i) ∧
    (∀ k : ℕ, P.low B (-↑k) ≤ P.low B (-↑j)) := by
  obtain ⟨i,hi⟩ := hg.stops _ (P.rising (P.acts hb)) (fun _ => inf_le_left) (fun _ => P.stable ht hb _)
  obtain ⟨j,hj⟩ := hg.stops _ (P.falling (P.acts hb)) (fun _ => inf_le_left) (fun _ => P.stable ht hb _)
  exact ⟨i,j,hi,hj⟩

theorem uniform : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ k : ℤ, primeFree (P.low B k) B p := by
  have h₁ := hg.uniform hb _ (P.rising (P.acts hb)) (fun _ => inf_le_left) (fun _ => P.stable ht hb _)
  have h₂ := hg.uniform hb _ (P.falling (P.acts hb)) (fun _ => inf_le_left) (fun _ => P.stable ht hb _)
  exact (h₁.and h₂).mono fun p hz hp k => match k with
    | .ofNat i => hz.1 hp i
    | .negSucc i => hz.2 hp (i+1)

omit ht hb hg in
theorem torsion {p : ℕ} {k : ℤ} (h : primeFree (P.low B k) B p) :
    primeFree (P.V B (k-1)) (P.V B k) p := by
  intro v hv he
  rw [P.step B k] at hv
  obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  have hs : p • y ∈ P.low B k := by
    refine ⟨B.toAddSubgroup.nsmul_mem hy p,?_⟩
    change P.shift k (p • y) ∈ P.V B (k-1)
    have hh := (P.V B (k-1)).sub_mem he ((P.V B (k-1)).toAddSubgroup.nsmul_mem hz p)
    simpa only [nsmul_add,add_sub_cancel_right,map_nsmul] using hh
  exact (P.V B (k-1)).add_mem (h y hy hs).2 hz

theorem pure : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ k : ℤ, primeFree (P.V B k) (⨆ j, P.V B j) p := by
  refine (P.uniform ht hb hg).mono fun p hu hp k v hv he => ?_
  have hr (i : ℕ) : v ∈ P.V B (k+i) → v ∈ P.V B k := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro h'
      apply ih
      have hh := P.torsion (hu hp (k+(i+1:ℕ))) v h' (P.mono B (by omega) he)
      rwa [show k+(i+1:ℕ)-1 = k+(i:ℤ) by omega] at hh
  obtain ⟨l,hl⟩ := (Submodule.mem_iSup_of_directed _ (P.mono B).directed_le).mp hv
  exact hr (l-k).toNat (P.mono B (by omega) hl)

end Pair

end vPure

end
end SharpPeriods.SpecializationTails
