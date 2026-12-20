module

public import PeriodSpecializationFree.Basis

@[expose] public section

/-!
# Generic freeness under finite differential generation and bounded rank
-/

namespace SharpPeriods.SpecializationFree

open Submodule Function SharpPeriods.Lattice Nearby SpecializationBoundary

set_option autoImplicit false

noncomputable section

/-!
## Finite generation over differential operators and the derivative of a lattice
-/

section Generated

variable (A : Type) [CommRing A] {N : Type} [AddCommGroup N] [Module A N] {n : ℕ} (d : Fin n → N →+ N)

/-- Differential generation from finitely many sections. -/
def Generated : Prop := ∃ k, ∃ u : Fin k → N, ∀ P : Submodule A N,
  (∀ i, u i ∈ P) → (∀ i, Set.MapsTo (d i) P P) → P = ⊤

/-- Only the product rule on an individual section is needed. -/
def Leibniz : Prop := ∀ i (a : A) x, ∃ b : A, d i (a • x) = b • x + a • d i x

variable {A d} (h : Leibniz A d) {k : ℕ} (v : Fin k → N) (a : A)
  (hv : ∀ i j, a • d i (v j) ∈ span A (Set.range v))

include h hv in
theorem deriv_span (i : Fin n) {x : N} (hx : x ∈ span A (Set.range v)) :
    a • d i x ∈ span A (Set.range v) := by
  let S := span A (Set.range v)
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨j,rfl⟩ := hy; exact hv i j
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,smul_add]; exact S.add_mem hx hy
  | smul c x hx ih =>
    obtain ⟨b,he⟩ := h i c x
    rw [he,smul_add,smul_comm a c]
    exact S.add_mem (S.smul_mem _ (S.smul_mem _ hx)) (S.smul_mem _ ih)

include h hv in
theorem deriv_saturate (i : Fin n) :
    Set.MapsTo (d i) (saturate a (span A (Set.range v))) (saturate a (span A (Set.range v))) := by
  rintro x ⟨j,hj⟩
  let S := saturate a (span A (Set.range v))
  obtain ⟨b,he⟩ := h i (a^j) x
  have hd : d i (a^j • x) ∈ S := ⟨1,by rw [pow_one]; exact deriv_span h v a hv i hj⟩
  rw [he] at hd
  have hm := S.sub_mem hd (S.smul_mem b ⟨j,hj⟩)
  rw [add_sub_cancel_left] at hm
  obtain ⟨l,hl⟩ := hm
  exact ⟨l+j,by rwa [pow_add,mul_smul]⟩

end Generated

/-!
## Generic freeness under finite differential generation and bounded rank
-/

section Theorem

variable {A N : Type} [CommRing A] [IsDomain A] [AddCommGroup N] [Module A N]
  {n : ℕ} {d : Fin n → N →+ N}

theorem generic_basis (hd : Leibniz A d) (hg : Generated A d) (hr : BoundedRank A N) :
    ∃ a : A, a ≠ 0 ∧ BasisOn a N := by
  obtain ⟨k,v,hv,hs⟩ := hr.maximal
  obtain ⟨l,u,hu⟩ := hg
  let w : Fin l ⊕ (Fin n × Fin k) → N := Sum.elim u fun x => d x.1 (v x.2)
  obtain ⟨a,ha,he⟩ := hs.clear w
  have hf : saturate a (span A (Set.range v)) = ⊤ :=
    hu _ (fun i => ⟨1,by rw [pow_one]; exact he (.inl i)⟩)
      (deriv_saturate hd v a fun i j => he (.inr (i,j)))
  exact ⟨a,ha,k,v,hv,fun x => show x ∈ saturate a (span A (Set.range v)) from hf.symm ▸ mem_top⟩

theorem full_basis {a : A} (ha : a ≠ 0) (h : Specialization.FiniteOn a N) :
    ∃ c : A, c ≠ 0 ∧ BasisOn c N := by
  obtain ⟨b,hb,he⟩ := basis_on h
  exact ⟨a*b,mul_ne_zero ha hb,he⟩

structure Claims : Prop where
  generic : ∀ (A N : Type) [CommRing A] [IsDomain A] [AddCommGroup N] [Module A N] (n : ℕ)
    (d : Fin n → N →+ N), Leibniz A d → Generated A d → BoundedRank A N → ∃ a : A, a ≠ 0 ∧ BasisOn a N
  localization : ∀ (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] (a : A),
    BasisOn a N → ∃ r, Nonempty (Module.Basis (Fin r) (Localization.Away a) (LocalizedModule.Away a N))

theorem verified : Claims where
  generic _ _ _ _ _ _ _ _ hd hg hr := generic_basis hd hg hr
  localization _ N _ _ _ a h :=
    h.localized (LocalizedModule.mkLinearMap (Submonoid.powers a) N)
      (IsLocalizedModule.isBaseChange (Submonoid.powers a) (Localization.Away a) _)

end Theorem

end
end SharpPeriods.SpecializationFree
