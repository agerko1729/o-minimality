module

public import PeriodSpecialization.Theorem

@[expose] public section

/-!
# Extending a tame logarithmic lattice to a larger ring
-/

namespace SharpPeriods.SpecializationBoundary

open SharpPeriods.Lattice Nearby

set_option autoImplicit false

noncomputable section

/-!
## Extending full lattices by their images under change of scalars
-/

section Span

open Submodule

variable {A R M N : Type} [CommRing A] [CommRing R] [Algebra A R]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N]

/-- Vectors entering a lattice after some power of the parameter. -/
def saturate (t : R) (P : Submodule R N) : Submodule R N where
  carrier := {x | ∃ k : ℕ, t^k • x ∈ P}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨k+l,by rw [smul_add]; exact P.add_mem (increase hk (by omega)) (increase hl (by omega))⟩
  smul_mem' := by
    rintro c x ⟨k,hk⟩
    exact ⟨k,by rw [smul_comm]; exact P.smul_mem c hk⟩

def spread (R : Type) [CommRing R] [Module R N] (f : M →ₗ[A] N) (P : Submodule A M) : Submodule R N :=
  span R (P.map f : Set N)

variable {P : Submodule A M} {f : M →ₗ[A] N}

omit [Algebra A R] [IsScalarTower A R N] in
theorem spread_mem {x : M} (hx : x ∈ P) : f x ∈ spread R f P :=
  subset_span ⟨_,hx,rfl⟩

theorem spread_finite (h : P.FG) : (spread R f P).FG := (h.map f).span

theorem spread_full {t : A} (h : Full t P) (h' : Full (algebraMap A R t) (spread R f ⊤)) :
    Full (algebraMap A R t) (spread R f P) := by
  have he : spread R f ⊤ ≤ saturate (algebraMap A R t) (spread R f P) := by
    apply span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    obtain ⟨k,hk⟩ := h x
    exact ⟨k,by rw [← map_pow,IsScalarTower.algebraMap_smul,← map_smul]; exact spread_mem hk⟩
  intro y
  obtain ⟨k,hk⟩ := h' y
  obtain ⟨l,hl⟩ := he hk
  exact ⟨l+k,by rw [pow_add,mul_smul]; exact hl⟩

end Span

/-!
## Rational factors are linear modulo the parameter
-/

section Residual

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
  {P : Submodule R N} {E : EulerOp R N} (he : Specialization.Residual E) (hp : E.Stable P)

include hp in
theorem lower_stable : E.Stable (lower P E.t) := by
  rintro _ ⟨x,hx,rfl⟩
  change E.op (E.t • x) ∈ _
  rw [E.shift]
  exact Submodule.add_mem _ (lower_mem _ _ hx) (lower_mem _ _ (hp hx))

include he hp in
theorem run_scalar (q : List ℚ) : Specialization.ScalarMod (E.run q) P (lower P E.t) := by
  induction q with
  | nil => intro a x hx; change a • x - a • x ∈ _; simp
  | cons b q ih =>
    intro a x hx
    have h := (lower P E.t).add_mem (E.run_mem (lower_stable hp) q
      (he.scalar_mod b le_rfl a x hx)) (ih a _ (Specialization.step_stable hp b hx))
    rw [map_sub,sub_add_sub_cancel] at h
    exact h

end Residual

/-!
## Extending a tame logarithmic lattice to a larger ring
-/

section Extend

variable {A R M N : Type} [CommRing A] [CommRing R] [Algebra A R]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N]
  (D : EulerOp A M) (E : EulerOp R N) (f : M →ₗ[A] N)

structure Intertwines : Prop where
  t : algebraMap A R D.t = E.t
  op : ∀ x, f (D.op x) = E.op (f x)

namespace Intertwines

variable {D E f} (h : Intertwines D E f) (he : Specialization.Residual E) {P : Submodule A M}
include h

theorem step (a : ℚ) (x : M) : f (D.step a x) = E.step a (f x) := by
  have hr : (algebraMap A R).comp D.constants = E.constants := Subsingleton.elim _ _
  rw [EulerOp.apply_step,EulerOp.apply_step,map_sub,h.op,map_smul,← IsScalarTower.algebraMap_smul R,
    ← RingHom.comp_apply,hr]

theorem run (q : List ℚ) (x : M) : f (D.run q x) = E.run q (f x) := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih => rw [EulerOp.run,EulerOp.run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih,h.step]

include he in
omit [IsScalarTower A R N] in
theorem stable (hp : D.Stable P) : E.Stable (spread R f P) := by
  let Q := spread R f P
  intro y hy
  change E.op y ∈ Q
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← h.op]
    exact spread_mem (hp hz)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Q.add_mem hx hy
  | smul a x hx hi =>
    obtain ⟨b,hb⟩ := he a x
    rw [sub_eq_iff_eq_add] at hb
    rw [hb]
    exact Q.add_mem (Q.smul_mem b (Q.smul_mem E.t hx)) (Q.smul_mem a hi)

include he in
theorem tame {q : List ℚ} (hp : D.Tame P q) : E.Tame (spread R f P) q := by
  have hs := h.stable he hp.stable
  refine ⟨hs,?_⟩
  let T := lower (spread R f P) E.t
  intro y hy
  change E.run q y ∈ T
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨w,hw,eq⟩ := hp.factors hz
    change D.t • w = D.run q z at eq
    rw [← h.run,← eq,map_smul,← IsScalarTower.algebraMap_smul R,h.t]
    exact lower_mem _ _ (spread_mem hw)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | smul a x hx hi =>
    have hv := T.add_mem (run_scalar he hs q a x hx) (T.smul_mem a hi)
    rwa [sub_add_cancel] at hv

include he in
theorem regular (hf : Full E.t (spread R f ⊤)) (hd : Nearby.Regular D) : Nearby.Regular E := by
  obtain ⟨P,q,hp,hd,ht⟩ := hd
  exact ⟨spread R f P,q,spread_finite hp,h.t ▸ spread_full hd (h.t.symm ▸ hf),h.tame he ht⟩

end Intertwines

end Extend

end
end SharpPeriods.SpecializationBoundary
