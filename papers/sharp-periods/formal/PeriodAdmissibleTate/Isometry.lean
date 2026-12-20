module

public import PeriodAdmissibleBetti

@[expose] public section

/-!
# A quasi-unipotent graded Hodge isometry has finite order
-/

noncomputable section

namespace SharpPeriods.AdmissibleTate

open Set Function RelativeBetti
open Hodge.Decomposition
open scoped ComplexOrder
set_option autoImplicit false


variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (H : HodgeStructure V n) (T : Module.End ℂ V)

structure Isometry : Prop where
  real : ∀ v, H.conjugate (T v)=T (H.conjugate v)
  pairing : ∀ u v,H.B (T u) (T v)=H.B u v
  type : ∀ i, MapsTo T (H.H i) (H.H i)

variable {H T} (h : Isometry H T)
include h

theorem Isometry.power (m : ℕ) : Isometry H (T^m) := by
  induction m with
  | zero => rw [pow_zero];exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ e => e⟩
  | succ m ih =>
    rw [pow_succ']
    exact ⟨fun v => by rw [Module.End.mul_apply,h.real,ih.real,Module.End.mul_apply],
      fun u v => by rw [Module.End.mul_apply,Module.End.mul_apply,h.pairing,ih.pairing],
      fun i _ e => h.type i (ih.type i e)⟩

/-- On a single Hodge summand, a fixed vector in the image of the
difference has self-pairing zero. -/
theorem Isometry.step {i : Fin (n+1)} {v : V} (hv : v∈H.H i)
    (e : (T-1) ((T-1) v)=0) : (T-1) v=0 := by
  let y := (T-1) v
  have hy : y∈H.H i := (H.H i).sub_mem (h.type i hv) hv
  have a : T y = y := sub_eq_zero.mp e
  have b : T (H.conjugate y) = H.conjugate y := by rw [← h.real,a]
  have u : H.B y (H.conjugate y) = 0 := by
    change H.B (T v-v) (H.conjugate y) = _
    rw [map_sub,LinearMap.sub_apply,← b,h.pairing,b,sub_self]
  by_contra p
  have q := H.positive i y hy p
  rw [u,mul_zero] at q
  exact lt_irrefl _ q

theorem Isometry.unipotent {k : ℕ} (hk : (T-1)^k=0) : T=1 := by
  have p (m : ℕ) (i : Fin (n+1)) (x : V) (hx : x∈H.H i) (eq : ((T-1)^m) x=0) : (T-1) x=0 := by
    induction m generalizing x with
    | zero => rw [show x=0 from eq, map_zero]
    | succ m ih =>
      rw [pow_succ,Module.End.mul_apply] at eq
      exact h.step hx (ih _ ((H.H i).sub_mem (h.type i hx) hx) eq)
  have e : ⊤ ≤ (T-1).ker := by
    rw [← H.spans]
    exact iSup_le fun i x hx => p k i x hx (by rw [hk,LinearMap.zero_apply])
  exact LinearMap.ext fun x => sub_eq_zero.mp (e (x:=x) Submodule.mem_top)

theorem Isometry.order {e k : ℕ} (hk : (T^e-1)^k=0) : T^e=1 :=
  (h.power e).unipotent hk


end SharpPeriods.AdmissibleTate
