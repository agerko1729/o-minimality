module

public import PeriodSpecializationTails.Strict

@[expose] public section

/-!
# Finite powers of the two shifts have no common graded kernel at large primes
-/

namespace SharpPeriods.SpecializationTails

open Function SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Residues modulo a lower filtration step
-/

section vMod

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def modp (S B : Submodule R M) (p : ℕ) := S ⊔ B.map (p • (1 : Module.End R M))

theorem multiple (S : Submodule R M) {B : Submodule R M} (p : ℕ) {v : M} (hv : v ∈ B) :
    p • v ∈ modp S B p := Submodule.mem_sup_right ⟨v,hv,rfl⟩

theorem modp_mono {S T B : Submodule R M} (h : S ≤ T) (p : ℕ) : modp S B p ≤ modp T B p :=
  sup_le_sup_right h _

theorem modp_map {S B T C : Submodule R M} (f : Module.End R M) (hs : Set.MapsTo f S T)
    (hb : Set.MapsTo f B C) (p : ℕ) : Set.MapsTo f (modp S B p) (modp T C p) := by
  intro v hv
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  change f (x + p • y) ∈ modp T C p
  rw [map_add,map_nsmul]
  exact (modp T C p).add_mem (Submodule.mem_sup_left (hs hx)) (multiple T p (hb hy))

namespace Pair
variable (P : Pair R M) (B : Submodule R M) (p : ℕ) (k : ℤ)

def gap := modp (P.V B (k-1)) (P.V B k) p

theorem image {v : M} (hv : v ∈ B) : P.shift k v ∈ P.V B k := P.into B le_rfl (P.make B k hv)

theorem leading {v : M} (hv : v ∈ B) :
    P.shift k v ∈ P.gap B p k ↔ v ∈ modp (P.low B k) B p := by
  constructor
  · intro he
    obtain ⟨z,hz,_,⟨y,hy,rfl⟩,hh⟩ := Submodule.mem_sup.mp he
    rw [P.step B k] at hy
    obtain ⟨_,⟨u,hu,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    change z + p • (P.shift k u+w) = P.shift k v at hh
    have hl : v - p • u ∈ P.low B k := by
      refine ⟨B.sub_mem hv (B.toAddSubgroup.nsmul_mem hu p),?_⟩
      change P.shift k (v-p • u) ∈ P.V B (k-1)
      rw [map_sub,map_nsmul,← hh,nsmul_add,add_comm (p • _),← add_assoc,add_sub_cancel_right]
      exact (P.V B _).add_mem hz ((P.V B _).toAddSubgroup.nsmul_mem hw p)
    rw [← sub_add_cancel v (p • u)]
    exact (modp (P.low B k) B p).add_mem (Submodule.mem_sup_left hl) (multiple _ p hu)
  · intro he
    exact modp_map (S := P.low B k) (P.shift k) (fun _ h => h.2) (fun _ h => P.image B k h) p he

end Pair

end vMod

/-!
## Powers acting on graded residues
-/

section vPower

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  {B : Submodule R M} (hb : Set.MapsTo P.E B B) (p : ℕ)

theorem steps {S : ℤ → Submodule R M} {f : Module.End R M} (h : ∀ k, Set.MapsTo f (S k) (S (k+1)))
    (k : ℤ) (i : ℕ) : Set.MapsTo (f^i) (S k) (S (k+i)) := by
  induction i with
  | zero => intro x hx; simpa using hx
  | succ i ih =>
    rw [pow_succ',Nat.cast_succ,← add_assoc]
    exact (h _).comp ih

include hb in
theorem xgap (k : ℤ) : Set.MapsTo P.X (P.gap B p k) (P.gap B p (k+1)) := by
  unfold gap
  rw [show k+1-1=k-1+1 by omega]
  exact modp_map _ (P.higher hb _) (P.higher hb _) p

include hb in
theorem dgap (k : ℤ) : Set.MapsTo P.D (P.gap B p k) (P.gap B p (k-1)) :=
  modp_map _ (P.lower' hb _) (P.lower' hb _) p

variable {p} (hp : p.Prime)
include hb hp

theorem descend {k : ℤ} {v : M} (hv : v ∈ P.V B k) (hd : P.D v ∈ P.gap B p (k-1))
    (i : ℕ) (hi : i < p) (hx : (P.X^i) v ∈ P.gap B p (k+i)) : v ∈ P.gap B p k := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    have h₁ := P.dgap hb p _ hx
    have h₂ := steps (P.xgap hb p) _ (i+1) hd
    rw [P.derivative,show k+(i+1:ℕ)-1=k+i by omega] at h₁
    rw [show k-1+(i+1:ℕ)=k+i by omega] at h₂
    have he := (P.gap B p (k+i)).sub_mem h₁ h₂
    rw [add_sub_cancel_left] at he
    exact ih (by omega) (cancel _ hp (by omega) hi (multiple _ _ (steps (P.higher hb) _ i hv)) he)

end Pair

end vPower

/-!
## Finite powers of the two shifts have no common graded kernel at large primes
-/

section vDisjoint

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  {B : Submodule R M} (hb : Set.MapsTo P.E B B) {p : ℕ} (hp : p.Prime)
include hb hp

theorem disjoint {k : ℤ} {v : M} (hv : v ∈ P.V B k) (i j : ℕ) (hi : i+j < p)
    (hx : (P.X^i) v ∈ P.gap B p (k+i)) (hd : (P.D^j) v ∈ P.gap B p (k-j)) :
    v ∈ P.gap B p k := by
  induction j generalizing k v i with
  | zero => simpa using hd
  | succ j ih =>
    have h₁ : (P.X^(i+1)) (P.D v) ∈ P.gap B p (k-1+(i+1:ℕ)) := by
      have he := P.dgap hb p _ (P.xgap hb p _ hx)
      rw [← Module.End.mul_apply P.X,← pow_succ',P.derivative,add_sub_cancel_right] at he
      have hm := (P.gap B p (k+i)).sub_mem he ((P.gap B p (k+i)).toAddSubgroup.nsmul_mem hx (i+1))
      rw [add_sub_cancel_right] at hm
      rwa [show k-1+(i+1:ℕ)=k+i by omega]
    have h₂ : (P.D^j) (P.D v) ∈ P.gap B p (k-1-j) := by
      rwa [← Module.End.mul_apply,← pow_succ,show k-1-j=k-(j+1:ℕ) by omega]
    have h₃ := ih (P.lower' hb _ hv) (i+1) (by omega) h₁ h₂
    exact P.descend hb hp hv h₃ i (by omega) hx

theorem conclude {v : M} (hx : v ∈ B) (i j : ℕ) (hi : i+j < p)
    (hv : v ∈ modp (P.low B i) B p) (hd : v ∈ modp (P.low B (-↑j)) B p) :
    v ∈ P.gap B p 0 := by
  apply P.disjoint hb hp (k := 0) (v := v) (P.bottom B hx) i j hi
  · rw [zero_add,← P.up]
    exact (P.leading B p i hx).mpr hv
  · rw [zero_sub,← P.down]
    rw [P.leading B p _ hx]
    exact hd

omit hb hp in
theorem bound (B : Submodule R M) (k : ℤ) (p : ℕ) : modp (P.low B k) B p ≤ B :=
  sup_le inf_le_left (Submodule.map_le_iff_le_comap.mpr (fun _ h => B.toAddSubgroup.nsmul_mem h p))

theorem separate (i j : ℕ) (hi : i+j < p) :
    modp (P.low B i) B p ⊓ modp (P.low B (-↑j)) B p ≤ modp (P.low B 0) B p := by
  rintro v ⟨hv,hd⟩
  have hx : v ∈ B := P.bound B i p hv
  have hr := P.conclude hb hp hx i j hi hv hd
  apply (P.leading B p 0 hx).mp
  change (P.X^0) v ∈ P.gap B p 0
  rw [pow_zero,Module.End.one_apply]
  exact hr

end Pair

end vDisjoint

end
end SharpPeriods.SpecializationTails
