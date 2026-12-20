module

public import PeriodSpecializationOperators.Theorem

@[expose] public section

/-!
# Operators in the horizontal variables
-/

namespace SharpPeriods.SpecializationTails

open Function SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## A Weyl pair and its shifts of integral degree
-/

section vShift

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

/-- The last Weyl pair. Weight one is assigned to multiplication
and weight minus one to differentiation. -/
structure Pair where
  X : Module.End R M
  D : Module.End R M
  bracket : ∀ v, D (X v) - X (D v) = v

namespace Pair
variable {R M} (P : Pair R M)

def E := P.X * P.D

def shift : ℤ → Module.End R M
  | .ofNat k => P.X^k
  | .negSucc k => P.D^(k+1)

theorem up (k : ℕ) : P.shift k = P.X^k := rfl

theorem down (k : ℕ) : P.shift (-(k:ℤ)) = P.D^k := by
  cases k with
  | zero => simp [shift]
  | succ k => rfl

theorem d_x (v : M) : P.D (P.X v) = P.E v + v := sub_eq_iff_eq_add'.mp (P.bracket v)

theorem x_d (v : M) : P.X (P.D v) = P.D (P.X v) - v := eq_sub_iff_add_eq.mpr (P.d_x v).symm

theorem derivative (k : ℕ) (v : M) :
    P.D ((P.X^(k+1)) v) = (P.X^(k+1)) (P.D v) + (k+1) • (P.X^k) v := by
  induction k with
  | zero => simpa [E] using P.d_x v
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,d_x,E,Module.End.mul_apply,ih,map_add,map_nsmul,
      Module.End.mul_apply,add_nsmul _ (k+1) 1,one_nsmul,add_assoc,← Module.End.mul_apply P.X (P.X^k),
      ← pow_succ']

theorem multiply (k : ℕ) (v : M) :
    P.X ((P.D^(k+1)) v) = (P.D^(k+1)) (P.X v) - (k+1) • (P.D^k) v := by
  induction k with
  | zero => simpa using P.x_d v
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,x_d,ih,map_sub,map_nsmul,Module.End.mul_apply,
      add_nsmul _ (k+1) 1,one_nsmul,sub_sub,← Module.End.mul_apply P.D (P.D^k),← pow_succ']

theorem weight (j : ℤ) (v : M) : P.E (P.shift j v) = P.shift j (P.E v) + j • P.shift j v := by
  cases j with
  | ofNat k =>
    cases k with
    | zero => simp [shift]
    | succ k =>
      change P.X (P.D ((P.X^(k+1)) v)) = (P.X^(k+1)) (P.X (P.D v)) + ((k+1:ℕ):ℤ) • (P.X^(k+1)) v
      rw [derivative,map_add,map_nsmul,natCast_zsmul,← Module.End.mul_apply,← pow_succ',
        ← Module.End.mul_apply P.X (P.X^k),← pow_succ',← Module.End.mul_apply (P.X^(k+1)),← pow_succ]
  | negSucc k =>
    change P.X (P.D ((P.D^(k+1)) v)) = (P.D^(k+1)) (P.X (P.D v)) + (-((k+1:ℕ):ℤ)) • (P.D^(k+1)) v
    rw [← Module.End.mul_apply P.D,← pow_succ',pow_succ,Module.End.mul_apply,multiply,
      neg_smul,natCast_zsmul,sub_eq_add_neg,← Module.End.mul_apply (P.D^k),← pow_succ]

end Pair

end vShift

/-!
## Homogeneous images of the Euler-stable generating space
-/

section vPiece

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (P : Pair R M) (B : Submodule R M)

def piece (j : ℤ) := B.map (P.shift j)

theorem make (j : ℤ) {v : M} (hv : v ∈ B) : P.shift j v ∈ P.piece B j := ⟨v,hv,rfl⟩

@[simp] theorem piece_zero : P.piece B 0 = B := by
  change B.map LinearMap.id = _
  exact Submodule.map_id _

variable {B} (h : Set.MapsTo P.E B B)
include h

theorem raise (j : ℤ) : Set.MapsTo P.X (P.piece B j) (P.piece B (j+1)) := by
  rintro _ ⟨v,hv,rfl⟩
  cases j with
  | ofNat k =>
    refine ⟨v,hv,?_⟩
    change (P.X^(k+1)) v = _
    rw [pow_succ']
    rfl
  | negSucc k =>
    refine ⟨P.D (P.X v) - (k+1) • v,
      B.sub_mem (by rw [d_x]; exact B.add_mem (h hv) hv) (B.toAddSubgroup.nsmul_mem hv _),?_⟩
    rw [show Int.negSucc k+1 = -(k:ℤ) by omega,down]
    change _ = P.X ((P.D^(k+1)) v)
    rw [multiply,map_sub,map_nsmul,pow_succ,Module.End.mul_apply]

theorem lower (j : ℤ) : Set.MapsTo P.D (P.piece B j) (P.piece B (j-1)) := by
  rintro _ ⟨v,hv,rfl⟩
  cases j with
  | ofNat k =>
    cases k with
    | zero => exact ⟨v,hv,by change (P.D^1) v = P.D v; rw [pow_one]⟩
    | succ k =>
      refine ⟨P.E v + (k+1) • v,B.add_mem (h hv) (B.toAddSubgroup.nsmul_mem hv _),?_⟩
      rw [show Int.ofNat (k+1)-1 = k by change ((k+1:ℕ):ℤ)-1 = k; omega,up]
      change _ = P.D ((P.X^(k+1)) v)
      rw [derivative,map_add,map_nsmul,pow_succ,Module.End.mul_apply]
      rfl
  | negSucc k =>
    refine ⟨v,hv,?_⟩
    change (P.D^(k+1+1)) v = _
    rw [pow_succ']
    rfl

end Pair

end vPiece

/-!
## The integral V-filtration and its one-step decompositions
-/

section vFiltration

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (P : Pair R M) (B : Submodule R M)

def V (k : ℤ) := ⨆ j ≤ k, P.piece B j

theorem into {j k : ℤ} (h : j ≤ k) : P.piece B j ≤ P.V B k := le_iSup₂_of_le j h le_rfl

theorem mono : Monotone (P.V B) := fun _ _ h => iSup₂_le fun _ hh => P.into B (hh.trans h)

theorem bottom : B ≤ P.V B 0 := by simpa using P.into B (le_rfl (a := 0))

theorem step (k : ℤ) : P.V B k = P.piece B k ⊔ P.V B (k-1) := by
  apply le_antisymm _ (sup_le (P.into B le_rfl) (P.mono B (by omega)))
  refine iSup₂_le fun j hj => ?_
  rcases eq_or_lt_of_le hj with rfl | hh
  · exact le_sup_left
  · exact (P.into B (by omega)).trans le_sup_right

theorem cast {f : Module.End R M} {a : ℤ} (hf : ∀ j, Set.MapsTo f (P.piece B j) (P.piece B (j+a)))
    (k : ℤ) : Set.MapsTo f (P.V B k) (P.V B (k+a)) := by
  change P.V B k ≤ (P.V B (k+a)).comap f
  exact iSup₂_le fun j hj _ hx => P.into B (show j+a ≤ k+a by omega) (hf j hx)

variable {B} (h : Set.MapsTo P.E B B)
include h

theorem higher (k : ℤ) : Set.MapsTo P.X (P.V B k) (P.V B (k+1)) := P.cast _ (P.raise h) k

theorem lower' (k : ℤ) : Set.MapsTo P.D (P.V B k) (P.V B (k-1)) := P.cast _ (P.lower h) k

theorem euler (k : ℤ) : Set.MapsTo P.E (P.V B k) (P.V B k) := by
  have he := (P.higher h (k-1)).comp (P.lower' h k)
  rw [sub_add_cancel] at he
  exact he

end Pair

end vFiltration

/-!
## Operators in the horizontal variables
-/

section vHorizontal

namespace Pair

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  (t : Set (Module.End R M))

def Free : Prop := ∀ f ∈ t, Commute f P.X ∧ Commute f P.D

def base := insert P.E t

def full := insert P.X (insert P.D t)

variable {t} {B : Submodule R M} (h : P.Free t) (hb : Stable (P.base t) B)
include hb in
theorem acts : Set.MapsTo P.E B B := hb _ (Set.mem_insert _ _)

include hb in
theorem horizontal : Stable t B := hb.mono (Set.subset_insert _ _)

include h in
theorem move {f : Module.End R M} (hf : f ∈ t) (k : ℤ) : Commute f (P.shift k) := by
  cases k
  · exact (h f hf).1.pow_right _
  · exact (h f hf).2.pow_right _

include h hb in
theorem fixed (j : ℤ) : Stable (P.base t) (P.V B j) := by
  rintro f (rfl | hf)
  · exact P.euler (P.acts hb) j
  change P.V B j ≤ (P.V B j).comap f
  refine iSup₂_le fun k hk _ hx => ?_
  obtain ⟨v,hv,rfl⟩ := hx
  exact P.into B hk ⟨f v,P.horizontal hb f hf v hv,DFunLike.congr_fun (P.move h hf k).symm.eq v⟩

include h hb in
theorem total : Stable (P.full t) (⨆ j, P.V B j) := by
  rintro f (rfl | rfl | hf)
  · change (⨆ j, P.V B j) ≤ (⨆ j, P.V B j).comap P.X
    exact iSup_le fun j _ hj => (le_iSup (P.V B) (j+1)) (P.higher (P.acts hb) j hj)
  · change (⨆ j, P.V B j) ≤ (⨆ j, P.V B j).comap P.D
    exact iSup_le fun j _ hj => (le_iSup (P.V B) (j-1)) (P.lower' (P.acts hb) j hj)
  · exact P.horizontal (Stable.iSup (P.fixed h hb)) _ hf

include h in
theorem noetherian [IsNoetherianRing R] (ht : t.Finite) (hf : ∀ f ∈ t, ∀ g ∈ t, Compatible f g)
    (hb : Generated (P.base t) B) : Noetherian (P.base t) B := by
  refine finite (ht.insert _) ?_ hb
  have hu (f : Module.End R M) (hf : f ∈ t) : Compatible f P.E :=
    .of_commute ((h _ hf).1.mul_right (h _ hf).2)
  rintro f (rfl | h₁) g (rfl | h₂)
  · exact .of_commute (.refl _)
  · exact (hu _ h₂).symm
  · exact hu _ h₁
  · exact hf _ h₁ _ h₂

end Pair

end vHorizontal

end
end SharpPeriods.SpecializationTails
