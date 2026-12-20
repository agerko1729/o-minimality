module

public import PeriodSpecializationLaurent.Theorem

@[expose] public section

/-!
# Rational left V-filtrations over the full coefficient ring
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## An intrinsic normal variable on the graph
-/

section rAxis

abbrev Jet (M : Type) [Zero M] := ℕ →₀ M
open Finsupp (lsingle single)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

variable (R M)
def up : Module.End R (Jet M) := Finsupp.lsum R fun j => lsingle (j+1)
def down : Module.End R (Jet M) := Finsupp.lsum R fun j => (j:R) • lsingle (j-1)

variable {R} (g : R)
def target := g • (1 : Module.End R (Jet M)) - down R M
def euler := up R M * target M g

variable {M}
@[simp] theorem raise (j : ℕ) (x : M) : up R M (single j x) = single (j+1) x := Finsupp.lsum_single ..

@[simp] theorem lower (j : ℕ) (x : M) : down R M (single j x) = (j:R) • single (j-1) x := Finsupp.lsum_single ..

theorem multiply (v : Jet M) : target M g v = g • v - down R M v := rfl

theorem bracket : down R M * up R M - up R M * down R M = 1 := by
  refine Finsupp.lhom_ext fun j v => ?_
  cases j <;> simp [Module.End.mul_apply,add_smul]

theorem weyl (v : Jet M) : euler M g v = target M g (up R M v) + v := by
  have hh : down R M (up R M v) - up R M (down R M v) = v := DFunLike.congr_fun bracket v
  rw [euler,Module.End.mul_apply,multiply,multiply,map_sub,map_smul,sub_eq_iff_eq_add'.mp hh]
  abel

variable [Algebra ℂ R]
def step (M : Type) [AddCommGroup M] [Module R M] (g : R) (a : ℚ) : Module.End R (Jet M) :=
  euler M g - (algebraMap ℂ R (a:ℂ)) • 1

def along (F : FormalConnection.Flat R M) (g : R) (d : Derivation ℂ R R) : Jet M →+ Jet M :=
  Finsupp.mapRange.addMonoidHom (F.apply d) - (d g • up R M).toAddMonoidHom

theorem apply_along (F : FormalConnection.Flat R M) (d : Derivation ℂ R R) (v : Jet M) (j : ℕ) :
    along F g d v j = F.apply d (v j) - d g • up R M v j := rfl

theorem leibniz (F : FormalConnection.Flat R M) (d : Derivation ℂ R R) (r : R) (v : Jet M) :
    along F g d (r • v) = d r • v + r • along F g d v := by
  ext j
  simp only [apply_along,Finsupp.smul_apply,Finsupp.add_apply,map_smul,F.leibniz,smul_sub]
  rw [smul_comm (d g) r]
  abel

def scalar (R : Type) [CommRing R] [Algebra ℂ R] : FormalConnection.Flat R R where
  apply := { toFun := fun d => d.toLinearMap.toAddMonoidHom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  leibniz d a b := by change d (a*b) = _; rw [d.leibniz]; change a*d b + b*d a = d a*b + a*d b; ring
  bracket _ _ _ h := h

end rAxis

/-!
## Rational left V-filtrations over the full coefficient ring
-/

section rModule

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable (F : FormalConnection.Flat R M) (g : R)

/-- Stability under the ring of graph differential operators of
V-order at most zero. The scalars are all functions in the base ring. -/
structure Stable (U : Submodule R (Jet M)) : Prop where
  t : MapsTo (target M g) U U
  E : MapsTo (euler M g) U U
  fields : ∀ d, MapsTo (along F g d) U U

def Finite (U : Submodule R (Jet M)) : Prop :=
  ∃ c : Finset (Jet M),(∀ v ∈ c,v ∈ U) ∧
    ∀ S : Submodule R (Jet M), Stable F g S → (∀ v ∈ c,v ∈ S) → U ≤ S

/-- Rational specialization of the algebraic graph module, in the
left-module convention. -/
structure KM where
  V : ℚ → Submodule R (Jet M)
  decreasing : Antitone V
  exhaustive : ∀ v, ∃ a,v ∈ V a
  m : ℕ
  pos : 0 < m
  grid : ∀ j a,SpecializationRoots.tick m j < a → V a ≤ V (SpecializationRoots.tick m (j+1))
  coherent : ∀ a, Finite F g (V a)
  stable : ∀ a, Stable F g (V a)
  x : ∀ a, MapsTo (target M g) (V a) (V (a+1))
  d : ∀ a, MapsTo (up R M) (V a) (V (a-1))
  positive : ∀ a, 0 < a → V (a+1) ≤ (V a).map (target M g)
  nil : ∀ a v,v ∈ V a → ∃ (b : ℚ) (k : ℕ), a < b ∧ (step M g a ^ k) v ∈ V b

variable {F g} (A : KM F g)
def above (a : ℚ) := ⨆ b : Ioi a,A.V b.val

theorem enter {a b : ℚ} (h : a < b) : A.V b ≤ above A a := le_iSup (fun t : Ioi a => A.V t.val) ⟨b,h⟩

theorem gap (a : ℚ) : ∃ b,a < b ∧ above A a = A.V b := by
  obtain ⟨j,hj,hk⟩ := SpecializationRoots.covers A.pos a
  exact ⟨_,hk,le_antisymm (iSup_le fun b => A.grid j _ (hj.trans_lt b.prop)) (enter A hk)⟩

theorem powers {a : ℚ} (ha : 0 < a) (k : ℕ) : (A.V a).map (target M g ^ k) = A.V (a+k) := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,add_zero]; exact Submodule.map_id _
  | succ k ih =>
    rw [pow_succ',Module.End.mul_eq_comp,Submodule.map_comp,ih,Nat.cast_succ,← add_assoc]
    exact le_antisymm (Submodule.map_le_iff_le_comap.mpr (A.x _))
      (A.positive _ (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)))

end rModule

end
end SharpPeriods.SpecializationRelative
