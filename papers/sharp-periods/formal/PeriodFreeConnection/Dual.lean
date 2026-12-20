module

public import PeriodFreeConnection.Model

@[expose] public section

/-!
# The global period row of a horizontal covector
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))


variable (x : Schemes.Point (space A))

def row (r : ℕ) : Dual (sheaf A r) x ≃ₗ[ℂ] (Fin r → ℂ) where
  __ := Dual.equiv (full A) (at_full x) (frame A r)
  map_add' a b := by
    funext i
    change (a+b).eval (localFrame (full A) r i) =
      a.eval (localFrame (full A) r i) + b.eval (localFrame (full A) r i)
    simp only [Dual.eq_germ (x := x) (O := (full A).val) _ _ (at_full x),LinearMap.add_apply]
  map_smul' a b := by
    funext i
    change (a • b).eval (localFrame (full A) r i) = a • b.eval (localFrame (full A) r i)
    simp only [Dual.eq_germ (x := x) (O := (full A).val) _ _ (at_full x),LinearMap.smul_apply]

def value (v : Fin r → ℂ) (w : Fin r → A) := ∑ i, read x (w i)*v i

variable {x} (b : Dual (sheaf A r) x)

theorem gen_eval (U : Op (space A)) (hx : x ∈ Op.locus U) (i : Fin r) :
    b.eval (localFrame U r i) = row x r b i := by
  have eq : Stalk.cut (sheaf A r) (show U.val ≤ (full A).val from le_top) (localFrame (full A) r i) =
    localFrame U r i := (frame A r).res le_top le_top i
  rw [← eq,Dual.restrict _ _ hx]
  rfl

theorem lift_eval (U : Op (space A)) (hx : x ∈ Op.locus U) (w : Fin r → A) :
    b.eval (lift U w) = value x (row x r b) w := by
  change b.eval (∑ i, fromRing U (w i) • localFrame U r i) = _
  rw [Dual.linear _ U hx]
  simp only [value,evaluate U hx,gen_eval _ U hx]

theorem section_eval (w : Fin r → A) :
    b.eval (section_ w) = value x (row x r b) w :=
  lift_eval b (full A) (at_full x) w

@[simp] theorem value_standard (v : Fin r → ℂ) (i : Fin r) : value x v (standard A r i) = v i := by
  simp [value,standard,Pi.basisFun_apply,Pi.single_apply,apply_ite]

end SharpPeriods.FreeConnection
