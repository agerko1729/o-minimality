module

public import PeriodCoherent.Generators

@[expose] public section

/-!
# All homogeneous relations among finitely many generators have finite homogeneous generators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul Submodule

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M] {j : ℕ} (d : Fin j → ℤ)

def proj (b : ℤ) : Free ι A j →ₗ[A] Free ι A j where
  toFun x i := cut (b-d i) (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := funext fun i => map_smul (cut (b-d i)) a (x i)

theorem proj_self {b : ℤ} {x : Free ι A j} (hx : x ∈ (twist ι A d).piece b) : proj d b x = x :=
  funext fun i => cut_self ((mem_twist _ _ _).mp hx i)

theorem proj_mul {b : ℤ} {x : Free ι A j} (hx : x ∈ (twist ι A d).piece b) (c : ℤ)
    (r : Poly ι A) : proj d c (r • x) = cut (c-b) r • x := by
  funext i
  change cut (c-d i) (r*x i) = cut (c-b) r * x i
  rw [cut_mul _ _ _ ((mem_twist _ _ _).mp hx i),show c - d i - (b - d i) = c-b by omega]

theorem generated_of_twist [IsNoetherianRing A] [Finite ι] (W : Pieces ι A (Free ι A j))
    (h : ∀ c, W.piece c ≤ (twist ι A d).piece c) : W.Generated :=
  W.generated_of_projection (proj d) (fun b _ hx => proj_self d (h b hx))
    (fun c b _ hx r => proj_mul d (h b hx) c r)

theorem syzygies [IsNoetherianRing A] [Finite ι] (f : Free ι A j →ₗ[Poly ι A] M) :
    (Pieces.relations d f).Generated := generated_of_twist d _ fun _ => inf_le_left

end SharpPeriods.Coherent
