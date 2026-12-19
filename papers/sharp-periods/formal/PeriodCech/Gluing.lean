module

public import PeriodCech.Charts

@[expose] public section

/-!
# The space obtained by gluing finitely many coordinate charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport

/-- A finite family of charts in Euclidean spaces, with identifications
on open subsets. The domains, overlaps and maps are allowed to be
empty. The parameter and the relative part agree on overlaps. -/
structure Gluing (a m : ℕ) where
  dim : Fin m → ℕ
  domain : ∀ c, Set (RealSpace (dim c))
  param : ∀ c, C(domain c,RealSpace a)
  relative : ∀ c, Set (domain c)
  same : ∀ c d, domain c → domain d → Prop
  diagonal : ∀ c x y, same c c x y ↔ x = y
  symmetric : ∀ c d x y, same c d x y → same d c y x
  transitive : ∀ c d e x y z, same c d x y → same d e y z → same c e x z
  base : ∀ c d x y, same c d x y → param c x = param d y
  pair : ∀ c d x y, same c d x y → (x ∈ relative c ↔ y ∈ relative d)
  overlaps : ∀ c d, IsOpen {y | ∃ x, same c d x y}
  changes : ∀ c d, Continuous (fun y : {y // ∃ x, same c d x y} => y.2.choose)

namespace Gluing

variable {a m : ℕ} (G : Gluing a m)

abbrev Points := Σ c, G.domain c

def relation : Setoid G.Points where
  r x y := G.same x.1 y.1 x.2 y.2
  iseqv := ⟨fun _ => (G.diagonal _ _ _).mpr rfl,fun h => G.symmetric _ _ _ _ h,
    fun h h' => G.transitive _ _ _ _ _ _ h h'⟩

abbrev Space := Quotient G.relation

def point (c : Fin m) (x : G.domain c) : G.Space := Quotient.mk _ ⟨c,x⟩

theorem point_eq (c d : Fin m) (x : G.domain c) (y : G.domain d) :
    G.point c x = G.point d y ↔ G.same c d x y := Quotient.eq

theorem point_inj (c : Fin m) : Function.Injective (G.point c) :=
  fun x y h => (G.diagonal c x y).mp ((G.point_eq _ _ _ _).mp h)

theorem covers (z : G.Space) : ∃ c, z ∈ range (G.point c) := by
  obtain ⟨⟨c,x⟩,rfl⟩ := Quotient.exists_rep z
  exact ⟨c,x,rfl⟩

def projection : G.Space → RealSpace a := Quotient.lift
  (fun x => G.param x.1 x.2) (fun _ _ h => G.base _ _ _ _ h)

def part : Set G.Space := {z | ∃ c x, x ∈ G.relative c ∧ G.point c x = z}

theorem in_part (c : Fin m) (x : G.domain c) : G.point c x ∈ G.part ↔ x ∈ G.relative c := by
  constructor
  · rintro ⟨d,y,h,he⟩
    exact (G.pair _ _ _ _ ((G.point_eq _ _ _ _).mp he)).mp h
  exact fun h => ⟨c,x,h,rfl⟩

end Gluing
end SharpPeriods.Cech
