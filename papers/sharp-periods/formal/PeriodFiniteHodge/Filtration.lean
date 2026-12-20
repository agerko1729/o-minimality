module

public import PeriodFiniteHodge.Subbundles

@[expose] public section

/-!
# The algebraic weight and Hodge steps for a single type (a,a)
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

def part (p : Prop) := if p then whole D else empty D

theorem part_le {p q : Prop} (h : p → q) : part D p ≤ part D q := by
  intro U
  by_cases e : p
  · rw [part,part,ite_eq_left e,ite_eq_left (h e)]
  rw [part,ite_eq_right e,empty_sections]
  exact bot_le

theorem part_lowers {p q : Prop} (h : p → q) : (part D p).Lowers (part D q) D.F := by
  intro U δ v
  change _ ∈ (part D q).sections U
  by_cases e : q
  · rw [part,ite_eq_left e,whole_sections]
    exact Submodule.mem_top
  have f : (part D p).sections U = ⊥ := by rw [part,ite_eq_right (mt h e),empty_sections]
  have hv : Map.app (part D p).i U.val v ∈ (part D p).sections U := ⟨v,rfl⟩
  rw [f,Submodule.mem_bot] at hv
  rw [hv,map_zero]
  exact Submodule.zero_mem _

abbrev depth (_ : Fin 1) := 0

def filtration (a : ℤ) : Bifiltered D.F depth where
  W i := part D (i.val ≠ 0)
  G p := part D (p ≤ a)
  H _ j := part D (j = 0)
  shift _ := a
  induced i j _ U := by
    have h : a + (j : ℤ) ≤ a ↔ j = 0 := by omega
    by_cases e : j = 0 <;> simp [part,h,e,empty_sections,whole_sections]
  increases _ := part_le D (by simp)
  decreases _ := part_le D (by omega)
  stable _ := part_lowers D id
  griffiths _ := part_lowers D (by omega)

variable (a : ℤ) (x : Schemes.Point S) (i : Fin 1)

theorem low : weight D.identify (filtration D a) x i.castSucc = ⊥ := by
  change (part D (i.val ≠ 0)).space D.identify x = ⊥
  rw [part,ite_eq_right (by omega),empty_space]

theorem high_eq : high D.identify (filtration D a) x i = ⊤ := by
  change (part D (i.val + 1 ≠ 0)).space D.identify x = ⊤
  rw [part,ite_eq_left (by omega),whole_space]

theorem hodge (p : ℤ) : ((filtration D a).G p).space D.identify x = if p ≤ a then ⊤ else ⊥ := by
  change (part D (p ≤ a)).space D.identify x = _
  unfold part
  split <;> simp_all [whole_space,empty_space]

end SharpPeriods.FiniteHodge
