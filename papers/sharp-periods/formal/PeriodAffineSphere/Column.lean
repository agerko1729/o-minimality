module

public import PeriodCech.Classes
public import PeriodDiagram.Forms
public import PeriodDeRham.Pullback

@[expose] public section

/-!
# A cycle carried by a single member of an arbitrary cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Cech Cycles Cycles.Chains Cech.Cover.Atlas

namespace Column

open Diagram.System.Description
variable {m n : ℕ} (D : Diagram.System (shape m)) (a : Fin m) (z : Chain (D.X (single a)) n)

def one : D.Total := place n (Pi.single (single a) z)

theorem grade : one D a z ∈ D.grade n :=
  place_grade fun i hi => Pi.single_eq_of_ne (show i ≠ single a from fun he => hi (by rw [he,level_single,add_zero])) _

theorem cycle (hz : ClosedNode (D := D) n (single a) z) : one D a z ∈ D.cycles n := by
  refine ⟨grade D a z,funext (fun k => ?_)⟩
  rw [D.diff_apply]
  have hv : D.vert k (one D a z (k+1)) = 0 := by
    by_cases h : k+1 = n
    · subst n
      change boundary _ k z = 0 at hz
      funext i
      rw [D.vert_apply,one,place_eq]
      by_cases hi : i = single a
      · subst i; rw [Pi.single_eq_same,hz,smul_zero]; rfl
      · rw [Pi.single_eq_of_ne hi,map_zero,smul_zero]; rfl
    rw [one,place_ne _ h,map_zero]
  have hh : D.horiz k (one D a z k) = 0 := by
    by_cases h : k = n
    · subst k
      funext i
      rw [D.horiz_apply,one,place_eq]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases hj : j = single a
      · subst j
        have he : (shape m).level (single a) ≠ (shape m).level i+1 := by
          change level (single a) ≠ level (m := m) i+1
          rw [level_single]; omega
        rw [D.edge_zero he,LinearMap.zero_apply]
      · rw [Pi.single_eq_of_ne hj,map_zero]
    rw [one,place_ne _ h,map_zero]
  rw [hv,hh,add_zero]
  rfl

theorem evaluates (L : D.Cochain) : L.total n (one D a z) = L n (single a) z := by
  change ∑ k ∈ Finset.range (n+1), ∑ i, L k i (one D a z k i) = _
  rw [Finset.sum_eq_single n]
  · rw [one,place_eq,Finset.sum_eq_single (single a)]
    · rw [Pi.single_eq_same]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi,map_zero]
    simp
  · intro k _ hk; rw [one,place_ne _ hk]; simp
  simp

variable {D} {X : Type} [TopologicalSpace X] {U : Cech.Cover X m} {A : Set X} (T : U.Atlas A D)

theorem image : T.project n (one D a z) = mapping (T.map (single a)) n z := by
  change T.augment n (one D a z n) = _
  rw [one,place_eq]
  let u : D.Layer n := Pi.single (single a) z
  change ∑ i, T.column (single i) n (u (single i)) = _
  rw [Finset.sum_eq_single a]
  · rw [show u (single a) = z from Pi.single_eq_same _ _]; rfl
  · intro i _ hi
    rw [show u (single i) = 0 from Pi.single_eq_of_ne (single_injective.ne hi) _,map_zero]
  simp

theorem comparison (hz : ClosedNode (D := D) n (single a) z) {x : H A n}
    (h : Represents A n (mapping (T.map (single a)) n z) x) :
    T.equiv n (D.project n ⟨one D a z,cycle D a z hz⟩) = x := by
  rw [T.equiv_project]
  have hr := T.represents n ⟨one D a z,cycle D a z hz⟩
  rw [image] at hr
  exact image_injective A n (hr.symm.trans h)

end Column
end SharpPeriods.AlgSphere
