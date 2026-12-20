module

public import PeriodIsotrivialCurves.Local

@[expose] public section

/-!
# Pullback of ordered markings along a further arbitrary base change
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}


variable (q : Z ⟶ S)
structure Enumeration (n : ℕ) where
  m : Fin n → (S ⟶ Z)
  right : ∀ j,m j ≫ q=𝟙 _
  values : ∀ z,∃!j,along (m j) (along q z)=z

variable (B : Splitting q n) (g : T ⟶ B.T)
local notation "h" => g ≫ B.g
abbrev tag (j : Fin n) : T ⟶ pull q h :=
  join _ _ (g ≫ B.m j) (𝟙 _) (by rw [Category.id_comp,Category.assoc,B.first])
theorem tag_one (j) : tag q B g j ≫ pr₁ q h=g ≫ B.m j := Schemes.join_fst _ _ _ _ _
theorem tag_two (j) : tag q B g j ≫ pr₂ q h=𝟙 _ := Schemes.join_snd _ _ _ _ _

def labels : Enumeration (pr₂ q h) n where
  m := tag q B g
  right := tag_two q B g
  values z := by
    let x := along (pr₂ q h) z
    have w : along q (along (pr₁ q h) z)=along B.g (along g x) := by
      change (z ≫ _) ≫ _=((z ≫ _) ≫ _) ≫ _
      simp only [Category.assoc,condition]
    obtain ⟨j,v,s⟩ := B.full _ _ w
    have test (k) : along (tag q B g k) x=z ↔ along (B.m k) (along g x)=along (pr₁ q h) z := by
      have a : (x ≫ tag q B g k) ≫ pr₁ q h=(x ≫ g) ≫ B.m k := by
        rw [Category.assoc,tag_one,Category.assoc]
      constructor
      · intro t;exact a.symm.trans (congrArg (· ≫ pr₁ q h) t)
      intro t
      apply Schemes.pull_ext q h (a.trans t)
      rw [Category.assoc,tag_two,Category.comp_id];rfl
    exact ⟨j,(test _).mpr v,fun k e => s k ((test k).mp e)⟩


end SharpPeriods.IsotrivialCurves
