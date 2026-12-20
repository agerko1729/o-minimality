module

public import PeriodHypercover.PairChange
public import PeriodHypercover.Universal
public import PeriodHypercover.Pair

@[expose] public section

/-!
# The augmentation of a base-changed pair
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


namespace Change

variable {N : ℕ} {D : Truncated N} {S T X : Space} (v : X ≅ D.X 0) (p : X ⟶ S) (u : T ⟶ S)

def base : pull p u ≅ Y D (v.inv ≫ p) u 0 := by
  let q := v.inv ≫ p
  let h := Nat.zero_le N
  let g := lift D q u h (pr₁ p u ≫ v.hom) (pr₂ p u)
    (by simp only [Truncated.toBase_zero,q,Category.assoc,Iso.hom_inv_id_assoc,square])
  let f := Schemes.join p u (first D q u h ≫ v.inv) (second D q u h)
    (by rw [Category.assoc,← eq',Truncated.toBase_zero])
  refine ⟨g,f,?_,?_⟩
  · apply pull_ext p u
    · dsimp only [g,f]
      rw [Category.assoc,Schemes.join_fst,← Category.assoc,lift_first,Category.assoc,
        Iso.hom_inv_id,Category.comp_id,Category.id_comp]
    · simp [g,f]
  · apply ext D q u h
    · dsimp only [g,f]
      rw [Category.assoc,lift_first,← Category.assoc,Schemes.join_fst,Category.assoc,
        Iso.inv_hom_id,Category.comp_id,Category.id_comp]
    · simp [g,f]

@[simp] theorem base_first :
    (base v p u).hom ≫ first D (v.inv ≫ p) u (Nat.zero_le N) = pr₁ p u ≫ v.hom :=
  lift_first ..

@[simp] theorem base_second :
    (base v p u).hom ≫ second D (v.inv ≫ p) u (Nat.zero_le N) = pr₂ p u :=
  lift_second ..

end Change

namespace Pair

variable {N k : ℕ} {X Y S T : Space} {i : Y ⟶ X} (C : Pair i N k) (p : X ⟶ S) (u : T ⟶ S)

theorem square :
    C.map.app 0 (Nat.zero_le N) ≫ (C.ambient.base.inv ≫ p) = C.marked.base.inv ≫ (i ≫ p) := by
  apply (cancel_epi C.marked.base.hom).mp
  rw [← Category.assoc,C.base,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc]

def along : Hom (Change.diagram C.marked.D (C.marked.base.inv ≫ (i ≫ p)) u)
    (Change.diagram C.ambient.D (C.ambient.base.inv ≫ p) u) :=
  Change.map C.map u (C.square p)

theorem based (g : pull (i ≫ p) u ⟶ pull p u)
    (h : g ≫ pr₁ p u = pr₁ (i ≫ p) u ≫ i) (l : g ≫ pr₂ p u = pr₂ (i ≫ p) u) :
    (Change.base C.marked.base (i ≫ p) u).hom ≫ (C.along p u).app 0 (Nat.zero_le N) =
      g ≫ (Change.base C.ambient.base p u).hom := by
  let z := Nat.zero_le N
  change _ ≫ Change.component C.map u (C.square p) z = _
  apply Change.ext C.ambient.D _ _ z
  · rw [Category.assoc,Change.component_first,← Category.assoc,Change.base_first,
      Category.assoc,C.base,Category.assoc g,Change.base_first,← Category.assoc g,h,Category.assoc]
  · simp [l]

end Pair

end SharpPeriods.Hypercover
