module

public import PeriodGenericCover.Diagram

@[expose] public section

/-!
# Restriction to retained affine coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair Cech.Change

variable {X : Scheme.{0}} {K : Type} [Field K] {l m : ℕ} {f : X ⟶ Spec (.of K)}
  {V : Member X} {U : Opens X m} {W : Opens X l} {A : Covering m K} {B : Covering l K}
  (D : Realizes f V U A) (E : Realizes f V W B)

variable (a : Fin l → Fin m) (h : U ∘ a = W) (i : Index l)

include h in
theorem retained : on U (target a i) = on W i := by rw [target_on,h]

def map : A.ring (target a i) →ₐ[K] B.ring i :=
  ((D.chart _).exists_map (E.chart i) (target_role a i).le (retained a h i).ge).choose

theorem induces : (D.chart _).Induces (E.chart i) (map D E a h i) :=
  ((D.chart _).exists_map (E.chart i) (target_role a i).le (retained a h i).ge).choose_spec

theorem invertible : Function.Bijective (map D E a h i) :=
  (D.chart _).bijective (E.chart i) (induces D E a h i) (target_role a i).ge (retained a h i).le

def hom : Embeddings.Hom (Refinement.shift A a) B where
  map := map D E a h
  comm i j e :=
    (D.chart _).unique (E.chart j)
      ((D.chart _).composite (E.chart i) (E.chart j) (induces D E a h i) (E.maps e))
      ((D.chart _).composite (D.chart _) (E.chart j) (D.maps (Refinement.mono a e)) (induces D E a h j))
  along i := by
    change A.ideal _ ≤ _
    rw [D.zero]
    exact bot_le

theorem closed : (hom D E a h).Closed := by
  intro t
  refine ⟨(invertible D E a h t).2,?_⟩
  change A.ideal (target a t) = Ideal.comap _ (B.ideal t)
  rw [D.zero,E.zero]
  refine le_antisymm bot_le ?_
  intro x hx
  exact (invertible D E a h t).1 (hx.trans (map_zero _).symm)

end SharpPeriods.GenericCover
