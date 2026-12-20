module

public import PeriodHypercover

@[expose] public section

/-!
# A finite diagram and its simultaneous simplicial resolution
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes Hypercover Hypercover.Truncated
open scoped Schemes
variable {I : Type} [Finite I]

structure Family (I : Type) where
  X : I → Space
  [finite : ∀ i, LocallyOfFiniteType (X i).hom]
  [compact : ∀ i, CompactSpace (X i).left]
  reach : ∀ i j, Set (X i ⟶ X j)
  bound : ∀ i j, (reach i j).Finite
  self : ∀ i, 𝟙 (X i) ∈ reach i i
  comp : ∀ {i j t} {f : X i ⟶ X j} {g : X j ⟶ X t}, f ∈ reach i j → g ∈ reach j t → f ≫ g ∈ reach i t
attribute [instance] Family.finite Family.compact

variable (S : Family I) {i j l : I}
instance (i j : I) : Finite (S.reach i j) := (S.bound i j).to_subtype
abbrev identity (i : I) : S.reach i i := ⟨𝟙 _,S.self i⟩
abbrev compose (p : S.reach i j) (q : S.reach j l) : S.reach i l :=
  ⟨p.val ≫ q.val, S.comp p.prop q.prop⟩

structure Model (N k : ℕ) where
  obj : ∀ i, Stage (S.X i) N k
  map : ∀ {i j}, S.reach i j → Hypercover.Hom (obj i).D (obj j).D
  base : ∀ {i j} (f : S.reach i j),
    (obj i).base.hom ≫ (map f).app 0 (Nat.zero_le _) = f.val ≫ (obj j).base.hom
  id' : ∀ i n hn, (map (identity S i)).app n hn = 𝟙 _
  comp' : ∀ {i j l} (f : S.reach i j) (g : S.reach j l) n hn,
    (map (compose S f g)).app n hn = (map f).app n hn ≫ (map g).app n hn

def start (N : ℕ) : Model S N 0 where
  obj i := Initial.stage (S.X i) N
  map f := Initial.hom f.val
  base f := (Category.id_comp f.val).trans (Category.comp_id f.val).symm
  id' _ n _ := by cases n <;> rfl
  comp' _ _ n _ := by
    cases n
    · rfl
    · exact (Category.id_comp (𝟙 Initial.void)).symm

end SharpPeriods.DiagramCover
