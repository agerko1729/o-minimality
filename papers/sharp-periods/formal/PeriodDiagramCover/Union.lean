module

public import PeriodDiagramCover.Family

@[expose] public section

/-!
# One copy of a smooth filler for each outgoing composite
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes Hypercover Hypercover.Truncated
open scoped Schemes
variable {I : Type}
variable {S : Family I} {N k : ℕ} (T : Model S N k) (hk : k ≤ N)
variable {i j l : I}

abbrev seed (i : I) := (T.obj i).bounded.fill hk
abbrev sources (S : Family I) (j : I) := Σ i, S.reach i j
abbrev pieces (j : I) (p : sources S j) := (seed T hk p.1).A
abbrev cells (j : I) := SmoothCover.disjoint (pieces T hk j)
abbrev add (f : S.reach i j) : (seed T hk i).A ⟶ cells T hk j :=
  SmoothCover.inj (pieces T hk j) (⟨i,f⟩ : sources S j)

def send (f : S.reach i j) : cells T hk i ⟶ cells T hk j :=
  SmoothCover.desc _ fun p => add T hk (compose S p.2 f)

theorem sent (f : S.reach i j) (g : S.reach j l) :
    add T hk f ≫ send T hk g = add T hk (compose S f g) :=
  SmoothCover.inj_desc (pieces T hk j) (fun p => add T hk (compose S p.2 g)) ⟨i,f⟩

theorem unit (i : I) : send T hk (identity S i) = 𝟙 _ := by
  apply SmoothCover.hom_ext
  rintro ⟨t,g⟩
  change add T hk g ≫ _ = add T hk g ≫ _
  rw [sent,Category.comp_id]
  exact congrArg (add T hk) (Subtype.ext (Category.comp_id g.val))

theorem chain (f : S.reach i j) (g : S.reach j l) :
    send T hk (compose S f g) = send T hk f ≫ send T hk g := by
  apply SmoothCover.hom_ext
  rintro ⟨t,h⟩
  change add T hk h ≫ _ = add T hk h ≫ _
  rw [← Category.assoc,sent,sent,sent]
  exact congrArg (add T hk) (Subtype.ext (Category.assoc h.val f.val g.val).symm)

end SharpPeriods.DiagramCover
