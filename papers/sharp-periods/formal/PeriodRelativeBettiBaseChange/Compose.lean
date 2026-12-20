module

public import PeriodRelativeBettiBaseChange.Bridge

@[expose] public section

/-!
# Cohomology and cycles commute coherently with two exact functors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex LongExact.Snake
namespace Bridge
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (K : CochainComplex C ℕ) (n : ℕ)

theorem twiceCycle :
    (cyc (F ⋙ G) K n).inv = G.map (cyc F K n).inv ≫ (cyc G ((lifted F).obj K) n).inv := by
  let L := (lifted F).obj K
  apply (cancel_mono (((lifted (F ⋙ G)).obj K).iCycles n)).mp
  rw [cycle]
  change G.map (F.map _) = (G.map (cyc F K n).inv ≫ (cyc G L n).inv) ≫ ((lifted G).obj L).iCycles n
  rw [Category.assoc,cycle,← G.map_comp,cycle]

theorem twiceInv :
    (via (F ⋙ G) K n).inv = G.map (via F K n).inv ≫ (via G ((lifted F).obj K) n).inv := by
  let L := (lifted F).obj K
  apply (cancel_epi ((F ⋙ G).map (K.homologyπ n))).mp
  rw [← projects,twiceCycle]
  change (G.map (cyc F K n).inv ≫ (cyc G L n).inv) ≫ ((lifted G).obj L).homologyπ n =
    G.map (F.map (K.homologyπ n)) ≫ G.map (via F K n).inv ≫ (via G L n).inv
  rw [Category.assoc,projects,← G.map_comp_assoc,projects,G.map_comp,Category.assoc]

theorem twice :
    via (F ⋙ G) K n = via G ((lifted F).obj K) n ≪≫ G.mapIso (via F K n) :=
  Iso.ext_inv (twiceInv F G K n)

end Bridge

end SharpPeriods.RelativeBetti.BaseChange
