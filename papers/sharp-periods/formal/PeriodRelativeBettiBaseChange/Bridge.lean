module

public import PeriodRelativeBettiExact.Preserves

@[expose] public section

/-!
# Naturality of connecting comparison maps through exact functors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex LongExact.Snake
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

structure Bridge (B : D ⥤ C) (F : C ⥤ E) (G : D ⥤ E) where
  app : ∀ {P Q},(P ⟶ B.obj Q) → (F.obj P ⟶ G.obj Q)
  natural : ∀ {P P' Q Q'} (h : P ⟶ B.obj Q) (k : P' ⟶ B.obj Q') (a : P ⟶ P') (b : Q ⟶ Q'),
    h ≫ B.map b = a ≫ k → app h ≫ G.map b = F.map a ≫ app k

namespace Bridge

variable [Abelian C] [Abelian D] [Abelian E]
  {B : D ⥤ C} {F : C ⥤ E} {G : D ⥤ E}
  [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (M : Bridge B F G) {K : CochainComplex C ℕ} {L : CochainComplex D ℕ}
  (h : K ⟶ (lifted B).obj L) (n : ℕ)

def chain : (lifted F).obj K ⟶ (lifted G).obj L where
  f i := M.app (h.f i)
  comm' i j _ := M.natural (h.f i) (h.f j) (K.d i j) (L.d i j) (h.comm i j)

def cycles : K.cycles n ⟶ B.obj (L.cycles n) := cyclesMap h n ≫ (cyc B L n).hom
def homology : K.homology n ⟶ B.obj (L.homology n) := homologyMap h n ≫ (via B L n).hom

theorem inclusion : cycles h n ≫ B.map (L.iCycles n) = K.iCycles n ≫ h.f n := by
  rw [cycles,← cycle,Category.assoc,Iso.hom_inv_id_assoc,cyclesMap_i]

theorem project : cycles h n ≫ B.map (L.homologyπ n) = K.homologyπ n ≫ homology h n := by
  have eq := (Iso.eq_comp_inv _).mp (projects B L n)
  unfold cycles homology
  rw [← eq,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,homologyπ_naturality_assoc]

theorem cycle_map : (cyc F K n).inv ≫ cyclesMap (M.chain h) n = M.app (cycles h n) ≫ (cyc G L n).inv := by
  apply (cancel_mono (((lifted G).obj L).iCycles n)).mp
  rw [Category.assoc,cyclesMap_i,← Category.assoc,cycle,Category.assoc,cycle]
  exact (M.natural _ _ _ _ (inclusion h n)).symm

theorem value : (via F K n).inv ≫ homologyMap (M.chain h) n = M.app (homology h n) ≫ (via G L n).inv := by
  apply (cancel_epi (F.map (K.homologyπ n))).mp
  rw [← Category.assoc,← projects,Category.assoc,homologyπ_naturality,← Category.assoc,cycle_map,
    Category.assoc,projects,← Category.assoc,M.natural _ _ _ _ (project h n),Category.assoc]

theorem computes : homologyMap (M.chain h) n ≫ (via G L n).hom = (via F K n).hom ≫ M.app (homology h n) := by
  apply (cancel_epi (via F K n).inv).mp
  rw [Iso.inv_hom_id_assoc,← Category.assoc,value,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Bridge

end SharpPeriods.RelativeBetti.BaseChange
