module

public import PeriodRelativeBettiResolve.Fiber
public import PeriodDiagram.Composition

@[expose] public section

/-!
# Coordinate charts containing all points of the indicated fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)
  (p : X ⟶ S) {W : Type} (a : W → Point S) (L : Diagram.Bundle (shape N) W)

/-- A frame may omit points over other parameters. In particular
a principal localization on the base is allowed. -/
structure Frame where
  chart : ∀ j, L.X j → Point ((ladder C.map).term j)
  embedding : ∀ j, IsEmbedding (chart j)
  locus : ∀ j t x, x ∈ L.locus j t ↔ along (Base.parameter C p j) (chart j x) = a t
  covers : ∀ j t, Base.locus (Base.parameter C p j) (a t) ⊆ range (chart j)
  law : ∀ j l e t x, chart j (L.map j l e t x).val = along ((ladder C.map).arrow j l e) (chart l x.val)

namespace Frame

variable {C p a L} (F : Frame C p a L)

def project (j) : C(L.X j,pointSpace X) :=
  ⟨fun x => along (into C.map C.ambient.base.inv j) (F.chart j x),
    (continuous_along _).comp (F.embedding j).continuous⟩

theorem onFiber (j t) (x : (L.fiber t).X j) : along p (F.project j x.val) = a t := by
  have h := (F.locus _ _ _).mp x.2
  change F.chart j x.val ≫ Base.place C p _ _ = a t at h
  rw [Base.place_eq,← Category.assoc] at h
  exact h

theorem comm (j l e t x) : F.project j (L.map j l e t x).val = F.project l x.val := by
  change F.chart j _ ≫ _ = _
  rw [F.law,along,Category.assoc,into_arrow]
  rfl

variable (t : W)

def targets (j) : C((L.fiber t).X j,Base.goal p (a t)) :=
  ⟨fun x => ⟨F.project j x.1,F.onFiber j t x⟩,((F.project j).continuous.comp continuous_subtype_val).subtype_mk _⟩

def lift (j) : (L.fiber t).X j ≃ₜ Base.locus (Base.parameter C p j) (a t) :=
  (Homeomorph.setCongr (Set.ext (F.locus j t))).trans
    ((F.embedding j).homeomorphOfSubsetRange (F.covers j t))

def term (j) : (L.fiber t).X j ≃ₜ (full (Base.map C p (a t))).X j :=
  (F.lift t j).trans (Base.term C p (a t) _ (slot_le N j)).symm

theorem term_eq (j) (x : (L.fiber t).X j) :
    along (Base.forget C p (a t) _ (slot_le N j)) (F.term t j x) = F.chart j x.1 :=
  (Base.term_point _ _ _ _ _ _).symm.trans
    (congrArg Subtype.val ((Base.term C p (a t) _ (slot_le N j)).apply_symm_apply (F.lift t j x)))

def model : Model (L.fiber t) (full (Base.map C p (a t))) where
  homeo := F.term t
  law j l e x := by
    apply (Base.term C p (a t) _ (slot_le N j)).injective
    apply Subtype.ext
    simp only [Base.term_point,F.term_eq]
    change F.chart j (L.map j l e t x).val =
      (F.term t l x ≫ (ladder (Base.map C p (a t))).arrow j l e) ≫ _
    refine (F.law j l e t x).trans ?_
    rw [Category.assoc,Ladder.arrow,Ladder.arrow,Base.forget_edge,← Category.assoc]
    exact congrArg (along ((ladder C.map).arrow j l e)) (F.term_eq t l x).symm

theorem target (j x) : F.targets t j x = Base.targets C p (a t) j (F.term t j x) := by
  apply Subtype.ext
  change F.chart j x.val ≫ _ = (F.term t j x ≫ into _ _ _) ≫ pr₁ _ _
  rw [Category.assoc,into,Base.project,← Category.assoc]
  exact congrArg (along (into C.map C.ambient.base.inv j)) (F.term_eq t j x).symm

end Frame

end SharpPeriods.Hyperdescent.Pair
