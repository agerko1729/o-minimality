module

public import PeriodRelativeBettiExact.Absolute
public import Mathlib.Algebra.Category.ModuleCat.Projective

@[expose] public section

/-!
# The singular pair sequence with the two absolute terms in intrinsic presentations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

inductive Tag
  | rel
  | whole
  | part
  deriving DecidableEq

instance : Fintype Tag := ⟨{.rel,.whole,.part},fun i => by cases i <;> simp⟩

structure Row where
  space : Tag → TopPair.{0}
  [emptyWhole : IsEmpty (space .whole).left]
  [emptyPart : IsEmpty (space .part).left]
  first : (space .whole) ⟶ (space .rel)
  second : (space .part) ⟶ (space .whole)
  [iso : IsIso first.hom.right]
  marked : (space .part).right ≅ (space .rel).left
  square : second.hom.right ≫ first.hom.right = marked.hom ≫ (space .rel).hom

attribute [instance] Row.emptyWhole Row.emptyPart Row.iso

namespace Row

variable (A : Row) (K : Type) [CommRing K]

abbrev rel := A.space .rel
abbrev whole := A.space .whole
abbrev part := A.space .part

def ambient : (chainFunctor K).obj A.whole ≅ (absolute K).obj A.rel.right :=
  (absIso K A.whole).symm ≪≫ (absolute K).mapIso (asIso A.first.hom.right)

def boundary : (chainFunctor K).obj A.part ≅ (absolute K).obj A.rel.left :=
  (absIso K A.part).symm ≪≫ (absolute K).mapIso A.marked

theorem projects : (A.ambient K).hom ≫ project K A.rel = (chainFunctor K).map A.first := by
  change (inv (project K A.whole) ≫ (absolute K).map A.first.hom.right) ≫ _ = _
  rw [Category.assoc,project_natural,IsIso.inv_hom_id_assoc]

theorem includes : (A.boundary K).hom ≫ (absolute K).map A.rel.hom =
    (chainFunctor K).map A.second ≫ (A.ambient K).hom := by
  apply (cancel_epi (project K A.part)).mp
  change _ ≫ (inv (project K A.part) ≫ (absolute K).map A.marked.hom) ≫ _ =
    _ ≫ _ ≫ inv (project K A.whole) ≫ (absolute K).map A.first.hom.right
  rw [Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc (project K A.part),
    ← project_natural,Category.assoc,IsIso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp,A.square]

theorem vanishes : (chainFunctor K).map A.second ≫ (chainFunctor K).map A.first = 0 := by
  rw [← A.projects,← Category.assoc,← A.includes,Category.assoc,
    show (absolute K).map A.rel.hom ≫ project K A.rel = 0 from (original K A.rel).zero,comp_zero]

def chains := ShortComplex.mk _ _ (A.vanishes K)

def identifies : A.chains K ≅ original K A.rel :=
  ShortComplex.isoMk (A.boundary K) (A.ambient K) (Iso.refl _) (A.includes K)
    ((A.projects K).trans (Category.comp_id _).symm)

theorem chainExact : (A.chains K).ShortExact :=
  ShortComplex.shortExact_of_iso (A.identifies K).symm (exact_original K A.rel)

def cochain := flip (A.chains K)

theorem shortExact : (A.cochain K).ShortExact := by
  apply exact_flip _ (A.chainExact K)
  intro j
  let _ : Module.Free K ((A.chains K).X₃.X j) := Relative.free (Cycles.Transport.singularPair A.rel) K j
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis K _)

end Row

end SharpPeriods.RelativeBetti.LongExact
