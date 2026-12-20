module

public import PeriodRelativeBettiResolve.Based
public import PeriodRelativeBettiResolve.Retarget
public import PeriodSchemes.Transport

@[expose] public section

/-!
# Realizing the terms after base change to a complex point
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes

namespace Base

variable {N k : ℕ} {X Y S : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)
  (p : X ⟶ S) (s : Point S)

theorem ground (x : Point (affine ℂ)) : x = 𝟙 _ := by
  apply Over.OverMorphism.ext
  have h : (affine ℂ).hom = 𝟙 Ground := Spec.map_id _
  have e := to_base x
  rw [h] at e
  exact (Category.comp_id x.left).symm.trans e

abbrev locus := {x : Point X | along p x = s}

def pulled : Point (pull p s) ≃ₜ locus p s :=
  (pullHomeo p s).trans {
    toFun := fun z => ⟨z.1.1,z.2.trans (by rw [ground z.1.2];exact Category.id_comp s)⟩
    invFun := fun x => ⟨(x.1,𝟙 _),x.2.trans (Category.id_comp s).symm⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl (ground _).symm)
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val.fst.subtype_mk _
    continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }

abbrev goal := TopCat.of (locus p s)

abbrev part : Set (goal p s) := (Subtype.val : locus p s → _) ⁻¹' range (along i)

def actual : Cycles.Transport.pair (range (along (pullMap p s i))) ≅
    Cycles.Transport.pair (part (i := i) p s) := Cycles.Transport.ofHomeomorph (pulled p s) (pull_mem p s i)

def place : ∀ c : Column, c.index < N → ((ladder C.map).atCol c ⟶ S)
  | .a j,h => C.ambient.D.toBase (left C p) (n := j+1) h
  | .b j,h => C.marked.D.toBase (right C p) (n := j+1) h

theorem place_eq (c : Column) (hc : c.index < N) :
    place C p c hc = dest C.map C.ambient.base.inv c hc ≫ p := by
  rw [← dest_comp]
  cases c with
  | a _ => rfl
  | b j =>
    have hh : j+1 ≤ N := hc
    exact congrArg (fun t => C.marked.D.toBase t hh) (C.square p).symm

abbrev parameter (j : (shape N).Node) := place C p (slot N j) (slot_le N j)

theorem arrow_parameter (j l) (e : (shape N).Edge j l) :
    (ladder C.map).arrow j l e ≫ parameter C p j = parameter C p l := by
  unfold parameter
  rw [place_eq,place_eq,← Category.assoc,into_arrow]

def term : ∀ c : Column, (h : c.index < N) →
    Point ((ladder (map C p s)).atCol c) ≃ₜ locus (place C p c h) s
  | .a j,h => (pointHomeo (Change.iso _ (left C p) s (n := j+1) h)).trans (pulled _ _)
  | .b j,h => (pointHomeo (Change.iso _ (right C p) s (n := j+1) h)).trans (pulled _ _)

theorem term_point (c : Column) (h : c.index < N) (x) :
    (term C p s c h x).val = along (forget C p s c h) x := by
  cases c <;> exact Category.assoc _ _ _

def targets : ∀ j, C((full (map C p s)).X j,goal p s) := fun j =>
  (asMap (X := pointSpace (pull p s)) (Y := goal p s) (pulled p s)).comp (projections (map C p s) (alpha C p s).inv j)

theorem fiber [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] (hk : k+2 ≤ N) :
    Resolves (full (map C p s)) (part (i := i) p s) (targets C p s) k := by
  have : LocallyOfFiniteType (affine ℂ).hom := by
    rw [show (affine ℂ).hom = 𝟙 Ground from Spec.map_id _]
    exact inferInstanceAs (LocallyOfFiniteType (𝟙 Ground))
  exact (resolution C p s hk).retarget (actual p s) _ (fun _ _ => rfl)

end Base

end SharpPeriods.Hyperdescent.Pair
