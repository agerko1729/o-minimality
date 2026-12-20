module

public import PeriodTransverseBetti.Local

@[expose] public section

/-!
# The derived specialization map is a quasi-isomorphism at regular zeros
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## The specialization map over a trivializing neighborhood
-/

section n0intro

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open HomologicalComplex
variable (f : X ⟶ Y) (A : Sh Y) (K : CochainComplex (Sh X) ℕ)
 (u : (atNatZero X).obj (moved f A) ⟶ K) (hu : QuasiIso u)
 (hs : ∀ n,TopCat.Sheaf.IsFlasque (K.X n))

def enter : (atNatZero Y).obj A ⟶ (onNat f).obj K :=
  (atNatZero Y).map (send f A) ≫ ((singleMapHomologicalComplex (push f) (.up ℕ) 0).app _).inv ≫ (onNat f).map u

variable (U : Opens Y) (a : Window U A) [ConnectedSpace U] (h : Cell ((Opens.map f).obj U))

include a h in
theorem send_iso : IsIso ((global U).map (send f A)) := by
  have _ := h.contractible
  have _ : IsIso a.sections := (ConcreteCategory.isIso_iff_bijective _).mpr a.bijective
  have ha : IsIso (a.sections ≫ (global U).map (send f A)) := (ConcreteCategory.isIso_iff_bijective _).mpr (a.pull f).bijective
  exact IsIso.of_isIso_fac_left (hh := ha) rfl

include a h in
theorem single_iso : IsIso ((evaluated U).map ((atNatZero Y).map (send f A))) := by
  have _ := send_iso f A U a h
  let e := singleMapHomologicalComplex (global U) (.up ℕ) 0
  exact IsIso.of_isIso_fac_right (hh := show IsIso (e.hom.app A ≫
    (HomologicalComplex.single Mod (.up ℕ) 0).map ((global U).map (send f A))) from inferInstance)
    (e.hom.naturality (send f A))

include a h hu hs in
theorem enter_quasi : QuasiIso ((evaluated U).map (enter f A K u)) := by
  let V := (Opens.map f).obj U
  have hp : QuasiIso ((evaluated V).map u) := by
    refine ⟨fun n => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact left_zero (global V) u ((quasiIso_iff _).mp hu 0)
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    have ha : ((evaluated V).obj ((atNatZero X).obj (moved f A))).ExactAt n :=
      ShortComplex.exact_of_isZero_X₂ _ ((global V).map_isZero (isZero_single_obj_X _ _ _ n hn))
    exact ha.isZero_homology.isIso ((a.pull f).acyclic h K u hu hs n hn) _
  have _ := single_iso f A U a h
  have _ : QuasiIso ((evaluated U).map ((onNat f).map u)) := hp
  unfold enter
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

end n0intro

/-!
## The derived specialization map is a quasi-isomorphism at regular zeros
-/

section n0special

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable {Z : TopCat.{0}} (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y)
abbrev total := TopCat.of (logSpace g)
abbrev normal : total g ⟶ Y := TopCat.ofHom (projection g)
def SmoothAlong := ∀z : Z,RegularAt g (i z) ∧ g (i z)=0
def Local := ∀z : Z,Frames A (i z)
variable (t : SmoothAlong g i) (h : Local i A)

include t h in
theorem basis (z : Z) (U : Opens Y) (hu : i z∈U) : ∃V : Opens Y,i z∈V ∧ V≤U ∧
    ConnectedSpace V ∧ Cell ((Opens.map (normal g)).obj V) ∧ Nonempty (Window V A) := by
  obtain ⟨W,hw,⟨a⟩⟩ := h z
  obtain ⟨D,hD⟩ := Disc.cofinal (t z).1 (t z).2 (inter_mem (U.2.mem_nhds hu) (W.2.mem_nhds hw))
  let V : Opens Y := ⟨D.U,D.isOpen⟩
  exact ⟨V,D.center,hD.trans inter_subset_left,inferInstanceAs (ConnectedSpace D.U),D.cell,
    ⟨a.inside (hD.trans inter_subset_right)⟩⟩

include t h in
theorem unit_iso : IsIso ((back i).map (send (normal g) A)) := by
  apply back_iso
  intro z
  refine RelativeBetti.Image.local_stalk _ _ fun U hu => ?_
  obtain ⟨V,hv,hU,_,hV,⟨a⟩⟩ := basis g i A t h z U hu
  exact ⟨V,hv,hU,send_iso _ _ _ a hV⟩

variable (K : CochainComplex (Sh (total g)) ℕ)
 (u : (atNatZero (total g)).obj (moved (normal g) A) ⟶ K) (hu : QuasiIso u)
 (hs : ∀ n,TopCat.Sheaf.IsFlasque (K.X n))

def map : (atNatZero Z).obj ((back i).obj A) ⟶ (run (back i)).obj ((onNat (normal g)).obj K) :=
  ((HomologicalComplex.singleMapHomologicalComplex (back i) (.up ℕ) 0).app _).inv ≫
    (run (back i)).map (enter (normal g) A K u)

include t h hu hs in
theorem quasi : QuasiIso (map g i A K u) := by
  have ht : QuasiIso ((run (back i)).map (enter (normal g) A K u)) := by
    refine along i _ fun z U hu' => ?_
    obtain ⟨V,hv,hU,_,hV,⟨a⟩⟩ := basis g i A t h z U hu'
    exact ⟨V,hv,hU,enter_quasi _ A K u hu hs _ a hV⟩
  unfold map
  infer_instance

def pushDescription :
    (R (normal g)).obj ((DerivedCategory.Plus.singleFunctor (Sh (total g)) 0).obj ((back (normal g)).obj A)) ≅
    (Q Y).obj (DerivedImage.positive ((onNat (normal g)).obj K)) :=
  (R (normal g)).mapIso ((DerivedCategory.Plus.singleFunctor _ 0).mapIso (move _ _)) ≪≫
    computes _ _ K u hu hs

def localDescription :
    (DerivedCategory.Plus.singleFunctor (Sh Z) 0).obj ((back i).obj A) ≅
    (Q Z).obj (DerivedImage.positive ((run (back i)).obj ((onNat (normal g)).obj K))) :=
  singleDerived _ ≪≫ positiveQuasi (map g i A K u) (ha := quasi g i A t h K u hu hs)

end n0special

end
end SharpPeriods.TransverseBetti
