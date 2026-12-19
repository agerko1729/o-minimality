module

public import PeriodSchemes.Algebras
public import PeriodRefinement.Compare
public import PeriodSchemes.Atlas

@[expose] public section

/-! # The intersection morphisms for a refinement of affine charts -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory SharpPeriods.Schemes
open SharpPeriods.Cech (Index setAt)
open SharpPeriods.Cech.Change (target)
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m}
    (a : Fin m → Fin l) {b : Y ⟶ X}

theorem target_relative (i : Index m) : relative (target a i) ↔ relative i := by
  simp [relative,Finset.mem_image]

theorem target_names (i : Index m) : names (target a i) = (names i).image a := by
  ext t
  simp only [mem_names,Cech.Change.set_target,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,he⟩
    have hn : v ≠ 0 := by rintro rfl;simpa using he.symm
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hn
    exact ⟨j,hv,Fin.succ_injective _ (by simpa using he)⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨_,hj,Cech.Change.at_chart a j⟩

def Refines (C : Cover X l) (D : Cover X m) := ∀ i, (D.chart i).support ⊆ (C.chart (a i)).support

def Retains (C : Cover X l) (D : Cover X m) := ∀ i, (D.chart i).support = (C.chart (a i)).support

variable {a}

theorem Retains.refines (h : Retains a C D) : Refines a C D := fun i => (h i).subset

theorem Refines.inside (h : Refines a C D) (i : Index m) : D.sectionAt (names i) ≤ C.sectionAt (names (target a i)) := by
  intro x hx
  apply (C.mem_section _ x).mpr
  rw [target_names]
  intro j hj
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
  exact h t ((D.mem_section _ x).mp hx t ht)

theorem Retains.inside (h : Retains a C D) (i : Index m) : C.sectionAt (names (target a i)) ≤ D.sectionAt (names i) := by
  intro x hx
  refine (D.mem_section _ x).mpr (fun j hj => (h j).superset ?_)
  rw [target_names] at hx
  exact (C.mem_section _ x).mp hx _ (Finset.mem_image_of_mem _ hj)

namespace Refines

variable (h : Refines a C D) (T : Regions C b) (V : Regions D b) (i j : Index m)

include h in
theorem lift : ∃ u, u ≫ (T (target a i)).into = (V i).into :=
  (T (target a i)).universal _ _ ((V i).inside.trans (h.inside i))
    (fun hi => (V i).factors ((target_relative _ _).mp hi))

def arrow : affine (V i).ring ⟶ affine (T (target a i)).ring := (h.lift T V i).choose

theorem fac : h.arrow T V i ≫ (T (target a i)).into = (V i).into := (h.lift T V i).choose_spec

theorem commute (e : setAt i ⊆ setAt j) :
    V.arrow i j e ≫ h.arrow T V i = h.arrow T V j ≫ T.arrow _ _ (Refinement.mono a e) := by
  apply T.inject
  rw [Category.assoc,h.fac,V.arrow_fac,Category.assoc,T.arrow_fac,h.fac]

end Refines

namespace Retains

variable (h : Retains a C D) (T : Regions C b) (V : Regions D b) (i : Index m)

include h in
theorem lift : ∃ u, u ≫ (V i).into = (T (target a i)).into :=
  (V i).universal _ _ ((T (target a i)).inside.trans (h.inside i))
    (fun hi => (T (target a i)).factors ((target_relative _ _).mpr hi))

theorem inverse :
    ∃ g, h.refines.arrow T V i ≫ g = 𝟙 _ ∧ g ≫ h.refines.arrow T V i = 𝟙 _ := by
  obtain ⟨g,hg⟩ := h.lift T V i
  refine ⟨g,?_,?_⟩
  · apply V.inject
    rw [Category.assoc,hg,Refines.fac,Category.id_comp]
  apply T.inject
  rw [Category.assoc,Refines.fac,hg,Category.id_comp]

end Retains
end SharpPeriods.CoverIndependence


end

/-! # Functoriality on relative cohomology and ordinary periods -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory SharpPeriods.Schemes
open SharpPeriods.Cech (Index setAt)
open SharpPeriods.Cech.Change (target)
open SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m}
    {a : Fin m → Fin l} {b : Y ⟶ X} (h : Refines a C D)
    (T : Regions C b) (V : Regions D b) (i j : Index m)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K)

namespace Refines

def map : (T (target a i)).ring →ₐ[ℂ] (V i).ring := algebraMapOf (h.arrow T V i)

theorem over_base : (h.map T V i).comp (T.base p _) = V.base p i := by
  apply spec_inj
  rw [spec_comp,map,Regions.base,Regions.base,spec_recover,spec_recover,spec_recover,← Category.assoc,fac]

theorem over_chart (e : setAt i ⊆ setAt j) :
    (V.restriction i j e).comp (h.map T V i) =
      (h.map T V j).comp (T.restriction _ _ (Refinement.mono a e)) := by
  apply spec_inj
  simpa only [spec_comp,map,Regions.restriction,spec_recover] using h.commute T V i j e

def hom : Hom (Refinement.shift (T.covering p) a) (V.covering p) where
  map i := {
    toRingHom := (h.map T V i).toRingHom
    commutes' := fun z => DFunLike.congr_fun (h.over_base T V i p) z }
  comm i j e := AlgHom.ext (fun z => DFunLike.congr_fun (h.over_chart T V i j e) z)
  along _ := bot_le

def act (k : ℕ) := Refinement.intrinsic a (h.hom T V p) k

variable (S : AffineRings.Affine K) (P : Frames (T.covering p)) (Q : Frames (V.covering p))
    (U : Set S.Ambient)

theorem agrees : Refinement.Matches a (h.hom T V p) (T.atlas p (layout _ S P) U)
    (V.atlas p (layout _ S Q) U) := by
  intro i x
  let y : Character (V i).ring := x.val
  change specMap (y.comp (h.map T V i)) ≫ (T (target a i)).into = specMap y ≫ (V i).into
  rw [spec_comp,map,spec_recover,Category.assoc,fac]

theorem same [Algebra.FiniteType ℂ K] [Nontrivial K] {k : ℕ}
    (z : Homotopy.Cohomology (T.covering p) k) :
    Homotopy.pairing (V.atlas p (layout _ S Q) U) (h.act T V p k z) =
      Homotopy.pairing (T.atlas p (layout _ S P) U) z :=
  (h.agrees T V p S P Q U).intrinsic_same z

end Refines

namespace Retains

variable (e : Retains a C D)

theorem invertible : Bijective (e.refines.map T V i) := by
  obtain ⟨g,hg,hg'⟩ := e.inverse T V i
  have hx : (e.refines.map T V i).comp (algebraMapOf g) = AlgHom.id ℂ _ := spec_inj (by
    simpa only [spec_comp,Refines.map,spec_recover,spec_id] using hg)
  have hy : (algebraMapOf g).comp (e.refines.map T V i) = AlgHom.id ℂ _ := spec_inj (by
    simpa only [spec_comp,Refines.map,spec_recover,spec_id] using hg')
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun hy x),
    Function.RightInverse.surjective (fun x => DFunLike.congr_fun hx x)⟩

theorem closed : (e.refines.hom T V p).Closed := by
  intro i
  refine ⟨(e.invertible T V i).2,le_antisymm bot_le ?_⟩
  intro x hx
  exact (e.invertible T V i).1 (hx.trans (map_zero _).symm)

end Retains
end SharpPeriods.CoverIndependence
