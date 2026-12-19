module

public import PeriodLocalPeriods.Square
public import PeriodLocalPeriods.Pullback
public import PeriodLocalPeriods.Sections
public import PeriodLocalPeriods.Overlap
public import PeriodSchemePeriods.Natural
public import PeriodCoverIndependence.Union

@[expose] public section

/-!
# Gluing the integration functionals of local algebraic classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Finite affine atlases over a quasi-compact base -/

section Neighborhoods

namespace Patch

variable (S : Space) [LocallyOfFiniteType S.hom] [CompactSpace S.left]

/-- Finitely many nonempty affine patches cover all complex
points, even when the scheme itself is empty. -/
theorem cover : ∃ (I : Type) (_ : Fintype I) (U : I → Patch S),
    (∀ i, IsOpenImmersion (U i).enter.left) ∧ ∀ s : Point S, ∃ i t, (U i).base t = s := by
  obtain ⟨m,⟨C⟩⟩ := exists_cover S
  let I := {i : Fin m // Nonempty (Character (C.chart i).ring)}
  let U := fun i : I => fromChart (C.chart i.val) (Classical.choice i.2)
  refine ⟨I,inferInstance,U,fun i => (C.chart i.val).opened,fun s => ?_⟩
  obtain ⟨i,hi⟩ := C.covers (origin s)
  obtain ⟨t,ht⟩ := (C.chart i).image.superset hi
  exact ⟨⟨i,⟨t⟩⟩,specMap t,ht⟩

end Patch

variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

/-- Existence of all the affine parameter patches and
intersection diagrams on their inverse images. -/
theorem exists_atlases : ∃ (I : Type) (_ : Fintype I) (U : I → Patch S),
    (∀ i, IsOpenImmersion (U i).enter.left) ∧ (∀ s : Point S, ∃ i t, (U i).base t = s) ∧
    Nonempty (∀ i, Atlas p f (U i)) := by
  obtain ⟨I,hI,U,ho,hu⟩ := Patch.cover S
  exact ⟨I,hI,U,ho,hu,⟨fun i => Classical.choice (exists_atlas p f (U i))⟩⟩

end Neighborhoods

/-! ## Pullback of the integration functional -/

section Pullback

namespace Patch.Map

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {V U : Patch S} (h : Map V U)
  (A : Atlas p f U) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (E : AffineRings.Affine V.ring) (k : ℕ)

def change : A.Classes k →ₛₗ[h.hom.toRingHom] (h.atlas A E).Classes k :=
  (h.covered p A.cover f).change A.regions (h.regions A)

variable [LocallyOfFiniteType S.hom] {k} (z : A.Classes k) (b : V.parameter)

/-- Algebraic pullback through a regular map of affine base
patches preserves the functional on the original scheme fiber. -/
theorem value :
    (h.atlas A E).value (h.change A E k z) b = (h.parameter_eq b ▸ A.value z (h.parameter b)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (compare p f V b k).surjective x
  rw [Atlas.value_eq,← h.pushes p f A.cover b k y,value_at]
  exact ((h.covered p A.cover f).periods A.regions (h.regions A) A.layout (h.atlas A E).layout z b y).symm

theorem equal :
    HEq ((h.atlas A E).value (h.change A E k z) b) (A.value z (h.parameter b)) :=
  (heq_of_eq (h.value A E z b)).trans (eqRec_heq (φ := Dual p f k) (h.parameter_eq b) (A.value z (h.parameter b)))

end Patch.Map

end Pullback

/-! ## Independence of base and fiber coordinates -/

section Coordinates

open Cycles.Transport

variable {X Y : Space} {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K)
  (f : Y ⟶ X) (E F : AffineRings.Affine K) (s : Point (affine K))

def coordinateMap : (bundle p F f).fiber (atSlot s F) ⟶ (bundle p E f).fiber (atSlot s E) :=
  ofMap ⟨fun x => ⟨x.val,(bundle_locus p E f s).superset ((bundle_locus p F f s).subset x.2)⟩,
    continuous_subtype_val.subtype_mk _⟩ (fun _ h => h)

theorem coordinate_square : (pairIso p s f F).hom ≫ coordinateMap p f E F s = (pairIso p s f E).hom := by
  apply pair_ext
  ext x
  rfl

theorem coordinate_apply (k : ℕ) (x : betti p f s k) :
    (singular k).map (coordinateMap p f E F s) (bettiEquiv p s f F k x) = bettiEquiv p s f E k x := by
  have h := congrArg (singular k).map (coordinate_square p f E F s)
  rw [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h x

variable [Nontrivial K] [Algebra.FiniteType ℂ K] {m : ℕ} {C : Cover X m} (A : Regions C f)

/-- Independence of both the base coordinates and the
fiber coordinates. The class and scheme fiber are fixed. -/
theorem coordinates (E' F' : AffineRings.Layout (A.covering p).cochains) {k : ℕ}
    (z : A.Cohomology p k) : A.period p E' z s = A.period p F' z s := by
  apply LinearMap.ext
  intro x
  rw [Regions.period_eq,Regions.period_eq,← coordinate_apply p f E'.base F'.base]
  let h := RelativeBase.Arrow.identity (A.covering p)
  have hi : h.change k z = z := RelativeBase.Arrow.change_id _ _
  have he := h.change_pairs (A.atlas p E' univ) (A.atlas p F' univ) (algebraMapOf s)
    (mem_univ _) (mem_univ _) (coordinateMap p f E'.base F'.base s) (fun _ _ _ hy => hy) z (bettiEquiv p s f F'.base k x)
  rw [hi] at he
  exact he

end Coordinates

/-! ## Canonical comparison on the categorical fibers -/

section Charts

open Embeddings
open CategoryTheory.Limits

variable {X Y : Space} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (p : X ⟶ affine K) (f : Y ⟶ X) [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)]
  [IsClosedImmersion f.left] {m n : ℕ} {C : Cover X m} {D : Cover X n}
  (A : Regions C f) (B : Regions D f) {k : ℕ} (z : A.Cohomology p k)
  (E : AffineRings.Layout (A.covering p).cochains) (F : AffineRings.Layout (B.covering p).cochains)

/-- Canonical change of cover preserves the functional on the
categorical fiber, even with unrelated base coordinates. -/
theorem same (s : Point (affine K)) :
    B.period p F (CoverIndependence.compare A B p k z) s = A.period p E z s := by
  let H := layout (B.covering p) E.base F.space
  rw [coordinates p f s B F H]
  have h := CoverIndependence.same A B p k E.base E.space F.space univ z
  have hv {T : Type} [TopologicalSpace T] {l : ℕ} {P Q : Cycles.Pairing l T}
      (he : P = Q) (t : SharpLN.LN.RealSpace l) : HEq (P.value t) (Q.value t) := by cases he; rfl
  have ht := eq_of_heq (hv h (atSlot s E.base))
  exact LinearMap.ext (fun x => DFunLike.congr_fun ht (bettiEquiv p s f E.base k x))

end Charts

/-! ## Changes of the local diagrams -/

section Sections

open CategoryTheory.Limits

namespace Atlas

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S} (A B : Atlas p f U)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

def change (k : ℕ) : A.Classes k ≃ₗ[U.ring] B.Classes k :=
  letI := locallyFinite (U.projection p)
  letI := separated (U.projection p)
  CoverIndependence.compare A.regions B.regions (U.projection p) k

theorem reads [LocallyOfFiniteType S.hom] {k : ℕ} (z : A.Classes k) (s : U.parameter) :
    B.value (A.change B k z) s = A.value z s := by
  let _ := locallyFinite (U.projection p)
  let _ := separated (U.projection p)
  unfold value change
  rw [same (U.projection p) (U.mark p f) A.regions B.regions z A.layout B.layout]

end Atlas

namespace Sections

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {I : Type} {k : ℕ} (A : Sections p f k I)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (B : ∀ i, Atlas p f (A.patch i))

def rechart : Sections p f k I where
  patch := A.patch
  atlas := B
  sectionAt i := (A.atlas i).change (B i) k (A.sectionAt i)

variable [LocallyOfFiniteType S.hom]

theorem rechart_read (i : I) (t : (A.patch i).parameter) :
    (A.rechart B).read i t = A.read i t :=
  (A.atlas i).reads (B i) (A.sectionAt i) t

theorem rechart_matches (L : Values p f k) : (A.rechart B).Matches L ↔ A.Matches L := by
  constructor
  · exact fun h i t => (h i t).trans (A.rechart_read B i t)
  · exact fun h i t => (h i t).trans (A.rechart_read B i t).symm

theorem rechart_compatible : (A.rechart B).Compatible ↔ A.Compatible := by
  rw [compatible_iff,compatible_iff]
  exact exists_congr (A.rechart_matches B)

theorem rechart_value (h : A.Compatible) (s : Point S) (hs : s ∈ A.support) :
    (A.rechart B).values s = A.values s :=
  A.unique ((A.rechart_matches B _).mp ((A.rechart B).local_eq ((A.rechart_compatible B).mpr h))) (A.local_eq h) s hs

end Sections

end Sections

/-! ## Agreement of local classes -/

section Descent

namespace Sections

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {I : Type} {k : ℕ} (A : Sections p f k I)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

/-- Agreement as intrinsic relative de Rham classes after
pullback to a common affine parameter space. -/
def Agree (i j : I) {W : Patch S} (g : W.Map (A.patch i)) (h : W.Map (A.patch j))
    (E : AffineRings.Affine W.ring) :=
  (g.atlas (A.atlas i) E).change (h.atlas (A.atlas j) E) k (g.change (A.atlas i) E k (A.sectionAt i)) =
    h.change (A.atlas j) E k (A.sectionAt j)

/-- Agreement can be checked on an affine open refinement
through each complex point of each overlap. -/
def LocalAgreement := ∀ i j, i ≠ j → ∀ s t, (A.patch i).base s = (A.patch j).base t →
  ∃ W : Patch S, IsOpenImmersion W.enter.left ∧ ∃ (g : W.Map (A.patch i)) (h : W.Map (A.patch j))
    (b : W.parameter) (E : AffineRings.Affine W.ring), g.parameter b = s ∧ h.parameter b = t ∧ A.Agree i j g h E

def Coherent := ∀ i j (W : Patch S), IsOpenImmersion W.enter.left →
  ∀ (g : W.Map (A.patch i)) (h : W.Map (A.patch j)) (E : AffineRings.Affine W.ring), A.Agree i j g h E

variable [LocallyOfFiniteType S.hom]

theorem agrees {i j : I} {W : Patch S} {g : W.Map (A.patch i)} {h : W.Map (A.patch j)}
    {E : AffineRings.Affine W.ring} (eqn : A.Agree i j g h E) (b : W.parameter) :
    HEq (A.read i (g.parameter b)) (A.read j (h.parameter b)) := by
  have he := (g.atlas (A.atlas i) E).reads (h.atlas (A.atlas j) E) (g.change (A.atlas i) E k (A.sectionAt i)) b
  rw [eqn] at he
  exact (g.equal (A.atlas i) E (A.sectionAt i) b).symm.trans
    ((heq_of_eq he.symm).trans (h.equal (A.atlas j) E (A.sectionAt j) b))

variable [∀ i, IsOpenImmersion (A.patch i).enter.left]

theorem local_of_coherent (hc : A.Coherent) : A.LocalAgreement := by
  intro i j _ s t he
  obtain ⟨W,ho,g,h,b,hg,hh⟩ := (A.patch i).overlap (A.patch j) s t he
  let E := AffineRings.affine W.ring
  exact ⟨W,ho,g,h,b,E,hg,hh,hc i j W ho g h E⟩

theorem compatible (hc : A.LocalAgreement) : A.Compatible := by
  intro i j s t he
  by_cases e : i = j
  · subst j
    have ht : s = t := along_inj (A.patch i).enter he
    subst t
    rfl
  obtain ⟨W,_,g,h,b,E,rfl,rfl,ha⟩ := hc i j e s t he
  exact A.agrees ha b

theorem gluing (hc : A.LocalAgreement) : A.Matches A.values ∧
    ∀ L, A.Matches L → ∀ s ∈ A.support, L s = A.values s :=
  ⟨A.local_eq (A.compatible hc), fun _ h => A.unique h (A.local_eq (A.compatible hc))⟩

end Sections

end Descent
end SharpPeriods.LocalPeriods
