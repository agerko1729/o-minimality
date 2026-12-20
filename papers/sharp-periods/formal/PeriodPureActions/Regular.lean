module

public import PeriodPureActions.Glue

@[expose] public section

/-! # Compatible affine covers and naturality for arbitrary regular maps -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes
variable {X Y : Space} (a : X ⟶ Y)

abbrev Layout := {z : Chart X × Chart Y // MapsTo a.left z.1.support z.2.support}

theorem supporting (U : X.left.Opens) (h : IsAffineOpen U) : ∃C : Chart X,C.support = U :=
  ⟨Chart.ofSpec _ h.fromSpec,h.range_fromSpec⟩

theorem local_chart (x : X.left) (C : Chart Y) (hx : a.left x ∈ C.support) :
    ∃z : Layout a,x ∈ z.val.1.support := by
  let U : X.left.Opens := ⟨a.left ⁻¹' C.support,C.support_open.preimage a.left.continuous⟩
  have h : x ∈ U := hx
  obtain ⟨V,hv,u,v⟩ := exists_isAffineOpen_mem_and_subset h
  obtain ⟨D,he⟩ := supporting V hv
  refine ⟨⟨(D,C),?_⟩,?_⟩
  · intro z e; exact v (he.subset e)
  exact he.superset u

theorem source (x : X.left) : ∃z : Layout a,x ∈ z.val.1.support :=
  local_chart a x (Chart.above (a.left x)) (Chart.above_mem _)

theorem destination (y : Y.left) : ∃z : Layout a,y ∈ z.val.2.support := by
  obtain ⟨D,hD⟩ := supporting _ (isAffineOpen_bot X.left)
  have e : D.support = ∅ := hD
  refine ⟨⟨(D,Chart.above y),fun _ h => (e.subset h).elim⟩,Chart.above_mem _⟩

theorem select {ι : Type*} {X : Space} [CompactSpace X.left] (C : ι → Chart X)
    (h : ∀x : X.left,∃i,x∈(C i).support) : ∃s : Finset ι,∀x : X.left,∃i∈s,x∈(C i).support := by
  obtain ⟨s,e⟩ := isCompact_univ.elim_finite_subcover (fun i => (C i).support)
    (fun i => (C i).support_open) (fun x _ => mem_iUnion.mpr (h x))
  refine ⟨s,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (e (mem_univ x))
  exact ⟨i,hi,hx⟩

theorem compatible [CompactSpace X.left] [CompactSpace Y.left] :
    ∃m,∃C : Cover X m,∃ D : Cover Y m,∀i,MapsTo a.left (C.chart i).support (D.chart i).support := by
  obtain ⟨s,hs⟩ := select (fun z : Layout a => z.val.1) (source a)
  obtain ⟨t,ht⟩ := select (fun z : Layout a => z.val.2) (destination a)
  let U := s ∪ t
  let e := Fintype.equivFin U
  let c i := (e.symm i).val
  have g (x : X.left) : ∃i,x ∈ (c i).val.1.support := by
    obtain ⟨u,hv,hw⟩ := hs x
    refine ⟨e ⟨u,Finset.mem_union_left _ hv⟩,?_⟩
    simpa only [c,Equiv.symm_apply_apply] using hw
  have h (y : Y.left) : ∃i,y ∈ (c i).val.2.support := by
    obtain ⟨u,hv,hw⟩ := ht y
    refine ⟨e ⟨u,Finset.mem_union_right _ hv⟩,?_⟩
    simpa only [c,Equiv.symm_apply_apply] using hw
  exact ⟨_,⟨fun i => (c i).val.1,g⟩,⟨fun i => (c i).val.2,h⟩,fun i => (c i).prop⟩

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


open Schemes
variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space} {p : X ⟶ affine K} {b : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {f : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (a : CoverMap p b C q f D u) (T : Regions C b) (U : Regions D f)
  {k : ℕ} {j : ℤ}

variable {r : ℕ} {A : Cover X r} {B : Cover Z r} (c : CoverMap p b A q f B u)
  (e : a.proj = c.proj) (s : Point (affine L))

include e

theorem same_fiber : a.fiberMorphism s = c.fiberMorphism s := by
  simp only [CoverMap.fiberMorphism,e]

theorem same_pair : a.onPair s = c.onPair s := by
  simp only [CoverMap.onPair,same_fiber a c e s]

theorem same_map (t : Point (affine K)) (l : CoverMap.target (u:=u) s = t) :
    mapPair a s t l = mapPair c s t l := by
  subst t
  exact same_pair a c e s

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes
variable {X Y Z W : Space}
    {p : X ⟶ affine ℂ} {b : Y ⟶ X}
    {q : Z ⟶ affine ℂ} {f : W ⟶ Z}

theorem independent {l m : ℕ} {A : Cover X l} {B : Cover Z l} {C : Cover X m} {D : Cover Z m}
    (a : CoverMap p b A q f B (AlgHom.id ℂ ℂ)) (c : CoverMap p b C q f D (AlgHom.id ℂ ℂ))
    (e : a.proj = c.proj) : mapPair a origin origin target = mapPair c origin origin target :=
  same_map a c e origin origin target

structure Regular (p : X ⟶ affine ℂ) (b : Y ⟶ X) (q : Z ⟶ affine ℂ) (f : W ⟶ Z) where
  main : Z ⟶ X
  marked : W ⟶ Y
  pair : f ≫ main = marked ≫ b

namespace Regular
variable (r : Regular p b q f)

structure Named where
  count : ℕ
  target : Cover X count
  domain : Cover Z count
  map : CoverMap p b target q f domain (AlgHom.id ℂ ℂ)
  agrees : map.proj = r.main

variable [CompactSpace X.left] [CompactSpace Z.left]

theorem names : Nonempty (Named r) := by
  obtain ⟨m,D,C,e⟩ := compatible r.main
  exact ⟨m,C,D,⟨r.main,r.marked,point_unique _ _,r.pair,e⟩,rfl⟩

def pairMap : Schemes.actual q f origin ⟶ Schemes.actual p b origin :=
  mapPair r.names.some.map origin origin target

theorem computes {m : ℕ} {C : Cover X m} {D : Cover Z m}
    (a : CoverMap p b C q f D (AlgHom.id ℂ ℂ)) (t : a.proj=r.main) :
    r.pairMap = mapPair a origin origin target :=
  independent r.names.some.map a (r.names.some.agrees.trans t.symm)

abbrev pull (k : ℕ) := RelativeBetti.pull k r.pairMap

theorem integral (k : ℕ) : MapsTo (r.pull k) (PureAtlas.integral p b k) (PureAtlas.integral q f k) :=
  fun _ e => RelativeBetti.integral_pull k r.pairMap e

variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [IsClosedImmersion f.left] [Smooth q.left] [Smooth (f ≫ q).left] [IsSeparated q.left]

theorem filtered (k : ℕ) (j : ℤ) :
    PureFibers.canonical p b k j ≤ (PureFibers.canonical q f k j).comap (r.pull k) :=
  filtered_map r.names.some.map k j

end Regular
end SharpPeriods.PureActions
