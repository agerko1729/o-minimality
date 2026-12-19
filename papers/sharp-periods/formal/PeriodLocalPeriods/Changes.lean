module

public import PeriodLocalPeriods.Strata
public import PeriodSchemes.Overlap
public import PeriodSchemes.Displayed
public import PeriodCech.RegularGraph

@[expose] public section

/-!
# Semialgebraic parameter incidence in arbitrary affine charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Regular changes of chart in real coordinates -/

section Regular

open SharpLN.LN Boxes Stokes.Description
open scoped AffineRings
namespace Patch

variable {S : Space} (U V : Patch S) [IsOpenImmersion U.enter.left] [IsOpenImmersion V.enter.left]
  (E : AffineRings.Affine U.ring) (F : AffineRings.Affine V.ring)

abbrev chart : Chart S := ⟨U.ring,U.enter⟩

def relation := (U.chart.changes V.chart E F).real.graph

theorem described : Described (· ∈ U.relation V E F) := by
  let P := U.chart.changes V.chart E F
  obtain ⟨a,ha⟩ := Finite.exists_le (fun z : Fin P.count × Fin F.number => ((P.piece z.1).num z.2).totalDegree)
  obtain ⟨b,hb⟩ := Finite.exists_le (fun i => (P.piece i).den.totalDegree)
  let c := P.count+a+b
  have h : P.Bounded c := ⟨by unfold c; omega,fun i j => (ha (i,j)).trans (by unfold c; omega),
    fun i => (hb i).trans (by unfold c; omega)⟩
  obtain ⟨d,hd⟩ := E.described ⊥
  have hl : Triangulating.Low (d+c+c) 0 (· ∈ Cech.realSet (Schemes.values E ⊥)) := by
    rw [values_real]
    exact Triangulating.Low.of_signs hd (Cycles.Size.Fits.start (by omega))
  exact ⟨_,P.real.tests (h.real (Cycles.Size.Fits.start (by omega))) hl⟩

def point (x : Displayed E) : U.parameter := specMap (unframe E x)

omit [IsOpenImmersion U.enter.left] in
theorem slot_point (x : Displayed E) : atSlot (U.point E x) E = x.val := by
  change E.store (algebraMapOf (specMap (unframe E x))) = _
  rw [show algebraMapOf (specMap (unframe E x)) = unframe E x from affineEquiv.left_inv _,store_unframe]

omit [IsOpenImmersion U.enter.left] in
theorem point_surjective : Function.Surjective (U.point E) := by
  intro y
  let x := algebraMapOf y
  refine ⟨display E x,?_⟩
  rw [point,show unframe E (display E x) = x from (displayHomeo E).left_inv _]
  exact spec_recover _

theorem relation_iff (x : RealSpace E.dim) (y : RealSpace F.dim) :
    Fin.append x y ∈ U.relation V E F ↔ ∃ u v, atSlot u E = x ∧ atSlot v F = y ∧ U.base u = V.base v := by
  have he (s : Displayed E) (t : Displayed F) :
      (U.chart.changes V.chart E F).real.relation s t ↔ U.base (U.point E s) = V.base (V.point F t) := by
    rw [Cech.ComplexMap.real_iff,← coords_unframe E s,← coords_unframe F t]
    exact Chart.identifies _ _ _ _ _ _
  change (∃ (s : Displayed E) (t : Displayed F), _ ∧ s.val = initial _ ∧ t.val = suffix _) ↔ _
  simp only [initial_append,suffix_append]
  constructor
  · rintro ⟨s,t,h,rfl,rfl⟩
    exact ⟨U.point E s,V.point F t,U.slot_point E s,V.slot_point F t,(he _ _).mp h⟩
  rintro ⟨u,v,hu,hv,h⟩
  obtain ⟨s,rfl⟩ := U.point_surjective E u
  obtain ⟨t,rfl⟩ := V.point_surjective F v
  exact ⟨s,t,(he _ _).mpr h,(U.slot_point E s).symm.trans hu,(V.slot_point F t).symm.trans hv⟩

end Patch

end Regular

/-! ## Moving the incidence to another affine chart -/

section Parameters

open SharpLN.LN Boxes Volumes Stokes.Description

/-- Coordinates in an affine open of the parameter space,
independent of the family of scheme pairs. -/
structure Frame (S : Space) where
  patch : Patch S
  [opened : IsOpenImmersion patch.enter.left]
  frame : AffineRings.Affine patch.ring

attribute [instance] Frame.opened

namespace Frame

variable {S : Space} (P Q : Frame S) {b : ℕ} {D : Set (RealSpace b)} (u : C(D,Point S))

abbrev slots := P.frame.dim

def incidence := {y : RealSpace (b+P.slots) | ∃ h : initial y ∈ D, ∃ t,
  atSlot t P.frame = suffix y ∧ P.patch.base t = u ⟨initial y,h⟩}

def move (X : Set (RealSpace (b+P.slots))) := {y : RealSpace (b+Q.slots) | ∃ t : RealSpace P.slots,
  Fin.append (initial y) t ∈ X ∧ Fin.append t (suffix y) ∈ P.patch.relation Q.patch P.frame Q.frame}

theorem transfer {X : Set (RealSpace (b+P.slots))} (hX : Described (· ∈ X)) :
    Described (· ∈ P.move Q X) := by
  have h := P.patch.described Q.patch P.frame Q.frame
  exact Described.ex (fun hx ht =>
    (hX.pull ((Tuple.copy ((Copy.left b Q.slots).comp hx)).append ht)).both
      (h.pull (ht.append (Tuple.copy ((Copy.right b Q.slots).comp hx)))))

theorem inside {X : Set (RealSpace (b+P.slots))} (hX : X ⊆ P.incidence u) :
    P.move Q X ⊆ Q.incidence u := by
  rintro y ⟨t,ht,hr⟩
  obtain ⟨a,b',ha,hb,h⟩ := (P.patch.relation_iff Q.patch P.frame Q.frame t _).mp hr
  obtain ⟨hx,s,hs,he⟩ := hX ht
  simp only [initial_append,suffix_append] at hx hs he
  have e : a = s := (coordinates_embedding P.frame).injective (ha.trans hs.symm)
  exact ⟨hx,b',hb,h.symm.trans (e ▸ he)⟩

end Frame

end Parameters

/-! ## Cut tests by strict signs -/

section Quantifiers

open SharpLN.LN Boxes Volumes
variable {α : Type} {m : ℕ}

def Determines (t : Finset (RPoly m)) (V : Set (RealSpace m)) (l : RealSpace m → α) :=
  ∀ x y, Agrees t x y → (x ∈ V ↔ y ∈ V) ∧ (x ∈ V → l y = l x)

theorem Determines.cuts {t : Finset (RPoly m)} {V : Set (RealSpace m)} {l : RealSpace m → α}
    (h : Determines t V l) : CutDomain t V l := fun x y he => h x y (fun q hq => (he.signs q hq).1)

theorem determines {r : ℕ} {s : Finset (RPoly (m+r))} {V : Set (RealSpace m)} {l : RealSpace m → α}
    (h : CutDomain s V l) : ∃ t, Determines t V l := by
  obtain ⟨T,ht,_⟩ := SignTower.build _ (listBound_of_budget s)
  refine ⟨doubled (T.tests m),fun x y he => ?_⟩
  have hq : y ∈ SharpLN.Delineation.region (T.tests m) x := by
    intro p hp
    have hu := he p (Finset.mem_union_left _ hp)
    have hv := he (-p) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
    simp only [MvPolynomial.eval_neg,neg_pos] at hv
    grind
  exact h x y (fun f hf => T.invariant f (hf.trans ht) _ _ hq)

end Quantifiers

/-! ## A choice of affine cover suffices -/

section Changes

open SharpLN.LN Boxes Volumes Stokes.Description

variable {S : Space} {b : ℕ} {D : Set (RealSpace b)} (u : C(D,Point S)) {α : Type} (l : RealSpace b → α)

/-- Chartwise semialgebraicity of a parameterization and
its cuts. The input atlas need not be adapted to any
cohomology section or even to the family. -/
def Semialgebraic : Prop := ∃ (I : Type) (_ : Fintype I) (P : I → Frame S),
  (∀ x : D, ∃ i, u x ∈ range (P i).patch.base) ∧
  ∀ i, ∃ (r : ℕ) (s : Finset (RPoly (b+(P i).slots+r))), CutDomain s ((P i).incidence u) (l ∘ initial)

variable {u l}

theorem Semialgebraic.any_frame (h : Semialgebraic u l) (Q : Frame S) :
    ∃ t : Finset (RPoly (b+Q.slots)), Determines t (Q.incidence u) (l ∘ initial) := by
  obtain ⟨I,hI,P,hP,hc⟩ := h
  let _ := hI
  choose r s hs using hc
  choose t ht using fun i => determines (hs i)
  let J := Σ i, Pattern.Code (t i)
  let R := fun j : J => (P j.1).incidence u ∩ Pattern.piece (t j.1) j.2
  let T := fun j : J => (P j.1).move Q (R j)
  have hT (j : J) : Described (· ∈ T j) :=
    (P j.1).transfer Q ((described_of_cuts (hs j.1)).both (Pattern.described _ _))
  have hU (y) : y ∈ Q.incidence u ↔ ∃ j, y ∈ T j := by
    constructor
    · rintro ⟨hy,v,hv,he⟩
      obtain ⟨i,w,hw⟩ := hP ⟨_,hy⟩
      let x := atSlot w (P i).frame
      let j : J := ⟨i,Pattern.signs (t i) (Fin.append (initial y) x)⟩
      refine ⟨j,x,⟨?_,rfl⟩,((P i).patch.relation_iff Q.patch _ _ x _).mpr ⟨w,v,rfl,hv,hw.trans he.symm⟩⟩
      change ∃ h, ∃ z, _ = suffix (Fin.append (initial y) x) ∧ _ = _
      simp only [initial_append,suffix_append]
      exact ⟨hy,w,rfl,hw⟩
    exact fun ⟨j,hj⟩ => (P j.1).inside Q u inter_subset_left hj
  have hL (j : J) (x y) (hx : x ∈ T j) (hy : y ∈ T j) : l (initial y) = l (initial x) := by
    obtain ⟨a,⟨ha,ha'⟩,_⟩ := hx
    obtain ⟨c,⟨_,hc'⟩,_⟩ := hy
    have he := (ht j.1 _ _ (Pattern.uniform _ _ _ ha' _ hc')).2 ha
    simpa only [Function.comp_apply,initial_append] using he
  obtain ⟨a,ha⟩ := Pattern.simultaneous hT
  refine ⟨a,fun x y he => ⟨(hU x).trans ((exists_congr (fun i => ha i _ _ he)).trans (hU y).symm),fun hx => ?_⟩⟩
  obtain ⟨j,hj⟩ := (hU _).mp hx
  exact hL j _ _ hj ((ha j _ _ he).mp hj)

end Changes
end SharpPeriods.LocalPeriods
