module

public import PeriodCochains.Homotopy
public import PeriodCochains.Product
public import PeriodTube.Theorem
public import PeriodTubular.Cone

@[expose] public section

/-!
# Identifying the two components of the overlap
-/

namespace SharpPeriods.Tubular

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## The diagonal and the two halves of the overlap
-/

section tBand

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
  {A B L R D : AlgebraicBundleLine.Complex K 0}
  (p : Map A B) (s : Map B L) (t : Map B R) (u : Map L D) (v : Map R D)

theorem pair_apply (x) : Map.both L R ((s.pair t).h x) = (s.h x,t.h x) := by
  obtain ⟨a,rfl⟩ := B.onto x
  rfl

theorem diff_apply (x) : (u.difference v).h x = u.h (Map.both L R x).1 - v.h (Map.both L R x).2 := by
  obtain ⟨a,rfl⟩ := (Map.product L R).onto x
  change D.cls _ = D.cls _ - D.cls _
  rw [← map_sub]
  rfl

def jump (e : D.H ≃ₗ[K] E × E) := ((LinearMap.fst K E E) - LinearMap.snd K E E).comp e.toLinearMap

variable (a : E ≃ₗ[K] A.H) (l : E ≃ₗ[K] L.H) (r : E ≃ₗ[K] R.H) (e : D.H ≃ₗ[K] E × E)

theorem disk (eq : ∀ x, (u.difference v).f ((s.pair t).f x) = 0)
    (mv : Bijective ((u.difference v).include' (s.pair t) eq).h)
    (hl : ∀ x, s.h (p.h (a x)) = l x) (hr : ∀ x, t.h (p.h (a x)) = r x)
    (hu : ∀ x, e (u.h (l x)) = (x,x)) (hv : ∀ x, e (v.h (r x)) = (x,x)) :
    Disk p (s.pair t) (u.difference v) (jump e) := by
  let f := (s.pair t).h.comp p.h
  let g := (u.difference v).h
  let m := (LinearEquiv.ofBijective (Map.both L R) (Map.both_bijective L R)).trans
    (l.symm.prodCongr r.symm)
  have hf (x) : m (f (a x)) = (x,x) := by
    change (l.symm.prodCongr r.symm) (Map.both L R ((s.pair t).h (p.h (a x)))) = _
    rw [pair_apply,hl,hr]
    exact Prod.ext (l.symm_apply_apply _) (r.symm_apply_apply _)
  have hg (x) : e (g x) = ((m x).1 - (m x).2,(m x).1 - (m x).2) := by
    have h₁ : e (u.h (Map.both L R x).1) = ((m x).1,(m x).1) := by
      rw [← l.apply_symm_apply (Map.both L R x).1,hu]; rfl
    have h₂ : e (v.h (Map.both L R x).2) = ((m x).2,(m x).2) := by
      rw [← r.apply_symm_apply (Map.both L R x).2,hv]; rfl
    rw [show g x = _ from diff_apply u v x,map_sub,h₁,h₂]; rfl
  refine ⟨eq,mv,?_,?_,?_,?_⟩
  · intro x y h
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    have h' := (hf x).symm.trans ((congrArg m h).trans (hf y))
    exact congrArg a (congrArg Prod.fst h')
  · intro x hx
    have h' : (m x).1 = (m x).2 := sub_eq_zero.mp (congrArg Prod.fst
      ((hg x).symm.trans ((congrArg e hx).trans (map_zero e))))
    exact ⟨a (m x).1,m.injective ((hf _).trans (Prod.ext rfl h'))⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change (e (g x)).1 - (e (g x)).2 = 0
      rw [hg,sub_self]
    · intro x hx
      have he : (e x).1 = (e x).2 := sub_eq_zero.mp hx
      obtain ⟨y,hy⟩ := m.surjective ((e x).1,0)
      refine ⟨y,e.injective ?_⟩
      change e (g y) = e x
      rw [hg,hy,sub_zero]
      exact Prod.ext rfl he
  · intro x
    obtain ⟨y,hy⟩ := e.surjective (x,0)
    exact ⟨y,by change (e y).1 - (e y).2 = _; rw [hy,sub_zero]⟩

end tBand

/-!
## Retraction on the tube and each slit or half-disc
-/

section tTube

open Tube Triangulating Cochains
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : X → ℂ × Y} {m : ℕ}

abbrev cochains (F : Frame X m) (U : Set X) := (active F.map U).total

abbrev restriction (F : Frame X m) (q : X → ℂ × Y) :=
  cut F.map (subset_univ (fiber q)ᶜ)

structure Context (F : Frame X m) (q : X → ℂ × Y) where
  chart : Tube.Chart q
  cont : Continuous q
  base : Describes F univ
  center : Describes F (fiber q)

namespace Context
variable {F : Frame X m} (C : Context F q) {s t : Set ℂ}

abbrev U := C.chart.U
abbrev V := C.U \ fiber q
abbrev W := C.chart.sector
abbrev I := C.W slitPlus ∩ C.W slitMinus
abbrev p := cut F.map (sdiff_subset : C.V ⊆ C.U)
abbrev onTube := cut F.map (subset_univ C.U)
abbrev onPuncture := cut F.map (show C.V ⊆ (fiber q)ᶜ from fun _ h => h.2)
theorem square : Map.Commutes (restriction F q) C.p C.onTube C.onPuncture := fun _ => rfl

theorem open_sector (a : Sector s) : IsOpen (C.W s) := C.chart.sector_open C.cont a.open'

def whole : (cochains F (fiber q)).H ≃ₗ[ℂ] (cochains F C.U).H :=
  LinearEquiv.ofBijective _ (induced_bijective (C.base.open' C.chart.isOpen) C.center.captures C.chart.equivalence)

def sector (a : Sector s) : (cochains F (fiber q)).H ≃ₗ[ℂ] (cochains F (C.W s)).H :=
  LinearEquiv.ofBijective _ (induced_bijective (C.base.open' (C.open_sector a)) C.center.captures (C.chart.sectorEquiv a))

theorem fromTube (a : Sector s) (h : C.W s ⊆ C.U) (x) : (cut F.map h).h (C.whole x) = C.sector a x := by
  let u := C.base.open' C.chart.isOpen
  let v := C.base.open' (C.open_sector a)
  let w := C.center.captures
  rw [← induced_cut v u h]
  change induced v u _ (induced u w C.chart.equivalence.toFun x) = induced v w (C.chart.sectorEquiv a).toFun x
  rw [← induced_comp]
  rfl

theorem fromSector (a : Sector s) (b : Sector t) (h : C.W s ⊆ C.W t) (x) :
    (cut F.map h).h (C.sector b x) = C.sector a x := by
  let u := C.base.open' (C.open_sector b)
  let v := C.base.open' (C.open_sector a)
  let w := C.center.captures
  rw [← induced_cut v u h]
  change induced v u _ (induced u w (C.chart.sectorEquiv b).toFun x) = induced v w (C.chart.sectorEquiv a).toFun x
  rw [← induced_comp]
  rfl

theorem cuts {A B D : Set X} (i : A ⊆ B) (j : B ⊆ D) (v) :
    (cut F.map i).h ((cut F.map j).h v) = (cut F.map (i.trans j)).h v := by
  obtain ⟨x,rfl⟩ := (cochains F D).onto v
  rfl

end Context

end tTube

/-!
## Identifying the two components of the overlap
-/

section tOverlap

open Tube Triangulating Cochains
namespace Context
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : X → ℂ × Y} {m : ℕ}
  {F : Frame X m} (C : Context F q)

theorem leftIn : C.W slitPlus ⊆ C.V := subset_union_left.trans C.chart.cover.le
theorem rightIn : C.W slitMinus ⊆ C.V := subset_union_right.trans C.chart.cover.le
theorem upperIn : C.W upper ⊆ C.I := subset_union_left.trans C.chart.overlap.ge
theorem lowerIn : C.W lower ⊆ C.I := subset_union_right.trans C.chart.overlap.ge

abbrev left := cut F.map C.leftIn
abbrev right := cut F.map C.rightIn
abbrev first := cut F.map (inter_subset_left : C.I ⊆ C.W slitPlus)
abbrev second := cut F.map (inter_subset_right : C.I ⊆ C.W slitMinus)
abbrev up := cut F.map C.upperIn
abbrev down := cut F.map C.lowerIn
abbrev both := C.left.pair C.right
abbrev delta := C.first.difference C.second
abbrev halves := C.up.pair C.down

theorem joined : Bijective C.halves.h :=
  C.halves.bijective (pair_bijective F.map C.upperIn C.lowerIn
    ((C.open_sector above).preimage (Cycles.Chains.incl _).continuous)
    ((C.open_sector below).preimage (Cycles.Chains.incl _).continuous)
    C.chart.overlap.subset C.chart.disjoint)

abbrev central (F : Frame X m) (q : X → ℂ × Y) := (cochains F (fiber q)).H

def split : (cochains F C.I).H ≃ₗ[ℂ] central F q × central F q :=
  ((LinearEquiv.ofBijective C.halves.h C.joined).trans
    (LinearEquiv.ofBijective (Map.both _ _) (Map.both_bijective _ _))).trans
    ((C.sector above).symm.prodCongr (C.sector below).symm)

theorem split_eq (x) : C.split x = ((C.sector above).symm (C.up.h x),(C.sector below).symm (C.down.h x)) :=
  congrArg ((C.sector above).symm.prodCongr (C.sector below).symm) (pair_apply C.up C.down x)

abbrev read := jump C.split

theorem read_eq (x) :
    C.read x = (C.sector above).symm (C.up.h x) - (C.sector below).symm (C.down.h x) := by
  change (C.split x).1 - (C.split x).2 = _
  rw [C.split_eq]

theorem diagonal {s : Set ℂ} (a : Sector s) (i : C.I ⊆ C.W s) (x) :
    C.split ((cut F.map i).h (C.sector a x)) = (x,x) := by
  rw [C.split_eq,up,down,cuts,cuts,C.fromSector above a,C.fromSector below a,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem equal (x) : C.delta.f (C.both.f x) = 0 := by funext n σ; exact sub_self _

theorem normal : Disk C.p C.both C.delta C.read := by
  apply disk _ _ _ _ _ C.whole (C.sector plus) (C.sector minus) C.split C.equal
  · exact mayer_bijective F.map inter_subset_left inter_subset_right C.leftIn C.rightIn
      Subset.rfl C.chart.cover.ge
      ((C.open_sector plus).preimage (Cycles.Chains.incl _).continuous)
      ((C.open_sector minus).preimage (Cycles.Chains.incl _).continuous)
  · intro x
    exact (cuts C.leftIn sdiff_subset _).trans (C.fromTube plus _ _)
  · intro x
    exact (cuts C.rightIn sdiff_subset _).trans (C.fromTube minus _ _)
  · exact C.diagonal plus inter_subset_left
  · exact C.diagonal minus inter_subset_right

end Context

end tOverlap

end
end SharpPeriods.Tubular
