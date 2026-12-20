module

public import PeriodTubular.Retraction

@[expose] public section

/-!
# Reading the jump by restriction of classes from the tube
-/

namespace SharpPeriods.Tubular

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## The fiber isomorphism by excision and two slit charts
-/

section tThom

open Tube Triangulating Cochains
namespace Context
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : X → ℂ × Y} {m : ℕ}
  {F : Frame X m} (C : Context F q)

theorem excision : Bijective C.square.cone.h := by
  apply C.square.excision
  have ho : IsOpen (fiber q)ᶜ := (isClosed_eq C.cont.fst continuous_const).isOpen_compl
  have hc : univ ⊆ (fiber q)ᶜ ∪ C.U := by
    intro x _
    by_cases h : x ∈ fiber q
    · exact .inr (C.chart.contains h)
    · exact .inl h
  exact mayer_bijective F.map (show C.V ⊆ (fiber q)ᶜ from fun _ h => h.2)
    (sdiff_subset : C.V ⊆ C.U) (subset_univ _) (subset_univ _) (fun _ h => ⟨h.2,h.1⟩) hc
    (ho.preimage (Cycles.Chains.incl _).continuous) (C.chart.isOpen.preimage (Cycles.Chains.incl _).continuous)

def excise := LinearEquiv.ofBijective C.square.cone.h C.excision

def thom : central F q ≃ₗ[ℂ] (restriction F q).cone.H :=
  C.normal.iso.trans C.excise.symm

abbrev slits := Map.product (cochains F (C.W slitPlus)) (cochains F (C.W slitMinus))

variable (z : (restriction F q).cone.Z)

theorem primitives : ∃ (c : (cochains F C.U).E) (u : C.slits.E),
    (cochains F C.U).d c = C.onTube.f z.val.1 ∧
    C.slits.d u = C.both.f (C.onPuncture.f z.val.2 - C.p.f c) :=
  C.normal.primitives (C.square.cone.z z)

variable (c : (cochains F C.U).E) (u : C.slits.E)
  (hc : (cochains F C.U).d c = C.onTube.f z.val.1)
  (hu : C.slits.d u = C.both.f (C.onPuncture.f z.val.2 - C.p.f c))

include hu in
theorem closed : C.delta.f u ∈ (cochains F C.I).Z := C.normal.closed (C.square.cone.z z) c u hu

include hc hu in
theorem compute :
    C.thom (C.read ((cochains F C.I).cls ⟨C.delta.f u,C.closed z c u hu⟩)) = (restriction F q).cone.cls z := by
  apply C.excise.injective
  rw [thom,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact C.normal.computes (C.square.cone.z z) c u hc hu

end Context

end tThom

/-!
## Reading the jump by restriction of classes from the tube
-/

section tCenter

open Tube Triangulating Cochains
namespace Context
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : X → ℂ × Y} {m : ℕ}
  {F : Frame X m} (C : Context F q)

abbrev centerMap := cut F.map C.chart.contains
abbrev slice (s : Set ℂ) := cut F.map (show C.W s ⊆ C.U from fun _ h => h.1)

theorem center_eq (x) : C.centerMap.h (C.whole x) = x := by
  let u := C.base.open' C.chart.isOpen
  let v := C.center.captures
  rw [centerMap,← induced_cut v u C.chart.contains]
  change induced v u _ (induced u v C.chart.equivalence.toFun x) = _
  rw [← induced_comp,show Cochains.inclusion C.chart.contains = C.chart.equivalence.invFun from
    ContinuousMap.ext fun y => (C.chart.inverse y).symm,induced_homotopic v v C.chart.equivalence.right_inv]
  apply (identify v).injective
  rw [induces,global_id]

theorem read_slice {s : Set ℂ} (a : Sector s) (x) :
    (C.sector a).symm ((C.slice s).h x) = C.centerMap.h x := by
  obtain ⟨y,rfl⟩ := C.whole.surjective x
  rw [slice,C.fromTube a,C.center_eq,LinearEquiv.symm_apply_apply]

theorem read_tube (v : (cochains F C.I).H) (x y : (cochains F C.U).H)
    (ha : C.up.h v = (C.slice upper).h x) (hb : C.down.h v = (C.slice lower).h y) :
    C.read v = C.centerMap.h (x-y) := by
  rw [C.read_eq,ha,hb,C.read_slice,C.read_slice,map_sub]
end Context

def Claims : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {m : ℕ}
    (F : Frame X m) (q : X → ℂ × Y), IsLocalHomeomorph q →
    Describes F univ → Describes F (fiber q) → ∃ C : Context F q,
      ∀ z : (restriction F q).cone.Z, ∃ (c : (cochains F C.U).E) (u : C.slits.E),
        ∃ (_ : (cochains F C.U).d c = C.onTube.f z.val.1)
          (hu : C.slits.d u = C.both.f (C.onPuncture.f z.val.2 - C.p.f c)),
          C.thom (C.read ((cochains F C.I).cls ⟨C.delta.f u,C.closed z c u hu⟩)) =
            (restriction F q).cone.cls z

theorem verified : Claims := by
  intro X Y _ _ m F q h hb hc
  obtain ⟨T⟩ := Tube.construct q h
  let C : Context F q := ⟨T,h.continuous,hb,hc⟩
  refine ⟨C,fun z => ?_⟩
  obtain ⟨c,u,e,f⟩ := C.primitives z
  exact ⟨c,u,e,f,C.compute z c u e f⟩

end tCenter

end
end SharpPeriods.Tubular
