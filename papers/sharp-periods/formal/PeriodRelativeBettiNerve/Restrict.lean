module

public import PeriodRelativeBettiNerve.Window

@[expose] public section

/-!
# Identifying supported chains with those of a restricted diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory Cycles.Chains

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) (U : Set Y)

abbrev res : Object where
  X i := TopCat.of ↥(p.p i ⁻¹' U)
  face i j := ⟨fun z => ⟨D.face i j z.val,(congrArg (· ∈ U) (p.law _ _ _)).mpr z.2⟩,
    ((D.face i j).continuous.comp continuous_subtype_val).subtype_mk _⟩
  law i j l h z := Subtype.ext (D.law i j l h z.1)

def incl : (p.res U).Hom D := ⟨fun i => Cycles.Chains.incl (p.p i ⁻¹' U),fun _ _ _ => rfl⟩

theorem incl_inj : Function.Injective (p.incl U).map := fun _ _ h => funext fun i => funext fun j =>
  map_injective (Cycles.Chains.incl (p.p i ⁻¹' U)) Subtype.val_injective j (congr_fun (congr_fun h i) j)

theorem incl_window (x : (p.res U).chains.V) : (p.incl U).map x ∈ p.window U := by
  intro i j
  rw [← mapping_range]
  exact ⟨x i j,rfl⟩

theorem restrict {k : ℤ} {z : D.chains.V} (hz : z ∈ D.chains.grade k) (hu : z ∈ p.window U) :
    ∃ a ∈ (p.res U).chains.grade k, (p.incl U).map a = z := by
  choose c hc using fun i j => (mapping_range _ _).ge (hu i j)
  refine ⟨c,fun i j e => ?_,funext fun i => funext fun j => hc i j⟩
  apply map_injective (Cycles.Chains.incl (p.p i ⁻¹' U)) Subtype.val_injective j
  rw [hc,hz i j e,map_zero]

theorem res_iff : (p.res U).Exact ↔ p.exactOn U := by
  let f := (p.incl U).map
  constructor
  · rintro h k z hz hu
    obtain ⟨a,ha,rfl⟩ := p.restrict U hz.1 hu
    have he : (p.res U).chains.d a = 0 := p.incl_inj U ((f.commutes a).symm.trans (hz.2.trans f.zero.symm))
    obtain ⟨b,hb,hd⟩ := h k ⟨ha,he⟩
    exact ⟨f b,f.graded hb,p.incl_window U b,(f.commutes _).trans (congrArg f hd)⟩
  intro h k x hx
  obtain ⟨b,hb,hu,hd⟩ := h k _ (f.cycle hx) (p.incl_window U x)
  obtain ⟨a,ha,rfl⟩ := p.restrict U hb hu
  exact ⟨a,ha,p.incl_inj U ((f.commutes a).symm.trans hd)⟩

end Over

end SharpPeriods.Hyperdescent
