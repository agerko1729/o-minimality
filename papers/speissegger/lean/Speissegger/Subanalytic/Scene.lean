module

public import Speissegger.Subanalytic.Alternatives
public import Speissegger.Prepare.Algebra
public import Speissegger.Terminal.State

@[expose] public section

/-!
# Prepared functions of the parameters and the horizontal coordinate

The coarser filter is made of whole analytically tested patches.
The last coordinate avoids every graph over the base and gives
an order cut above it.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Subanalytic.Phase
open Prepare

variable {α : Type} (U : Generic α)

def place : Place (Point α) := ⟨U.filter,U.tested,U.tested_le⟩

def FromBase (f : Point α → ℝ) :=
  ∃ g, Factor U g ∧ f =ᶠ[U.tested] g ∘ project

variable {U}

theorem FromBase.factor {g : RealAt α} (hg : Factor U g) : FromBase U (g ∘ project) :=
  ⟨g,hg,.rfl⟩

theorem FromBase.tuple {ι : Type} [Fintype ι] {f : Point α → ι → ℝ} {a : ι → ℝ}
    (hf : ∀ i, FromBase U (fun x => f x i)) (ht : Tendsto f U.tested (𝓝 a)) :
    ∃ g, Bounded U g a ∧ f =ᶠ[U.tested] g ∘ project := by
  choose g hg he using hf
  let b := fun x i => g i x
  have hb : f =ᶠ[U.tested] b ∘ project :=
    (eventually_all.mpr he).mono fun x hx => funext hx
  have hs : Tendsto b U.line (𝓝 a) := (ht.congr' hb).mono_left U.tested_le
  exact ⟨b,Bounded.pi (fun i => (hg i).bounded (tendsto_pi_nhds.mp hs i)),hb⟩

def algebra (U : Generic α) : Algebra (place U) where
  mem := FromBase U
  congr hf he := by
    obtain ⟨g,hg,hh⟩ := hf
    exact ⟨g,hg,he.symm.trans hh⟩
  const a := FromBase.factor (Factor.const U a)
  add hf hg := by
    obtain ⟨b,hb,he⟩ := hf
    obtain ⟨c,hc,hk⟩ := hg
    exact ⟨b+c,hb.add hc,he.add hk⟩
  mul hf hg := by
    obtain ⟨b,hb,he⟩ := hf
    obtain ⟨c,hc,hk⟩ := hg
    exact ⟨b*c,hb.mul hc,he.mul hk⟩
  div hf hg := by
    obtain ⟨b,hb,he⟩ := hf
    obtain ⟨c,hc,hk⟩ := hg
    exact ⟨b/c,hb.div hc,he.div hk⟩
  power hf q := by
    obtain ⟨g,hg,he⟩ := hf
    exact ⟨_,hg.absPower q,he.mono fun _ e => congrArg (fun t : ℝ => |t|^(q:ℝ)) e⟩
  comp {_} _ {_} {_} {F} hf ht hF := by
    obtain ⟨g,hg,he⟩ := FromBase.tuple hf ht
    exact ⟨F ∘ g,(hg.comp hF).factor,he.mono fun _ e => congrArg F e⟩
  positive hf hpos := by
    obtain ⟨g,hg,he⟩ := hf
    have hh : ∀ᶠ t in U.line, 0 < g t :=
      (hpos.and (he.filter_mono U.tested_le)).mono fun _ h => lt_of_lt_of_eq h.1 h.2
    filter_upwards [U.from_base.eventually (hg.trace.lift_pos hh),he] with x hx he
    exact lt_of_lt_of_eq hx he.symm
  zero hf hz := by
    obtain ⟨g,hg,he⟩ := hf
    have hh : g =ᶠ[U.line] 0 := (he.filter_mono U.tested_le).symm.trans hz
    exact he.trans (U.from_base.eventually (hg.trace.lift_eq (Factor.const U 0).trace hh))

theorem project_factor {g : RealAt α} (hg : Factor U g) : (algebra U).mem (g ∘ project) :=
  FromBase.factor hg

theorem lift_maps {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Point α → E} {a : E} (hf : (algebra U).Maps f) (ht : Tendsto f U.tested (𝓝 a)) :
    ∃ g, Bounded U g a ∧ f =ᶠ[U.tested] g ∘ project := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨g,hg,he⟩ := FromBase.tuple (f := e ∘ f)
    (fun i => hf ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))
    (e.continuous.continuousAt.tendsto.comp ht)
  refine ⟨e.symm ∘ g,?_,?_⟩
  · simpa only [Function.comp_def,e.symm_apply_apply] using hg.comp (e.symm.analyticAt (e a))
  filter_upwards [he] with x he
  exact (e.symm_apply_apply (f x)).symm.trans (congrArg e.symm he)

def last (x : Point α) := x.2.2

theorem track_last (U : Generic α) : Track U last :=
  (Terminal.State.initial U).track.congr (.of_forall fun x => by simp [Terminal.State.z,
    Terminal.State.initial,last])

theorem cuts (U : Generic α) : Cuts (algebra U) last where
  below hg he := by
    obtain ⟨g,hg,hk⟩ := hg
    have ht : ∀ᶠ x in U.filter, last x < g (project x) :=
      (he.and (hk.filter_mono U.tested_le)).mono fun x h => lt_of_lt_of_eq h.1 h.2
    exact (((track_last U).lift_lt hg.trace.track ht).and hk).mono fun x h =>
      lt_of_lt_of_eq h.1 h.2.symm
  above hg he := by
    obtain ⟨g,hg,hk⟩ := hg
    have ht : ∀ᶠ x in U.filter, g (project x) < last x :=
      (he.and (hk.filter_mono U.tested_le)).mono fun x h => lt_of_eq_of_lt h.2.symm h.1
    exact ((hg.trace.track.lift_lt (track_last U) ht).and hk).mono fun x h =>
      lt_of_eq_of_lt h.2 h.1

theorem distinct (U : Generic α) (f : Point α → ℝ) (hf : (algebra U).mem f) :
    ¬ last =ᶠ[U.filter] f := by
  obtain ⟨g,hg,he⟩ := hf
  let D : Terminal.State U := ⟨g,1,hg,Factor.const U 1,.of_forall fun _ => one_ne_zero⟩
  intro hh
  obtain ⟨x,hx,hn⟩ := ((hh.trans (he.filter_mono U.tested_le)).and
    (D.nonzero.filter_mono U.tested_le)).exists
  apply hn
  change x.2.2 = g (project x) at hx
  simp [Terminal.State.z,D,hx]

end Speissegger.Subanalytic.Phase
