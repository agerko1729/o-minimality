module

public import Speissegger.CompactPaths.Code
public import Speissegger.CompactPaths.Meter

/-! # Definable families of uniformly Lipschitz representatives -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths.Profiles
open Question

set_option autoImplicit false

variable (Q : Profiles)

abbrev Params := Q.Par × Plane × Space × Plane

def stretched : Set (Q.Params × ℝ × Space) :=
  {w | ∃ t, t ∈ Icc w.1.2.1.1 w.1.2.1.2 ∧ (w.1.1,t,w.2.2) ∈ Q.graph ∧
    t + dot w.1.2.2.1 w.2.2 = w.1.2.2.2.1 + w.2.1*w.1.2.2.2.2}

theorem stretched_defined : Definable sourceAtoms Q.stretched := by
  let w := DefMap.var (T := sourceAtoms) (X := (Q.Params × ℝ × Space) × ℝ)
  let p := w.fst.fst
  let x := w.fst.snd.fst
  let t := w.snd
  let z := w.fst.snd.snd
  let c := p.snd.snd.fst
  let d := p.snd.snd.snd
  have hm := ((c.fst.fst.smul z.fst.fst).add (c.fst.snd.smul z.fst.snd)).add (c.snd.smul z.snd)
  have hi := (Frechet.def_le p.snd.fst.fst t).inter (Frechet.def_le t p.snd.fst.snd)
  have hr := (p.fst.pair (t.pair z)).test Q.defined
  exact (hi.inter (hr.inter (Frechet.def_eq (t.add hm) (d.fst.add (x.smul d.snd))))).ex

def stretch : Profiles := ⟨Q.Params,Q.stretched,Q.stretched_defined⟩

theorem straight {γ : Path} (h : Q.Has γ) {a b : ℝ}
    (hs : Straight γ a b) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : ContinuousOn γ I) (hr : MapsTo γ I sphere) :
    Q.stretch.Describes 7 γ a b := by
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha hb
  obtain ⟨c,d,r,g,hg,hp,he⟩ := hs.stretch hab ha hb (hc.mono hsub) (fun _ ht => hr (hsub ht))
  obtain ⟨u,hu⟩ := h
  refine ⟨g,hg,⟨(u,(a,b),c,d,r),fun x hx z => ?_⟩,hp⟩
  constructor
  · rintro ⟨t,ht,hz,hvalue⟩
    have hz' := (hu t (hsub ht) z).mp hz
    have heq : g x = t := (he x hx t ht).mpr (by rw [hz']; exact hvalue)
    exact (congrArg γ heq).trans hz'
  rintro rfl
  exact ⟨g x,hg.maps hx,(hu _ (hsub (hg.maps hx)) _).mpr rfl,(he _ hx _ (hg.maps hx)).mp rfl⟩

theorem bounded : ∃ (R : Profiles) (K : ℝ), 0 < K ∧ ∀ γ : Path, Q.Has γ →
    ContinuousOn γ I → MapsTo γ I sphere → R.Describes K γ 0 1 := by
  obtain ⟨n,hn⟩ := Q.subdivide
  refine ⟨Q.stretch.iterate n,2^n*7,by positivity,fun γ h hc hr => ?_⟩
  exact realize (hn γ h hc) zero_lt_one (fun _ _ ha hab hb hs => Q.straight h hs hab ha hb hc hr)

end Speissegger.CompactPaths.Profiles
