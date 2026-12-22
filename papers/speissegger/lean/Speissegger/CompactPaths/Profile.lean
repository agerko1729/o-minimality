module

public import Speissegger.Question
public import DulacOmin.Source
public import Speissegger.Frechet.Logic
public import Speissegger.CompactPaths.Monotone

/-! # A definable family containing an oriented parametrization -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths
open Question

set_option autoImplicit false

abbrev I := Icc (0:ℝ) 1
abbrev Path := ℝ → Space

/-- Only parameters actually used to read a path need have
single-valued fibres on the unit interval. -/
structure Profiles where
  Par : Type
  [group : NormedAddCommGroup Par]
  [space : NormedSpace ℝ Par]
  [finite : FiniteDimensional ℝ Par]
  graph : Set (Par × ℝ × Space)
  defined : Definable sourceAtoms graph

attribute [instance] Profiles.group Profiles.space Profiles.finite

namespace Profiles

variable (Q : Profiles)

def Reads (a : Q.Par) (γ : Path) := ∀ s ∈ I, ∀ z, (a,s,z) ∈ Q.graph ↔ γ s = z

def Has (γ : Path) := ∃ a, Q.Reads a γ

def rises (e : Space →L[ℝ] ℝ) : Set (Q.Par × ℝ) :=
  {w | ∀ u, w.2 < u → ∃ p : ℝ × Space × Space, w.2 < p.1 ∧ p.1 < u ∧ p.1 < 1 ∧
    (w.1,w.2,p.2.1) ∈ Q.graph ∧ (w.1,p.1,p.2.2) ∈ Q.graph ∧ e p.2.1 ≤ e p.2.2}

theorem rises_definable (e : Space →L[ℝ] ℝ) : Definable sourceAtoms (Q.rises e) := by
  let x := DefMap.var (T := sourceAtoms) (X := ((Q.Par × ℝ) × ℝ) × (ℝ × Space × Space))
  let a := x.fst.fst.fst
  let s := x.fst.fst.snd
  let v := x.snd.fst
  let p := x.snd.snd.fst
  let q := x.snd.snd.snd
  have hp := (a.pair (s.pair p)).test Q.defined
  have hq := (a.pair (v.pair q)).test Q.defined
  have he := Frechet.def_le (p.map (DefMap.linear e)) (q.map (DefMap.linear e))
  have ht := (s.less v).inter ((v.less x.fst.snd).inter
    ((v.less (DefMap.const 1)).inter (hp.inter (hq.inter he))))
  let y := DefMap.var (T := sourceAtoms) (X := (Q.Par × ℝ) × ℝ)
  exact ((y.fst.snd.less y.snd).imp ht.ex).every

variable {Q} {a : Q.Par} {γ : Path}

theorem Reads.rises (h : Q.Reads a γ) (e : Space →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (a,t) ∈ Q.rises e ↔ Rises (e ∘ γ) t := by
  have ht' := Ioo_subset_Icc_self ht
  constructor
  · intro hr u hu
    obtain ⟨⟨v,p,q⟩,hl,hv,h₁,hp,hq,he⟩ := hr u hu
    have hv' : v ∈ I := ⟨(ht.1.trans hl).le,h₁.le⟩
    exact ⟨v,⟨hl,hv⟩,by rw [Function.comp_apply,Function.comp_apply,(h t ht' _).mp hp,(h v hv' _).mp hq]; exact he⟩
  intro hr u hu
  obtain ⟨v,hv,he⟩ := hr (min u 1) (lt_min hu ht.2)
  have hv₁ : v < 1 := hv.2.trans_le (min_le_right _ _)
  exact ⟨(v,γ t,γ v),hv.1,hv.2.trans_le (min_le_left _ _),hv₁,
    (h t ht' _).mpr rfl,(h v ⟨(ht.1.trans hv.1).le,hv₁.le⟩ _).mpr rfl,he⟩

end Profiles
end Speissegger.CompactPaths
