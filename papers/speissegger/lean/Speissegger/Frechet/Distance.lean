module

public import Speissegger.Frechet.FreeSpace

@[expose] public section

/-! # The infimum of uniform distances after oriented reparametrization -/

noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet

variable {Y : Type} [PseudoMetricSpace Y] {p q : ℝ → Y}

def widths (p q : ℝ → Y) : Set ℝ :=
  {e | ∃ f : ℝ → ℝ, ContinuousOn f I ∧ StrictMonoOn f I ∧ f 0 = 0 ∧ f 1 = 1 ∧
    IsGreatest ((fun t => dist (q (f t)) (p t)) '' I) e}

def distance (p q : ℝ → Y) := sInf (widths p q)

theorem widths_bounded (p q : ℝ → Y) : BddBelow (widths p q) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,_,⟨t,_,rfl⟩,_⟩
  exact dist_nonneg

theorem width_exists (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    {f : ℝ → ℝ} (hc : ContinuousOn f I) (hm : StrictMonoOn f I) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    ∃ e, IsGreatest ((fun t => dist (q (f t)) (p t)) '' I) e := by
  have hf : Thread ∅ f := ⟨hc,hm,h₀,h₁,fun _ _ h => h⟩
  have h := continuous_dist.comp_continuousOn ((hq.comp hc hf.maps).prodMk hp)
  obtain ⟨u,hu,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h
  refine ⟨dist (q (f u)) (p u),mem_image_of_mem _ hu,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hh ht

theorem widths_nonempty (hp : ContinuousOn p I) (hq : ContinuousOn q I) : (widths p q).Nonempty := by
  have hm : StrictMonoOn id I := fun _ _ _ _ h => h
  obtain ⟨e,he⟩ := width_exists hp hq continuousOn_id hm rfl rfl
  exact ⟨e,id,continuousOn_id,hm,rfl,rfl,he⟩

theorem distance_lt (hp : ContinuousOn p I) (hq : ContinuousOn q I) (ε : ℝ) :
    distance p q < ε ↔ Near p q ε := by
  constructor
  · intro h
    obtain ⟨e,⟨f,hc,hm,h₀,h₁,_,hh⟩,he⟩ := exists_lt_of_csInf_lt (widths_nonempty hp hq) h
    exact ⟨f,hc,hm,h₀,h₁,fun _ hx => (hh (mem_image_of_mem _ hx)).trans_lt he⟩
  rintro ⟨f,hc,hm,h₀,h₁,he⟩
  obtain ⟨e,hg⟩ := width_exists hp hq hc hm h₀ h₁
  have h : e ∈ widths p q := ⟨f,hc,hm,h₀,h₁,hg⟩
  obtain ⟨x,hx,rfl⟩ := hg.1
  exact (csInf_le (widths_bounded p q) h).trans_lt (he x hx)

variable {T : Set Atom} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {D : Set A}

theorem def_from_cut {f : A → ℝ} (hD : Definable T D)
    (hf : Definable T {w : A × ℝ | w.1 ∈ D ∧ f w.1 < w.2}) : DefMap T D f := by
  let p := DefMap.var (T := T) (X := (A × ℝ) × ℝ)
  have hh := (p.fst.fst.pair p.snd).test hf
  have hg := p.fst.snd.less p.snd
  have h := ((hh.imp hg).inter (hg.imp hh)).every
  let r := DefMap.var (T := T) (X := A × ℝ)
  have he : graphOn D f = {w : A × ℝ | w.1 ∈ D ∧ ∀ x : ℝ,
      ((w.1 ∈ D ∧ f w.1 < x) → w.2 < x) ∧ (w.2 < x → w.1 ∈ D ∧ f w.1 < x)} := by
    ext ⟨a,e⟩
    change (a ∈ D ∧ f a = e) ↔ _
    constructor
    · rintro ⟨ha,rfl⟩
      exact ⟨ha,fun _ => ⟨And.right,And.intro ha⟩⟩
    rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    rcases lt_trichotomy e (f a) with he | rfl | he
    · exact (lt_irrefl _ ((h _).2 he).2).elim
    · rfl
    exact (lt_irrefl _ ((h _).1 ⟨ha,he⟩)).elim
  rw [DefMap,he]
  exact (r.fst.test hD).inter h

theorem distance_definable (hT : Tests T) (hD : Definable T D) {p q : A → ℝ → Y}
    (hp : ∀ a ∈ D, ContinuousOn (p a) I) (hq : ∀ a ∈ D, ContinuousOn (q a) I)
    {S : Set ((A × ℝ) × Pair)} (hS : Definable T S)
    (he : ∀ a ∈ D, ∀ ε, sliceAt S (a,ε) = bad (p a) (q a) ε) :
    DefMap T D (fun a => distance (p a) (q a)) := by
  let r := DefMap.var (T := T) (X := A × ℝ)
  have h := free_space hT (r.fst.test hD) hS (p := fun x => p x.1) (q := fun x => q x.1)
    (ε := Prod.snd) (fun x h => hp x.1 h) (fun x h => hq x.1 h) (fun x h => he x.1 h x.2)
  refine def_from_cut hD ?_
  convert h using 1
  exact Set.ext fun ⟨a,ε⟩ => and_congr_right fun ha => distance_lt (hp a ha) (hq a ha) ε

end Speissegger.Frechet
