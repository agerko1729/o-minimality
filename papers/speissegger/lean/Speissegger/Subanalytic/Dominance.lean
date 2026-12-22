module

public import Speissegger.Subanalytic.Carries

@[expose] public section

/-! # Dominant terms and sums of distinct weights -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {w f g : X → ℝ}
  {h : Gap K w} {r s : ℚ}

theorem Carries.divided (hf : Carries h f r) (hg : Carries h g s)
    (hle : ∀ᶠ t in p.u, |g t| ≤ |f t|) : ∃ l, Profiled K w (g/f) l := by
  have hh : Icc (-1:ℝ) 1 ∈ p.u.map (g/f) := by
    change ∀ᶠ t in p.u, -1 ≤ g t / f t ∧ g t / f t ≤ 1
    filter_upwards [hle] with z hz
    by_cases hh : f z = 0
    · simp [hh]
    apply abs_le.mp
    rw [abs_div,div_le_one (abs_pos.mpr hh)]
    exact hz
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hh
  exact ⟨l,(hg.div hf).profile hl⟩

theorem Carries.dominant (hf : Carries h f r) (hg : Carries h g s) (hne : r ≠ s)
    (hle : ∀ᶠ t in p.u, |g t| ≤ |f t|) : Carries h (f+g) r ∨ Carries h (f+g) s := by
  rcases hf.either with hz | hn
  · exact .inr (hg.congr (hz.mono fun _ he => by simp [he]))
  left
  obtain ⟨l,hl⟩ := hf.divided hg hle
  have he : l = 0 := (hg.div hf).finite_zero (sub_ne_zero.mpr hne.symm)
    (hl.tendsto.mono_left p.le)
  subst l
  refine (hf.mul_unit ((Profiled.const K w 1).add hl) (by norm_num)).congr ?_
  filter_upwards [hn] with x hx
  change f x*(1+g x/f x) = f x+g x
  field_simp

theorem Carries.add_distinct (hf : Carries h f r) (hg : Carries h g s) (hne : r ≠ s) :
    Carries h (f+g) r ∨ Carries h (f+g) s := by
  by_cases he : ∀ᶠ t in p.u, |g t| ≤ |f t|
  · exact hf.dominant hg hne he
  rw [add_comm]
  exact (hg.dominant hf hne.symm
    ((Ultrafilter.eventually_not.mpr he).mono fun _ ht => le_of_not_ge ht)).symm

theorem Carries.sum_distinct {ι : Type} {q : ι → ℚ} {f : ι → X → ℝ}
    (hq : Function.Injective q) (hf : ∀ i, Carries h (f i) (q i)) (I : Finset ι) :
    I.Nonempty → ∃ i ∈ I, Carries h (fun x => ∑ j ∈ I, f j x) (q i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    intro _
    rcases t.eq_empty_or_nonempty with he | ht
    · subst t
      exact ⟨i,Finset.mem_insert_self ..,by simpa using hf i⟩
    obtain ⟨j,hj,hc⟩ := ih ht
    have hn : q i ≠ q j := fun h => hi (hq h ▸ hj)
    have he : f i + (fun x => ∑ j ∈ t, f j x) =ᶠ[p.l] (fun x => ∑ j ∈ insert i t, f j x) :=
      .of_forall fun x => (Finset.sum_insert (f := fun j => f j x) hi).symm
    rcases (hf i).add_distinct hc hn with ha | ha
    · exact ⟨i,Finset.mem_insert_self ..,ha.congr he⟩
    exact ⟨j,Finset.mem_insert_of_mem hj,ha.congr he⟩

def Graded (h : Gap K w) (f : X → ℝ) := ∃ r, Carries h f r

theorem Carries.graded (hf : Carries h f r) : Graded h f := ⟨r,hf⟩

namespace Graded

theorem congr (hf : Graded h f) (he : f =ᶠ[p.l] g) : Graded h g := hf.choose_spec.congr he |>.graded

theorem base (h : Gap K w) (hf : K.mem f) : Graded h f := (Carries.base h hf).graded

theorem const (h : Gap K w) (a : ℝ) : Graded h (fun _ => a) := base h (K.const a)

theorem unit (h : Gap K w) {a : ℝ} (hf : Profiled K w f a) (ha : a ≠ 0) : Graded h f :=
  (Carries.unit h hf ha).graded

theorem mul (hf : Graded h f) (hg : Graded h g) : Graded h (f*g) :=
  (hf.choose_spec.mul hg.choose_spec).graded

theorem div (hf : Graded h f) (hg : Graded h g) : Graded h (f/g) :=
  (hf.choose_spec.div hg.choose_spec).graded

theorem neg (hf : Graded h f) : Graded h (-f) := hf.choose_spec.neg.graded

theorem either (hf : Graded h f) : f =ᶠ[p.l] 0 ∨ ∀ᶠ x in p.l, f x ≠ 0 := hf.choose_spec.either

theorem divided (hf : Graded h f) (hg : Graded h g) (hle : ∀ᶠ t in p.u, |g t| ≤ |f t|) :
    ∃ l, Profiled K w (g/f) l := hf.choose_spec.divided hg.choose_spec hle

theorem sum_distinct {ι : Type} {q : ι → ℚ} {f : ι → X → ℝ}
    (hq : Function.Injective q) (hf : ∀ i, Carries h (f i) (q i)) (I : Finset ι) :
    Graded h (fun x => ∑ j ∈ I, f j x) := by
  rcases I.eq_empty_or_nonempty with he | ht
  · simpa [he] using const h 0
  obtain ⟨i,_,hi⟩ := Carries.sum_distinct hq hf I ht
  exact hi.graded

variable {H : Gap K w}

theorem nonsingular_sum (h : Graded H f) (k : Graded H g)
    (hle : ∀ᶠ t in p.u, |g t| ≤ |f t|) : Graded H (f+g) ∨ Graded H (f-g) := by
  rcases h.either with hh|hh
  · exact .inl (k.congr (hh.mono fun z hz => by simp [hz]))
  obtain ⟨l,hl⟩ := h.divided k hle
  by_cases he : 1+l ≠ 0
  · left
    refine (h.mul (unit H ((Profiled.const K w 1).add hl) he)).congr ?_
    filter_upwards [hh] with z hz
    change f z*(1+g z/f z) = f z+g z
    field_simp
  right
  have he' : 1-l ≠ 0 := by push Not at he; linarith
  refine (h.mul (unit H ((Profiled.const K w 1).sub hl) he')).congr ?_
  filter_upwards [hh] with z hz
  change f z*(1-g z/f z) = f z-g z
  field_simp

theorem add_of_norm (h : Graded H f) (k : Graded H g)
    (hn : Graded H ((f+g)*(f-g))) : Graded H (f+g) := by
  have hh : Graded H (f+g) ∨ Graded H (f-g) := by
    by_cases hle : ∀ᶠ t in p.u, |g t| ≤ |f t|
    · exact h.nonsingular_sum k hle
    rcases k.nonsingular_sum h ((Ultrafilter.eventually_not.mpr hle).mono fun _ ht =>
      le_of_not_ge ht) with hu | hu
    · exact .inl (add_comm g f ▸ hu)
    · exact .inr (by simpa using hu.neg)
  rcases hh with hh | hh
  · exact hh
  rcases hh.either with he | he
  · refine ((const H 2).mul h).congr ?_
    filter_upwards [he] with z h
    change f z-g z=0 at h
    change 2*f z=f z+g z
    linarith
  exact (hn.div hh).congr (he.mono fun z hz => mul_div_cancel_right₀ _ hz)

end Graded
end Speissegger.Subanalytic
