module

public import PeriodAlteration.Roots

@[expose] public section

/-!
# Root enumeration for all regular one-variable coefficients
-/

namespace SharpPeriods.HodgeRoots

open Set Function Filter Topology Alteration

set_option autoImplicit false

noncomputable section

/-!
## Monomial factors of a regular germ in one variable
-/

section b1normal

open scoped Topology Classical
variable {f : Space 1 → ℂ}

theorem line (v : Space 1) : diagonal 1 (v 0) = v := by
  ext i
  exact congrArg v (Subsingleton.elim _ _)

theorem lift_line : Tendsto (diagonal 1) (𝓝 0) (𝓝 0) := ((diagonal_poly 1).analytic _).continuousAt

theorem finite (hn : ¬ Null f 0) : ord f ≠ ⊤ := by
  intro h
  apply hn
  have hu := analyticOrderAt_eq_top.mp h
  have ht : Tendsto (fun x : Space 1 => x 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).continuousAt
  exact (ht.eventually hu).mono fun v hv => (line v) ▸ hv

theorem factor_order {g : Space 1 → ℂ} (hg : Regular g 0) (h : ∀ᶠ v in 𝓝 0,f v=v 0*g v) :
    ord f = ord g + 1 := by
  let b := fun z : ℂ => g (diagonal 1 z)
  have hb : AnalyticAt ℂ b 0 := (hg.pre (f:=diagonal 1) (x:=0) (diagonal_poly 1)).analytic
  have he : (fun z : ℂ => f (diagonal 1 z)) =ᶠ[𝓝 0] id * b := lift_line.eventually h
  unfold ord
  rw [analyticOrderAt_congr he,analyticOrderAt_mul analyticAt_id hb,analyticOrderAt_id,add_comm]

theorem normal (hf : Regular f 0) (hn : ¬Null f 0) : Normal f := by
  generalize he : ord f = k
  induction k using WellFoundedLT.induction generalizing f with
  | ind k ih =>
    by_cases hv : f 0 = 0
    swap
    · exact Normal.unit hf hv
    obtain ⟨g,hg,h⟩ := hf.divide_axis 0 (.of_forall fun x => by
      have : wipe 0 x = 0 := by
        ext i
        rw [show i=0 from Subsingleton.elim _ _]
        exact axis_wipe 0 x
      exact (congrArg f this).trans hv)
    have hm : ¬Null g 0 := fun h' => hn ((h.and h').mono fun x t => by rw [t.1,t.2,mul_zero])
    have hl : ord g<k := by rw [←he,factor_order hg h];exact (ENat.lt_add_one_iff (finite hm)).mpr le_rfl
    exact ((Normal.axis 0).mul (ih _ hl hg hm rfl)).congr (h.mono fun _ hx => hx.symm)

theorem weak (h : Regular f 0) : Weak f :=
  (em (Null f 0)).imp_right (normal h)

theorem prepared {r : ℕ} {a : ℕ → Space 1 → ℂ} (h : ∀i<r, Regular (a i) 0) : Prepared r a :=
  ⟨fun i hi => weak (h i hi), fun i hi j hj => weak (((h i hi).pow (r-j)).sub ((h j hj).pow (r-i)))⟩

end b1normal

/-!
## Root enumeration for all regular one-variable coefficients
-/

section b1ind

open scoped Topology Classical
open Clusters
variable {r : ℕ} {c : Space 1 → Space r}
def Enumeration (r : ℕ) : Prop :=
  ∀ (c : Space 1 → Space r),
    Regular c 0 → Roots c (common r)

private theorem enumerate_split (ih : ∀ s < r, Enumeration s)
    (h : Regular c 0) (hr : 0 < r) (h₀ : move (c 0) ≠ 0) :
    Roots c (common (r-1)) := by
  obtain ⟨a,b,he,ha,hb,p,q,hq,hp⟩ := split_exists hr h₀
  subst r
  obtain ⟨u,v,hu,hv,_,_,he⟩ := split_family h hq hp
  have hN := common_pos (a+b-1)
  have h₁' := (ih a ha u hu).enlarge (common_dvd (Nat.le_sub_one_of_lt ha)) hN
  have h₂' := (ih b hb v hv).enlarge (common_dvd (Nat.le_sub_one_of_lt hb)) hN
  exact h₁'.append h₂' hN he

theorem regular (r : ℕ) : Enumeration r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro c h
    by_cases hi : Nonempty (Index r (entry c))
    swap
    · have hz : ∀ i < r, Null (entry c i) 0 := by
        intro i hi'
        by_contra he
        exact hi ⟨⟨⟨i,hi'⟩,he⟩⟩
      exact (Roots.coincident h hz).enlarge (one_dvd _) (common_pos _)
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (Classical.choice hi).1.isLt
    by_cases h₀ : move (c 0) = 0
    swap
    · exact (enumerate_split ih h hr h₀).enlarge (common_dvd (Nat.sub_le ..)) (common_pos _)
    have hl : ∀ i < r, entry c i 0 = 0 := by intro i hi; simp [entry,h₀,form_coeff,hi]
    have hp : Prepared r (entry c) := prepared fun i _ => (h.post move_poly).post (form_poly i)
    obtain ⟨s⟩ := hp.scale hl hi
    have he := enumerate_split ih (shrink_reg s) hr (shrink_move s hr)
    exact (Roots.restore h s he (common_pos _)).enlarge (common_step s.pos s.upper) (common_pos _)

end b1ind

end
end SharpPeriods.HodgeRoots
