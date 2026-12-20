module

public import PeriodRelativeBettiMotion.Packing
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# A uniform spatial separation and variable time step for moving configurations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

variable {B : Type} [MetricSpace B] (A : B × I → Config)

def count (b : B) := (A (b,0)).card

def ConstantCount := ∀ b t, (A (b,t)).card = count A b

variable (k : ℕ)

def safe : Set (B × ℝ) := {x | ∀ t, Packed (A (x.1,t)) k x.2}

def radius := scale (safe A k)

theorem continuous_radius : Continuous (radius A k) := scale_continuous _

theorem radius_nonneg (b : B) : 0 ≤ radius A k b := scale_nonneg _ b

theorem radius_pos (h : Tracks A) (hc : ConstantCount A) (b : B) :
    0 < radius A k b ↔ k ≤ count A b := by
  have ho : IsOpen (safe A k) := by
    refine open_forall (P := fun (x : B × ℝ) t => Packed (A (x.1,t)) k x.2) ?_
    exact open_packed (h.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) k
      (continuous_snd.comp continuous_fst)
  rw [radius,scale_pos _ ho]
  constructor
  · exact fun hh => (packed_zero _ _).mp (hh 0)
  · exact fun hh t => (packed_zero _ _).mpr ((hc b t).symm ▸ hh)

def timely : Set (B × ℝ) :=
  {x | 0 < radius A k x.1 ∧ ∀ s t : I, x.2 < dist s t ∨ Near (A (x.1,s)) (A (x.1,t)) (radius A k x.1)}

def tick := scale (timely A k)

theorem continuous_tick : Continuous (tick A k) := scale_continuous _

theorem tick_nonneg (b : B) : 0 ≤ tick A k b := scale_nonneg _ b

theorem timely_open (h : Tracks A) : IsOpen (timely A k) := by
  have hR := continuous_radius A k
  have ht : IsOpen {x : B × ℝ | ∀ v : I × I, x.2 < dist v.1 v.2 ∨
      Near (A (x.1,v.1)) (A (x.1,v.2)) (radius A k x.1)} := by
    apply open_forall
    let W := (B × ℝ) × I × I
    have h₁ : IsOpen {z : W | z.1.2 < dist z.2.1 z.2.2} := isOpen_lt (by fun_prop) (by fun_prop)
    have h₂ : IsOpen {z : W | Near (A (z.1.1,z.2.1)) (A (z.1.1,z.2.2)) (radius A k z.1.1)} :=
      open_near (h.comp (g := fun z : W => (z.1.1,z.2.1)) (by fun_prop))
        (h.comp (g := fun z : W => (z.1.1,z.2.2)) (by fun_prop)) (hR.comp (continuous_fst.comp continuous_fst))
    exact h₁.union h₂
  have hp : IsOpen {x : B × ℝ | 0 < radius A k x.1} := isOpen_lt continuous_const (hR.comp continuous_fst)
  convert hp.inter ht using 1
  ext x
  simp only [timely,mem_ofPred_eq,mem_inter_iff,Prod.forall]

theorem tick_pos (h : Tracks A) (b : B) : 0 < tick A k b ↔ 0 < radius A k b := by
  rw [tick,scale_pos _ (timely_open A k h)]
  refine ⟨And.left,fun hr => ⟨hr,fun s t => ?_⟩⟩
  by_cases e : s = t
  · subst s
    exact Or.inr fun z hz => ⟨z,hz,by rw [dist_self];exact half_pos hr⟩
  · exact Or.inl (dist_pos.mpr e)

theorem tracks_step (hc : ConstantCount A) {b : B} (hk : count A b = k)
    (h : 0 < tick A k b) {s t : I} (hst : dist s t ≤ tick A k b) :
    (A (b,s)).image (update (A (b,s)) (A (b,t)) (radius A k b)) = A (b,t) := by
  obtain ⟨hr,ht⟩ := scale_mem (timely A k) h
  have ha (u : I) : Apart (A (b,u)) (radius A k b) :=
    packed_apart (scale_mem (safe A k) hr u) ((hc b u).trans hk).le
  exact match_sets (ha s) (ha t) ((ht s t).resolve_left (not_lt_of_ge hst)) ((hc b s).trans (hc b t).symm)

end SharpPeriods.RelativeBetti.Motion
