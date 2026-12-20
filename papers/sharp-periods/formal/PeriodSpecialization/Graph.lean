module

public import PeriodSpecialization.Order

@[expose] public section

/-!
# Descent of strict specialization from the graph of a smooth equation
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function


set_option autoImplicit false

noncomputable section

/-!
## The rational V-filtration along the target of a graph embedding
-/

section Graph

open Jets

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (E : EulerOp R N)

/-- Data along t=0 on the graph direct image. We use only one
ambient tangential vector field, differentiating g to 1. -/
structure Graph where
  D : Normal E
  H : Coherent R N
  order_one : ∀ p, Set.MapsTo D.deriv (H.F p) (H.F (p+1))
  V : ℚ → Submodule R (Jets N)
  decreasing : Antitone V
  jumps : Discrete V
  exhaustive : ∀ x : N, ∃ a, base R N x ∈ V a
  shift : ∀ a, Set.MapsTo (target (N := N) E.t) (V a) (V (a+1))
  tangential : ∀ a, Set.MapsTo (along D) (V a) (V a)
  derivative : ∀ a, Set.MapsTo (up R N) (V a) (V (a-1))
  nil : ∀ a x, x ∈ V a → ∃ (k : ℕ) (b : ℚ), a < b ∧ (grade E a)^[k] x ∈ V b

namespace Graph

variable {E} (G : Graph E)

/-- Strictness for the Hodge filtration in positive indices on the graph. -/
def Admissible : Prop :=
  ∀ p a, 0 < a → order G.H p ⊓ G.V (a+1) ≤ (order G.H p ⊓ G.V a).map (target E.t)

def source (a : ℚ) : Submodule R N := (G.V a).comap (base R N)

theorem target_stable (a : ℚ) : Set.MapsTo (target (N := N) E.t) (G.V a) (G.V a) :=
  fun _ hx => G.decreasing (le_add_of_nonneg_right zero_le_one) (G.shift a hx)

theorem down_stable (a : ℚ) : Set.MapsTo (down R N) (G.V a) (G.V a) := by
  intro x hx
  have hh := (G.V a).sub_mem ((G.V a).smul_mem E.t hx) (G.target_stable a hx)
  rwa [target_apply,sub_sub_cancel] at hh

theorem trim_stable (a : ℚ) (k : ℕ) : Set.MapsTo (trim G.D k) (G.V a) (G.V a) :=
  fun _ hx => (G.V a).add_mem hx ((G.V a).smul_mem _ (G.tangential a (G.down_stable a hx)))

theorem source_strict (h : G.Admissible) (p : ℤ) {a : ℚ} (ha : 0 < a) :
    G.H.F p ⊓ G.source (a+1) ≤ lower (G.H.F p ⊓ G.source a) E.t := by
  rintro x ⟨hx,hv⟩
  obtain ⟨y,hy,he⟩ := h (p+1) a ha ⟨(order_base G.H p x).mpr hx,hv⟩
  obtain ⟨k,hk⟩ := hy.1.1
  obtain ⟨z,hz,he⟩ := lift_base G.D (order G.H (p+1) ⊓ G.V a)
    (fun i _ hi => ⟨trim_order G.H G.D G.order_one (p+1) i hi.1,G.trim_stable a i hi.2⟩) hy he hk
  exact ⟨z,⟨(order_base G.H p z).mp hz.1,hz.2⟩,he⟩

def strict (h : G.Admissible) : Strict E.t N where
  H := G.H
  V := G.source
  decreasing _ _ hr := comap_mono (G.decreasing hr)
  exhaustive := G.exhaustive
  shift a := by
    rintro _ ⟨x,hx,rfl⟩
    change base R N (E.t • x) ∈ G.V (a+1)
    rw [← target_base]
    exact G.shift a hx
  strict p _ ha := G.source_strict h p ha

end Graph

end Graph

/-!
## Descent of strict specialization from the graph of a smooth equation
-/

section Transfer

open Jets
namespace Graph

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  {E : EulerOp R N} (G : Graph E)

theorem grade_stable (a b : ℚ) : Set.MapsTo (grade E a) (G.V b) (G.V b) := by
  intro x hx
  have hd := G.shift (b-1) (G.derivative b hx)
  rw [sub_add_cancel] at hd
  exact (G.V b).sub_mem hd ((G.V b).smul_mem _ hx)

theorem step (a b : ℚ) : Set.MapsTo (E.step (a-1)) (G.source b) (G.source b) := by
  intro x hx
  change base R N (E.step (a-1) x) ∈ G.V b
  rw [grade_base G.D]
  exact (G.V b).add_mem (G.grade_stable a b hx) (G.target_stable b (G.tangential b hx))

theorem source_stable (a : ℚ) : E.Stable (G.source a) := by
  intro x hx
  have h := G.step 1 a hx
  simpa only [EulerOp.apply_step,sub_self,map_zero,zero_smul,sub_zero] using h

/-- The correction to the target Euler operator vanishes in the next V-grade. -/
theorem difference (a : ℚ) {x : N} (hx : x ∈ G.source a) (k : ℕ) :
    base R N ((E.step (a-1))^[k] x) - (grade E a)^[k] (base R N x) ∈ G.V (a+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := G.grade_stable a (a+1) ih
    have ht := G.shift a (G.tangential a ((G.step a a).iterate k hx))
    rw [iterate_succ_apply',iterate_succ_apply',grade_base G.D,add_sub_right_comm]
    exact (G.V (a+1)).add_mem (by rwa [map_sub] at hs) ht

theorem source_nil (a : ℚ) (x : N) (hx : x ∈ G.source a) :
    ∃ (k : ℕ) (b : ℚ), a < b ∧ (E.step (a-1))^[k] x ∈ G.source b := by
  obtain ⟨k,b,hb,hn⟩ := G.nil a (base R N x) hx
  refine ⟨k,min b (a+1),lt_min hb (lt_add_one _),?_⟩
  have hd := G.decreasing (min_le_right b (a+1)) (G.difference a hx k)
  have he := Submodule.add_mem _ hd (G.decreasing (min_le_left b (a+1)) hn)
  rwa [sub_add_cancel] at he

def filtered (h : G.Admissible) : Filtered E where
  toStrict := G.strict h
  jumps := ⟨G.jumps.m,G.jumps.positive,fun j hj b hb => comap_mono (G.jumps.next j hj b hb)⟩
  stable := G.source_stable
  nil := G.source_nil

theorem regular [IsNoetherianRing R] (h : G.Admissible)
    {M : Type*} [AddCommGroup M] [Module R M] {D : EulerOp R M} {f : N →ₗ[R] M}
    (hf : Morphism E D f) (hp : Puncture D.t f) (hr : FiniteOn D.t M) (hd : Residual D) :
    Nearby.Regular D := (G.filtered h).regular hf hp hr hd

end Graph

end Transfer

end
end SharpPeriods.Specialization
