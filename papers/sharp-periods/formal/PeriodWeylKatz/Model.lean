module

public import PeriodWeylKatz.Span

@[expose] public section

/-!
# Mapping an integral Weyl module to a generic connection
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {n r : ℕ}
  {D : Calculus L (Fin n)} (B : Connection D M) (E : Descent.Basis L M r)
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (P : Weyl K n V)
  (ρ : K →+* L) (u : Fin n → L)

/-- A map to a differential module intertwines the multiplication
and differentiation operators in the chosen coordinates. -/
structure Map where
  hom : V →+ M
  scalar : ∀ a v, hom (a • v) = ρ a • hom v
  coord : ∀ i v, hom (P.x i v) = u i • hom v
  deriv : ∀ i v, hom (P.d i v) = B.op i (hom v)

theorem map_subring {R : Subring K} (h : Generated R) :
    ∀ᶠ T in Spread.large L, R ≤ T.comap ρ := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨ρ '' (t : Set K),t.finite_toSet.image _,fun _ hg =>
    Subring.closure_le.mpr fun _ hv => hg ⟨_,hv,rfl⟩⟩

namespace Map

variable {B P ρ u} (f : Map B P ρ u)

def lattice (R : Subring K) (T : Subring L) (h : R ≤ T.comap ρ) : Submodule R V where
  carrier := {v | Integral E T (f.hom v)}
  zero_mem' b := by simp
  add_mem' {v w} hv hw := by
    change Integral E T (f.hom (v + w))
    rw [map_add]
    exact Integral.add hv hw
  smul_mem' a v hv := by
    change Integral E T (f.hom ((a : K) • v))
    rw [f.scalar]
    exact Integral.smul hv (h a.property)

theorem stable {R : Subring K} {T : Subring L} (h : R ≤ T.comap ρ)
    (hs : Closed B E T) (hu : ∀ i, u i ∈ T) :
    SpecializationCenter.Stable P R (f.lattice E R T h) := by
  rintro (i | i) v hv
  · change Integral E T (f.hom (P.x i v))
    rw [f.coord]
    exact Integral.smul hv (hu i)
  · change Integral E T (f.hom (P.d i v))
    rw [f.deriv]
    exact Integral.iterate hv hs i 1

/-- A single differential model suffices to control the images of
all the divisibility witnesses at once, independently of p. -/
theorem integral_model (J : SpecializationCenter.Model P) :
    ∀ᶠ T in Spread.large L, Closed B E T → ∀ v ∈ J.L, Integral E T (f.hom v) := by
  obtain ⟨t,_,ht⟩ := J.finite
  have h : ∀ᶠ T in Spread.large L, ∀ v : t, Integral E T (f.hom v) :=
    eventually_all.mpr fun v => large_integral E (f.hom v)
  filter_upwards [map_subring ρ J.generated, eventually_all.mpr (fun i => large_mem (u i)), h] with T hr hu hv hT
  have w := ht (f.lattice E J.R T hr) (f.stable E hr hT hu) (fun v he => hv ⟨v,he⟩)
  exact fun _ hx => w hx

theorem divided {s : Expr K (Symbol n)} (h : Vanishes P s) (v : V) :
    ∀ᶠ T in Spread.large L, Closed B E T → ∀ᶠ p : ℕ in atTop, p.Prime →
      Divided E T p (f.hom (s.op P.action p v)) := by
  obtain ⟨J,hJ⟩ := h v
  filter_upwards [f.integral_model E J] with T ht hT
  filter_upwards [hJ] with p h hp b
  obtain ⟨w,hw,he⟩ := h hp
  exact ⟨_,ht hT w hw b,by rw [he,map_nsmul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]⟩

end Map

end SharpPeriods.WeylKatz
