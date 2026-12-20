module

public import PeriodRelativeBettiMonodromy.Cylinder

@[expose] public section

/-!
# Transport along loops of arbitrary integral winding number
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods Function
open scoped Schemes Topology

variable {U : Type} [TopologicalSpace U] {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {s t : Schemes.Point S} (f : C(U,Schemes.Point S)) (d : C(U,U)) (period : ∀ t, f (d t) = f t)
  {u v w : U} {γ : Path s s} (h : Lifted f u (d u) γ)

include period h in
theorem iterate (n : ℕ) : ∃ δ : Path s s, Lifted f u (d^[n] u) δ ∧
    (cycles P δ).toLinearMap = (cycles P γ).toLinearMap ^ n := by
  induction n with
  | zero =>
    refine ⟨.refl s,⟨.refl u,fun _ => h.source⟩,?_⟩
    rw [constant,pow_zero]
    rfl
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    rw [iterate_succ_apply]
    refine ⟨a.trans γ,ha.trans (h.shifts d period n),?_⟩
    rw [concatenate,pow_succ',← he]
    rfl

variable [SimplyConnectedSpace U] (e : Bound P γ)

include period h e

theorem wound {δ : Path t t} {n : ℕ} (hd : Lifted f v (d^[n] v) δ) : Bound P δ := by
  obtain ⟨a,ha,he⟩ := iterate P f d period h n
  obtain ⟨b,hb⟩ := square f d period ha hd
  refine Bound.across (γ := a) ?_ b hb
  unfold Bound Killed
  rw [he]
  exact repeated _ e n

theorem winding {δ : Path t t} (hd : Lifted f v w δ)
    (jump : ∃ n : ℕ, w = d^[n] v ∨ v = d^[n] w) : Bound P δ := by
  obtain ⟨n,hn | hn⟩ := jump
  · exact wound P f d period h e (hn ▸ hd)
  have he := wound P f d period h e (hn ▸ hd.symm)
  simpa only [Path.symm_symm] using he.reverse

end SharpPeriods.RelativeBetti.Monodromy
