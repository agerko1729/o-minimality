module

public import PeriodSmoothCover.Face
public import PeriodSmoothCover.Separated

@[expose] public section

/-!
# Algebraizing identities valid on an implicit coordinate face
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

namespace Face
open AlgebraicChart
variable {n a : ℕ} (V : Affine n a) (J : Finset (Fin n))

def frame := (SpecializationEtale.Frame.space ℂ (Fin n)).transport (axes V J) (face V J).etale

theorem algebraize {p : Vec (n+a)} {b : Vec n} {z : Point (R V J)}
    (hz : Reads V J z b p) {w : Vec n → Vec (n+a)} (h₀ : w 0 = p) (hw : ContinuousAt w 0)
    (he : ∀ᶠ t in 𝓝 0, Matches V J (b+t) (w t)) {q : Poly (n+a)}
    (hq : ∀ᶠ t in 𝓝 0, eval (w t) q = 0) :
    ∃ c, z c ≠ 0 ∧ c * morphism V J q = 0 := by
  let f := fun t => if h : t ≠ 0 ∧ Matches V J (b+t) (w t) then (exists_point V J h.2).choose else z
  have f₀ : f 0 = z := by simp [f]
  have e : ∀ᶠ t in 𝓝 0, Reads V J (f t) (b+t) (w t) := by
    filter_upwards [he] with t ht
    by_cases h : t = 0
    · subst t; simpa [f₀,h₀] using hz
    have H := (exists_point V J ht).choose_spec
    simpa [f,h,ht] using H
  have hu : Tendsto f (𝓝 0) (𝓝 z) := by
    refine lim V J ?_ (h₀ ▸ hw.tendsto) e hz
    simpa using (tendsto_const_nhds (x := b)).add (tendsto_id (α := Vec n) (x := 𝓝 0))
  let G : Germ (R V J) n := {
    point := f
    t := fun j => (frame V J).u j - algebraMap ℂ _ (b j)
    continuous := fun a => by
      rw [ContinuousAt,f₀]
      exact lim_iff.mp hu a
    coord := by
      filter_upwards [e] with t ht j
      rw [map_sub,AlgHom.commutes]
      change ((f t).comp (axes V J)) (X j) - b j = t j
      rw [ht.1,aeval_X,Pi.add_apply,add_sub_cancel_left] }
  have hh : ∀ᶠ t in 𝓝 0, G.point t (morphism V J q) = 0 := by
    filter_upwards [e,hq] with t ht h
    change ((f t).comp (morphism V J)) q = 0
    rw [ht.2]
    exact h
  have := Algebra.FiniteType.isNoetherianRing ℂ (R V J)
  obtain ⟨c,hc,h⟩ := G.vanish (shift (frame V J) b) hh
  exact ⟨c,by simpa [G,f₀] using hc,h⟩

end Face

end SharpPeriods.SmoothCover
