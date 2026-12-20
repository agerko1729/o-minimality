module

public import PeriodSmoothCover.Factor
public import PeriodSmoothCover.Germ

@[expose] public section

/-!
# The algebraic projection kills each equation near the limiting point
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {n : ℕ} {P : Poly n} (C : Alteration.Chart (Alteration.pol P)) (J : Finset (Fin n))
open AlgebraicChart

def proj := (Face.morphism C.V J).comp (aeval C.π : Poly n →ₐ[ℂ] _)

theorem subst (p : Vec (n+C.a)) : (aeval p : Point _).comp (aeval C.π) = aeval (evaluate C.π p) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [evaluate]

theorem projected {p b z} (h : Face.Reads C.V J z b p) :
    z.comp (proj C J) = aeval (evaluate C.π p) := by rw [proj,← AlgHom.comp_assoc,h.2,subst]

theorem at_limit {p : Vec (n+C.a)} (hp : p ∈ C.V.part) (hJ : J ⊆ support (C.V.u p))
    {z : Point (Face.R C.V J)} (hz : Face.Reads C.V J z (C.V.u p) p)
    {q : Poly n} (hq : q ∣ P)
    (hh : ∃ᶠ y in 𝓝 p, y ∈ C.V.part ∧ support (C.V.u y) = J ∧ eval (evaluate C.π y) q = 0) :
    ∃ c, z c ≠ 0 ∧ c * proj C J q = 0 := by
  obtain ⟨v,hv,he,hu⟩ := Alteration.branch C.V hp
  let w := v ∘ Face.mask J
  have h₀ : w 0 = p := by
    have : Face.mask J 0 = 0 := by ext; simp [Face.mask]
    simp [w,this,he]
  have hc : ContinuousAt w 0 := by
    rw [ContinuousAt,h₀,← he]
    exact hv.analytic.continuousAt.tendsto.comp (Face.mask_lim J)
  have eq : ∀ᶠ t in 𝓝 0, Face.Matches C.V J (C.V.u p+t) (w t) := by
    filter_upwards [(Face.mask_lim J).eventually hu] with t ht
    refine ⟨ht.1,ht.2.trans ?_⟩
    funext i
    by_cases h : i ∈ J
    · have e := (Finset.mem_filter.mp (hJ h)).2
      simp [Face.mask,h,e]
    · simp [Face.mask,h]
  apply Face.algebraize C.V J hz h₀ hc eq (q := aeval C.π q)
  filter_upwards [face_vanish C hp hv he hu hq hh] with t ht
  change ((aeval (w t) : Point _).comp (aeval C.π)) q = 0
  rw [subst]
  exact ht

end SharpPeriods.SmoothCover
