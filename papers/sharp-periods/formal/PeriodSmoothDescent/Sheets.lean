module

public import PeriodProjectivePair.Products
public import PeriodAlgebraicBundleLine.Sheet

@[expose] public section

/-!
# Finite covers by standard smooth principal opens
-/

namespace SharpPeriods.SmoothDescent

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

def Framed : Prop := ∃ (I : Type) (_ : Fintype I), Nonempty (Sheet K R I)

theorem standard [Algebra.IsStandardSmooth K R] : Framed K R := by
  classical
  obtain ⟨Z,h⟩ := SmoothProj.ordinary (K := K) (R := R)
  exact ⟨Z.Index,inferInstance,⟨Sheet.ofSmooth Z h⟩⟩

theorem framed [Algebra.Smooth K R] : ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
    ∀ a ∈ s, ∀ b, a ∣ b → Framed K (_root_.Localization.Away b) := by
  obtain ⟨s,hs,h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K R
  obtain ⟨u,hu,hv⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  refine ⟨u,hv,?_⟩
  rintro a ha _ ⟨d,rfl⟩
  have : Algebra.IsStandardSmooth K (_root_.Localization.Away (a*d)) :=
    SmoothProj.Pair.Good.product (h a (hu ha)) d
  exact standard _ _

variable {K R}

def Good (G : R → Prop) (x : R) : Prop := ∀ t, G (x*t)

theorem test [Algebra.Smooth K R] (G : R → Prop)
    (sheet : ∀ t, Framed K (_root_.Localization.Away t) → G t)
    (glue : ∀ x y t, x+y ∣ t → G (t*x) → G (t*y) → G (t*x*y) → G t) : ∀ t, G t := by
  have h0 : Good G 0 := by
    intro t
    rw [zero_mul]
    have : Algebra.IsStandardSmooth K (_root_.Localization.Away (0:R)) := SmoothProj.Pair.Good.zero
    exact sheet 0 (standard _ _)
  let I : Ideal R :=
    { carrier := {x | Good G x}
      zero_mem' := h0
      smul_mem' c x h t := by simpa only [smul_eq_mul,mul_comm c x,mul_assoc] using h (c*t)
      add_mem' := by
        intro x y hx hy t
        let b := (x+y)*t
        exact glue x y b (dvd_mul_right _ _) (mul_comm x b ▸ hx b) (mul_comm y b ▸ hy b)
          (show G (b*x*y) by rw [mul_comm b x,mul_assoc]; exact hx _) }
  obtain ⟨s,hs,hv⟩ := framed K R
  have hh : ⊤ ≤ I := by
    rw [← hs,Ideal.span_le]
    exact fun a ha t => sheet _ (hv _ ha _ (dvd_mul_right _ _))
  have h : Good G 1 := hh Submodule.mem_top
  exact fun t => by simpa using h t

end
end SharpPeriods.SmoothDescent
