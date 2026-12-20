module

public import PeriodSmoothDescent.Points

@[expose] public section

/-!
# An affine comparison criterion using arbitrary presentations of principal opens
-/

namespace SharpPeriods.SmoothDescent

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

open AlgebraicBundleSheet Subcover
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] (E : Emb R)
  (F : ∀ t : R, Emb (Loc t)) (p : ∀ t, Map (algebraic t) (cochains (F t) univ))

def Compatible : Prop :=
  ∀ {s t : R} (h : s ∣ t), Map.Commutes (localMap h) (bettiMap (F s) (F t) (enlarge ℂ h)) (p s) (p t)

def family (h : Compatible F p) : Family E where
  atOpen t := (backward E (F t)).comp (p t)
  commutes {s t} hs x := by
    apply LeftInverse.injective (back_forward E (F t))
    change (forward E (F t)).f ((backward E (F t)).f ((p t).f ((localMap hs).f x))) =
      (forward E (F t)).f ((openMap E hs).f ((backward E (F s)).f ((p s).f x)))
    rw [forward_back,further E (F t) (F s),forward_back,h hs]

theorem smooth [Algebra.Smooth ℂ R] (v : Map (total ℂ R) (cochains E univ)) (h : Compatible F p)
    (hv : Map.Commutes (pull (put ℂ (1:R))) (bettiMap E (F 1) (put ℂ 1)) v (p 1))
    (hs : ∀ t, Framed ℂ (Loc t) → Bijective (p t).h) : Bijective v.h := by
  refine (family E F p h).comparison ?_ v ?_
  · intro t ht
    exact Cochains.trans _ _ _ _ _ (hs t ht) ((backward E (F t)).bijective (back_bijective E (F t)))
  · intro x
    change (backward E (F 1)).f ((p 1).f ((pull (put ℂ (1:R))).f x)) = _
    rw [hv,← there,back_forward]

structure Calculation where
  map : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (B : Emb A), Map (total ℂ A) (cochains B univ)
  commutes : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (X : Emb A) (Y : Emb B) (g : A →ₐ[ℂ] B), Map.Commutes (pull g) (bettiMap X Y g) (map X) (map Y)

def Calculation.OnSheets (P : Calculation) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (B : Emb A), Framed ℂ A → Bijective (P.map B).h

theorem Calculation.smooth [Algebra.Smooth ℂ R] (P : Calculation) (h : P.OnSheets) : Bijective (P.map E).h := by
  let A (t : R) : Emb (Loc t) := have := loc_finite (K := ℂ) t; AffineRings.affine _
  exact SmoothDescent.smooth E A (fun t => P.map (A t)) (P.map E)
    (fun {s t} d => P.commutes (A s) (A t) (enlarge ℂ d)) (P.commutes E (A 1) (put ℂ 1)) (fun t => h _ _)

def Claims : Prop :=
  (∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.Smooth K A],
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ a ∈ s, ∀ b, a ∣ b → Framed K (Loc b)) ∧
  (∀ P : Calculation, P.OnSheets → ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (B : Emb A), Bijective (P.map B).h)

theorem verified : Claims := ⟨@framed,fun P h _ _ _ _ B => Calculation.smooth B P h⟩

end
end SharpPeriods.SmoothDescent
