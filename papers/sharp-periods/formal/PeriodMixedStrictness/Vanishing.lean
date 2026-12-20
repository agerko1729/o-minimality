module

public import PeriodMixedStrictness.Evaluation

@[expose] public section

/-!
# Decomposing vanishing sections of a locally split sum without changing their fiber
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
  (x : Schemes.Point S) (U : Op S) (h : x ∈ Op.locus U) (X : Part D.M)

variable (C : Chart D.M) (hx : x ∈ Op.locus C.U)

theorem zero_fiber (g : C.sections →ₗ[C.ring] C.sections) (a : C.sections)
    (ha : read D x C.U hx a = 0) : read D x C.U hx (g a) = 0 := by
  have e : sectionValue a x = 0 := (D.identify.toDR x).symm.injective (ha.trans (map_zero _).symm)
  apply (D.identify.toDR x).injective
  change (D.identify.toDR x) ((D.identify.toDR x).symm _) = _
  rw [LinearEquiv.apply_symm_apply,map_zero]
  refine LinearMap.ext fun b => ?_
  obtain ⟨t,ht⟩ := MixedComparison.functional C g hx b
  exact (ht _).symm.trans (LinearMap.congr_fun e t)

theorem vanishing (B : Frame.Basis X.N C.U.val) (r : C.sections →ₗ[C.ring] Op.sections C.U X.N)
    (hr : LeftInverse r (Map.app X.i C.U.val)) (Y Z : Submodule C.ring C.sections)
    (he : X.sections C.U ≤ Y ⊔ Z) (a : C.sections) (ha : a ∈ X.sections C.U) (hz : read D x C.U hx a = 0) :
    ∃ b ∈ Z, a - b ∈ Y ∧ read D x C.U hx b = 0 := by
  let F := B.frame le_rfl
  let T := Map.app X.i C.U.val
  have e (i : Fin B.r) : ∃ b ∈ Z, T (F i) - b ∈ Y := by
    obtain ⟨c,hc,b,hb,eq⟩ := Submodule.mem_sup.mp (he (LinearMap.mem_range_self T (F i)))
    exact ⟨b,hb,by rw [← eq,add_sub_cancel_right]; exact hc⟩
  choose b hb hd using e
  let g := F.constr C.ring b
  have h₁ : ∀ u, g u ∈ Z := by
    have h : ⊤ ≤ Z.comap g := by
      rw [← F.span_eq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      change g (F i) ∈ Z
      rw [show g (F i) = b i from F.constr_basis _ _ _]
      exact hb i
    exact fun u => h (Submodule.mem_top : u ∈ ⊤)
  have h₂ : ∀ u, T u - g u ∈ Y := by
    have h : ⊤ ≤ Y.comap (T-g) := by
      rw [← F.span_eq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      change T (F i) - g (F i) ∈ Y
      rw [show g (F i) = b i from F.constr_basis _ _ _]
      exact hd i
    exact fun u => h (Submodule.mem_top : u ∈ ⊤)
  obtain ⟨v,rfl⟩ := ha
  exact ⟨g v,h₁ v,h₂ v,by simpa only [LinearMap.comp_apply,hr v] using zero_fiber D x C hx (g.comp r) _ hz⟩

end SharpPeriods.MixedStrictness
