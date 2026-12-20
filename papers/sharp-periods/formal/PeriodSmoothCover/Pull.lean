module

public import PeriodSmoothCover.Points

@[expose] public section

/-!
# Étale base change and convergent lifts of complex points
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ E]

open scoped TensorProduct
variable (f : A →ₐ[ℂ] B) (g : A →ₐ[ℂ] E)

/-- The two structural maps of a base change. -/
structure Pull where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  left : B →ₐ[ℂ] R
  right : E →ₐ[ℂ] R
  etale : left.toRingHom.Etale
  points : ∀ (b : Point B) (e : Point E), b.comp f = e.comp g →
    ∃ r : Point R, r.comp left = b ∧ r.comp right = e
  spans : ∀ H : Subalgebra ℂ R, (∀ b, left b ∈ H) → (∀ e, right e ∈ H) → ∀ r, r ∈ H

attribute [instance] Pull.ring Pull.alg

def pull (h : g.toRingHom.Etale) : Pull f g := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra A E := g.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  haveI : IsScalarTower ℂ A E := .of_algebraMap_eq fun a => (g.commutes a).symm
  haveI : Algebra.Etale A E := h
  let R := B ⊗[A] E
  let u : B →ₐ[ℂ] R := Algebra.TensorProduct.includeLeft
  let v : E →ₐ[ℂ] R := Algebra.TensorProduct.includeRight.restrictScalars ℂ
  refine ⟨R,u,v,RingHom.etale_algebraMap.mpr (Algebra.Etale.baseChange A E B),?_,?_⟩
  · intro b e eq
    let : Algebra A ℂ := (b.comp f).toRingHom.toAlgebra
    have : IsScalarTower ℂ A ℂ := .of_algebraMap_eq fun c => ((b.comp f).commutes c).symm
    let x : B →ₐ[A] ℂ := { b.toRingHom with commutes' := fun _ => rfl }
    let y : E →ₐ[A] ℂ := { e.toRingHom with commutes' := DFunLike.congr_fun eq.symm }
    let z := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all ..)
    refine ⟨z.restrictScalars ℂ,AlgHom.ext (fun w => ?_), AlgHom.ext (fun w => ?_)⟩
    · change z (w ⊗ₜ[A] 1) = b w
      simp [z,x]
    · change z (1 ⊗ₜ[A] w) = e w
      simp [z,y]
  · intro H hu hv r
    induction r using TensorProduct.inductionOn with
    | add _ _ hx hy => exact H.add_mem hx hy
    | tmul b e =>
      have he : u b * v e = b ⊗ₜ[A] e := by
        change (b ⊗ₜ[A] 1)*(1 ⊗ₜ[A] e) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [← he]
      exact H.mul_mem (hu b) (hv e)

variable {f g} (T : Pull f g)

theorem Pull.lim {I : Type*} {l : Filter I} {s : I → Point T.R} {p : Point T.R}
    (h : Tendsto (fun i => (s i).comp T.left) l (𝓝 (p.comp T.left)))
    (k : Tendsto (fun i => (s i).comp T.right) l (𝓝 (p.comp T.right))) : Tendsto s l (𝓝 p) :=
  lim_iff.mpr (T.spans (converging s l p) (lim_iff.mp h) (lim_iff.mp k))

end SharpPeriods.SmoothCover
