module

public import PeriodPureDouble.Smooth

@[expose] public section

/-! # Kähler differentials and smoothness for quadratic curves -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDouble
open PureCurve

structure Claims : Prop where
  frame : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {f : R} {B : Generator ℂ R} (F : Branch f B),
    (∀z,F.gen.coeff (DeRham.d ℂ (Double f) 0 z) = F.gen.D (functions ℂ (Double f) z)) ∧
    y f • F.gen.form = dx f B ∧
    (∀ t,F.gen.D t = ⟨f*B.D t.im + F.half*t.im, B.D t.re⟩) ∧
    (∀ n,1<n → Subsingleton (DeRham.Omega ℂ (Double f) n))
  map : ∀{R A : Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    {f : R} {g : A} {B : Generator ℂ R} {C : Generator ℂ A} (F : Branch f B) (G : Branch g C)
    (p : R →ₐ[ℂ] A) (u : A) (h : u*u*g = p f) (_ : IsUnit u)
    (s : A) (_ : ∀x,C.D (p x) = s*u*p (B.D x)) (z),
    G.gen.coeff (DeRham.pull (PureDouble.map f g p u h) 1 z) =
      c g s * PureDouble.map f g p u h (F.gen.coeff z)
  smooth : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {f : R}
    {B : Generator ℂ R},Branch f B → Algebra.Smooth ℂ (Double f)

theorem verified : Claims where
  frame F := ⟨F.gen.deriv,F.times,F.computes,fun _ h => F.gen.vanishes h⟩
  map F := F.transition
  smooth F := F.smooth

end SharpPeriods.PureDouble
