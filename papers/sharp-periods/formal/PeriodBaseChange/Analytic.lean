module

public import PeriodBaseChange.Sample
public import PeriodHartshorne.Grid

@[expose] public section

/-!
# Pullback on analytic test germs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open SharpLN.LN DeRham Hartshorne Intrinsic Filter
open scoped Topology

variable {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra L B] {τ : K →+* L} {m n l q : ℕ}
  {S : Set (RealSpace m)} {T : Set (RealSpace l)}
  {W : A → RealSpace m → ℂ} {V : B → RealSpace l → ℂ}
  (R : Reads L B T V) (f : Test T q) (v : Fin n → RealSpace q)
  (Q : Reads K A S W) (g : Test S q) (u : Lift τ A B)

/-- Pullback at every analytic test germ, in any order of
the Čech diagram and after enlarging the constants. -/
theorem read_sample (hp : g.point = f.point)
    (he : ∀ b, W b ∘ g.map =ᶠ[𝓝 f.point] V (u.map b) ∘ f.map) :
    Q.sample g v = u.sample (R.sample f v) := by
  apply Sample.ext
  · intro b
    change (Q.sample g v).point b = (R.sample f v).point (u.map b)
    rw [Reads.point_apply,Reads.point_apply,Test.atPoint,Test.atPoint,hp]
    exact (he b).self_of_nhds
  · intro b i
    change fderiv ℝ (W b ∘ g.map) g.point (v i) = fderiv ℝ (V (u.map b) ∘ f.map) f.point (v i)
    rw [hp,(he b).fderiv_eq]
end SharpPeriods.RelativeBase
