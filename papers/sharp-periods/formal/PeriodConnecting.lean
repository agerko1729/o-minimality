module

public import PeriodConnecting.Lifts

@[expose] public section

/-! # Absolute computation and base change of the Gauss–Manin action -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.RelativeBase (Arrow)
open SharpPeriods.FormalConnection
namespace SharpPeriods.Connecting

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {m k : ℕ} {A : Covering m K} {B : Covering m L}
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
    {u : K →ₐ[ℂ] L} (f : Arrow u A B) (τ : Derivation ℂ K K) (σ : Derivation ℂ L L)
    (h : Related u τ σ) (z : Homotopy.Cohomology A k)

include h in
theorem verified :
    let P := generators A
    let Q := generators B
    (gauss B k).apply σ (f.action P Q k z) = f.action P Q k ((gauss A k).apply τ z) ∧
    ∃ (x : P.ambient.cochains.cycles k) (y : (absolute P.ambient).cochains.Cochain),
      P.ambient.cochains.classOf k x = z ∧ y ∈ (absolute P.ambient).cochains.grade k ∧
      (quotient P.ambient).total y = x.1 ∧ (quotient P.ambient).total ((absolute P.ambient).cochains.D y) = 0 ∧
      ∀ d : Derivation ℂ K K, ∃ w : P.ambient.cochains.cycles k,
        w.1 = (vector P d).contract ((absolute P.ambient).cochains.D y) ∧
        P.ambient.cochains.classOf k w = (gauss A k).apply d z :=
  ⟨base_change f _ _ h z,connecting _ z⟩

end SharpPeriods.Connecting
