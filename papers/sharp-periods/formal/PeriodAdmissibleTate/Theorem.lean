module

public import PeriodAdmissibleTate.Diagonal

@[expose] public section

/-!
# Admissibility of monodromy on pure and mixed Tate weight quotients
-/

noncomputable section

namespace SharpPeriods.AdmissibleTate

open Set Function RelativeBetti
open Hodge.Decomposition
open scoped ComplexOrder
set_option autoImplicit false


open AlgebraicGeometry GeometricPeriods AdmissibleBetti
open AdmissibleGraded (level Spaced Drops)
open scoped Schemes

structure Claims : Prop where
  stabilizer : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
    {z : MixedComparison.Data P depth} {s : Schemes.Point S} {γ : Path s s}
    (w : RationalHodge.Weights z) (_ : RationalHodge.RationalData z) {c : Fin l → ℤ},
    Monodromy.Conclusion P γ → Typed w γ → Monotone c →
    (∀ i, (act w i γ)^e P s=1) ∧
    (C2 γ z.1.W c ↔ Drops (TQ P γ ^ e P s-1) (rational z.1.W s) c) ∧
    (Spaced c → C2 γ z.1.W c ∧ MQ γ z.1.W c=level (rational z.1.W s) c ∧
      MC γ z.1.W c=level (z.1.W s) c)
  tate : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
    {z : MixedComparison.Data P depth} {c : Fin l → ℤ},
    RationalHodge.Weights z → RationalHodge.RationalData z → Diagonal z →
    StrictMono c → (∀ i,c i%2=0) →
    ∀ {p} (f : C(Monodromy.punctured p,Schemes.Point S)),DiscMonodromy.Meromorphic f →
    All f z.1.W c ∧ ∀ (b : Monodromy.punctured p) (δ : Path b b),
      MQ (δ.map f.continuous) z.1.W c=level (rational z.1.W (f b)) c ∧
      MC (δ.map f.continuous) z.1.W c=level (z.1.W (f b)) c

theorem verified : Claims where
  stabilizer := fun w r _ q h a => ⟨order w r q h,criterion w r q h a,spaced w r q h a⟩
  tate := fun w r d a b _ f h => ⟨all w r d a b f h,fun x δ =>
    (tate w r d a b (DiscMonodromy.verified.localSystem _ _ _ f h x δ)).2⟩


end SharpPeriods.AdmissibleTate
