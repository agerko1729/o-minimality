module

public import PeriodKashiwaraBetti.Maps

@[expose] public section

/-!
# The rational limit on relative cohomology from its original weight grades
-/

noncomputable section

namespace SharpPeriods.KashiwaraBetti

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}


variable (w : Weights W c) (h : AdmissibleBetti.Result γ W c) (F : ℤ → Submodule ℂ (V P s))
  (t : Antitone F) (e : (∃ i,F i=⊤) ∧ (∃ i,F i=⊥)) (u : KashiwaraLimit.Shift (NC P γ) F 1)

def Result (γ : Path s s) (W : AdmissibleBetti.Filtration P l) (c : Fin l → ℤ) :=
  ((∃! Z,Limit F γ W c Z) ↔ C2 γ W c ∧ Graded F t γ W c) ∧
  ∀ Z,Limit F γ W c Z → Z.W=MC γ W c ∧ KashiwaraLimit.Result Z.flags (W s) Z.W ∧
    ∀ (r : ℕ),Z.Maps (twist Z r) (NC P γ ^ r) ∧
      ∀ i p,(F p ⊓ Z.W i).map (NC P γ ^ r)=F (p-r) ⊓ Z.W (i-2*r) ⊓ (NC P γ ^ r).range

include w h e u in
theorem result : Result F t γ W c := by
  refine ⟨criterion w h F t e u,fun Z v => ?_⟩
  have k := (h.solution _).mp v.2.1
  refine ⟨k.2,?_,fun r => ⟨morphism F u v r,joint F u v r⟩⟩
  have b := (exists_iff w h F t e u).mp ⟨Z,v⟩
  have g := (reduce w h F t u k.1).mp b.2
  have f := v.1
  subst F
  rw [k.2]
  exact g

structure Claims : Prop where
  limit : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
    {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ},
    Weights W c → RelativeBetti.Monodromy.Conclusion P γ → ∀ (F : ℤ → Submodule ℂ (V P s)) (t : Antitone F),
    (∃ i,F i=⊤) ∧ (∃ i,F i=⊥) → KashiwaraLimit.Shift (NC P γ) F 1 → Result F t γ W c
  maps : ∀ {U E : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
    {l : ℕ} {c : Fin l → ℤ} {L : Set U} {K : Set E} {Z : Mixed L} {Y : Mixed K}
    {A : Module.End ℂ U} {B : Module.End ℂ E} {J : Fin (l+1) → Submodule ℂ U} {H : Fin (l+1) → Submodule ℂ E},
    AdmissibleWeights.Chain A J c → AdmissibleWeights.Chain B H c →
    RelativeMonodromy.Relative A J c Z.W → RelativeMonodromy.Relative B H c Y.W →
    ∀ (f : U →ₗ[ℂ] E),MapsTo f L (RationalHodge.fractions K) →
    (∀ v,B (f v)=f (A v)) → (∀ i,MapsTo f (J i) (H i)) → (∀ p,MapsTo f (Z.F p) (Y.F p)) →
      Z.Maps Y f ∧ ∀ i p,(Z.F p ⊓ Z.W i).map f=Y.F p ⊓ Y.W i ⊓ f.range

theorem verified : Claims where
  limit w a := result w (AdmissibleBetti.result w a)
  maps a b m n f q t w h := ⟨natural a b m n f q t w h,strict a b m n f q t w h⟩


end SharpPeriods.KashiwaraBetti
