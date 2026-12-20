module

public import PeriodTateVariation.Criterion

@[expose] public section

/-!
# Constructing graded-polarizable mixed Tate structures on geometric pairs
-/

noncomputable section

namespace SharpPeriods.TateVariation

open Set Function Filter AlgebraicGeometry GeometricPeriods
open scoped Classical ComplexOrder Schemes Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}


open AdmissibleBetti (Filtration Weights)
open HodgeWeights (Flag)
variable {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c) (h : Bounded w)
  (F : ℤ → Flag P) (a : ℕ → ℤ)
variable (p : Cuts W F a)

theorem accepted {d : ℤ} (D : PerversePeriods.Realization P d) :
    MixedFlags.Accepted (system w h F a p) D ↔ HodgeFlags.Variation D F :=
  ⟨fun t => t.filtered,fun t => ⟨fun i x => w.increases x (Fin.castSucc_le_succ i),w.parallel,t⟩⟩

structure Claims : Prop where
  criterion : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
    {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c),
    (Nonempty (Integral w) ↔ Bounded w) ∧
    ((∀ (s : Schemes.Point S) (γ : Path s s),AdmissibleGraded.Trivial (AdmissibleBetti.TC P γ-1) (W s)) → Bounded w)
  variation : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
    {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c) (h : Bounded w)
    (F : ℤ → Flag P) (a : ℕ → ℤ) (p : Cuts W F a),
    (system w h F a p).W=(fun i x => W x i) ∧ (system w h F a p).G=F ∧
    (∀ i x,FiniteHodge.Positive (full w i x) (((system w h F a p).graded.H x i).B)) ∧
    (∀ {d : ℤ} (D : PerversePeriods.Realization P d),
      MixedFlags.Accepted (system w h F a p) D ↔ HodgeFlags.Variation D F) ∧
    ∀ {r : ℝ} (g : C(RelativeBetti.Monodromy.punctured r,Schemes.Point S)),
      RelativeBetti.DiscMonodromy.Meromorphic g → AdmissibleBetti.All g W (centers a)

theorem verified : Claims where
  criterion w := ⟨criterion w,identity w⟩
  variation w h F a p := ⟨rfl,rfl,fun i => good w i h,accepted w h F a p,all w h F a p⟩


end SharpPeriods.TateVariation
