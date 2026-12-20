module

public import PeriodGeometricComparison.Transport
public import PeriodRationalMorphism

@[expose] public section

/-!
# Comparing two algebraic bundles by their pairing with the same actual cycles
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods AlgebraicBundle
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P)

def relative (x : Schemes.Point S) : Dual D.M x ≃ₗ[ℂ] Dual E.M x :=
  (D.dual x).symm.trans (E.dual x)

theorem relative_apply (x : Schemes.Point S) (a : P.cycles x) :
    relative D E x (D.dual x a) = E.dual x a := by
  rw [relative,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

def parallelIso : RationalTransport.Iso D.F E.F :=
  .ofParallel (relative D E) (by
    intro x y p s
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨a,rfl⟩ := (D.dual x).surjective s
    obtain ⟨b,hb,_⟩ := RelativeBetti.Local.travels P.space P.degree γ P.stable a
    change P.cycles y at b
    change relative D E y _ = parallel E.F _ (relative D E x _)
    rw [← D.travel γ hb,relative_apply,relative_apply,E.travel γ hb])

def Matches (e : E.M ⟶ D.M) :=
  ∀ (U : S.left.Opens) (a : Γ(E.M,U)) (x : Schemes.Point S), Schemes.origin x ∈ U → ∀ b : P.cycles x,
    D.period (e.app U a) x b = E.period a x b

theorem realizes (e : E.M ⟶ D.M) :
    RationalMorphism.Realizes (fun x => (relative D E x).toLinearMap) e ↔ Matches D E e := by
  constructor
  · intro h U a x hx b
    rw [← D.eval,← E.eval,← relative_apply D E]
    exact h U a x hx (D.dual x b)
  intro h U a x hx v
  obtain ⟨b,rfl⟩ := (D.dual x).surjective v
  change _ = (relative D E x (D.dual x b)).eval a
  rw [relative_apply,D.eval,E.eval]
  exact h U a x hx b

theorem identifies (e : E.M ≅ D.M) :
    RationalMorphism.Identifies (parallelIso D E) e ↔ Matches D E e.hom ∧ Matches E D e.inv :=
  and_congr (realizes D E _) (realizes E D _)

end SharpPeriods.GeometricComparison
