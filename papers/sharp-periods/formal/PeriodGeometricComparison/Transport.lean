module

public import PeriodGeometricPeriods.Travel
public import PeriodArithmeticPullback

@[expose] public section

/-!
# Maps on actual relative cycles induce maps on solution germs
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods AlgebraicBundle
open scoped Schemes

variable {S T : Schemes.Space} [Smooth S.hom] [Smooth T.hom]
  (P : Pair S) (Q : Pair T) (f : T ⟶ S)

structure Compatible where
  toCycle : ∀ x, Q.cycles x ≃ₗ[ℂ] P.cycles (Schemes.along f x)
  along : ∀ {x y} (γ : Path x y) {a b}, Q.Travels γ a b →
    P.Travels (γ.map (Schemes.continuous_along f)) (toCycle x a) (toCycle y b)

variable {P Q f} (C : Compatible P Q f)
  (D : Image P) (E : Image Q)

def Compatible.dual (x : Schemes.Point T) : Dual E.M x ≃ₗ[ℂ] Dual D.M (Schemes.along f x) :=
  ((E.dual x).symm.trans (C.toCycle x)).trans (D.dual _)

theorem Compatible.constant {x y : Schemes.Point T} (γ : Path x y) (a : ∀ t, Q.cycles (γ t))
    (ha : Q.space.constant Q.degree γ a) :
    P.space.constant P.degree (γ.map (Schemes.continuous_along f)) (fun t => C.toCycle (γ t) (a t)) := by
  intro i j
  have : ContractibleSpace unitInterval := RelativeBetti.Local.interval
  let δ := PathConnectedSpace.somePath i j
  apply (RelativeBetti.Local.segment P.space P.degree (γ.map (Schemes.continuous_along f)) P.stable δ _ _).mp
  exact C.along (δ.map γ.continuous) ((RelativeBetti.Local.segment Q.space Q.degree γ Q.stable δ _ _).mpr (ha i j))

def Compatible.identifies : ArithmeticPullback.Identifies E.F D.F id (Schemes.along f) where
  equiv := C.dual D E
  carry γ hγ w hw := by
    let δ : Path (γ 0) (γ 1) := ⟨⟨γ,hγ⟩,rfl,rfl⟩
    let a := fun t => (E.dual (δ t)).symm (w t)
    have he : (fun t => E.dual (δ t) (a t)) = w := funext fun t => (E.dual _).apply_symm_apply _
    have hc : Q.space.constant Q.degree δ a := (E.transports δ a).mp (by rw [he]; exact hw)
    exact (D.transports (δ.map (Schemes.continuous_along f)) _).mpr (C.constant δ a hc)

end SharpPeriods.GeometricComparison
