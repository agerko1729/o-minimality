module

public import PeriodRelativeBettiMonodromy.Deck
public import PeriodRelativeBettiMonodromy.Operators

@[expose] public section

/-!
# A rank-uniform unipotence identity on actual relative homology and cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Matrix Module Exponential CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods
open scoped Schemes Topology
open Set Filter Function

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ} {M : Mat r}

theorem from_matrix (f : V ≃ₗ[ℂ] V) (b : (Fin r → ℂ) ≃ₗ[ℂ] V)
    (h : ∀ v, f (b v) = b (M *ᵥ v)) {k n : ℕ} (he : (M^k-1)^n = 0) : Killed f k n := by
  let g := (b.trans f).trans b.symm
  have e : g.toLinearMap = endo M := by
    refine LinearMap.ext fun v => ?_
    change b.symm (f (b v)) = M *ᵥ v
    rw [h,b.symm_apply_apply]
  have hg : Killed g k n := by
    unfold Killed
    rw [e]
    simpa only [map_pow,map_sub,map_one,map_zero] using congrArg toLinAlgEquiv' he
  exact quotient g f b.toLinearMap.toAddMonoidHom (fun v => b.apply_symm_apply _) b.surjective hg

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {s : Schemes.Point S}

def rank (s : Schemes.Point S) := Module.finrank ℂ (P.cycles s)

def Bound (γ : Path s s) : Prop := Killed (cycles P γ) (exponent (rank P s)) (rank P s)

theorem Bound.cohomology {γ : Path s s} (h : Bound P γ) :
    Killed (forms P γ) (exponent (rank P s)) (rank P s) :=
  dual _ (inverse _ h)

variable {P} (D : GeometricPeriods.Image P) (Y : DiscTransport D.F M)
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

theorem rank_eq (w : ℂ) : rank P (Y.p w) = r := by
  unfold rank
  rw [← (cycleFrame D Y w).finrank_eq,finrank_fin_fun]

theorem controlled (h : (M^exponent r-1)^r = 0) : Bound P (project D Y a ha) := by
  unfold Bound
  rw [rank_eq D Y]
  exact from_matrix _ _ (cycles_deck D Y a ha) h

theorem quasi (h : QuasiUnipotent M) : Bound P (project D Y a ha) :=
  controlled D Y a ha (uniform_disc D Y h)

end SharpPeriods.RelativeBetti.Monodromy
