module

public import PeriodFreeConnection.Dual

@[expose] public section

/-!
# The coordinate equations tested on holomorphic probes
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

open SharpLN.LN
variable {l : ℕ} (p : Space l → Schemes.Point (space A)) (x v : Space l)


def evaluateAt (a : A) (z : Space l) := read (p z) a

theorem scalar (U : Op (space A)) (hx : p x ∈ Op.locus U) (hc : ContinuousAt p x) (a : A) :
    Op.value U (fromRing U a) ∘ p =ᶠ[𝓝 x] evaluateAt p a :=
  (hc.eventually ((Op.open_locus U).eventually_mem hx)).mono fun _ h => evaluate U h a

theorem analytic (h : Probe p x) (a : A) : AnalyticAt ℂ (evaluateAt p a) x :=
  (h.analytic _ (at_full _) _).congr (scalar p x _ (at_full _) h.continuous a)

def slope (w : Fin r → ℂ) (a : Fin r → A) :=
  ∑ i, fderiv ℂ (evaluateAt p (D.x i)) x v * value (p x) w (F.apply (D.component i) a)

theorem slope_eq (hp : Probe p x) (U : Op (space A)) (hx : p x ∈ Op.locus U)
    (δ : Derivation ℂ (Op.ring U) (Op.ring U)) (ht : Tangent U p x v δ)
    (b : Dual (sheaf A r) (p x)) (a : Fin r → A) :
    slope D F p x v (row (p x) r b) a = b.eval (((model D F).affine U).apply δ (lift U a)) := by
  rw [formula,Dual.linear _ U hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [lift_eval _ U hx,← (scalar p x U hx hp.continuous (D.x i)).fderiv_eq,ht]

abbrev Row (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) := Schemes.Point (space A) → Fin r → ℂ

def Solves (O : Set (Schemes.Point (space A))) (z : Row A r) : Prop :=
  ∀ {l} (q : Space l → Schemes.Point (space A)) (t : Space l), Probe q t → q t ∈ O →
    ∀ j, AnalyticAt ℂ (fun s => z (q s) j) t ∧ ∀ w,
      fderiv ℂ (fun s => z (q s) j) t w = slope D F q t w (z (q t)) (standard A r j)

def dual (z : Row A r) : DualSection (sheaf A r) :=
  fun y => (row y r).symm (z y)

@[simp] theorem row_dual (z : Row A r) (y : Schemes.Point (space A)) : row y r (dual z y) = z y :=
  LinearEquiv.apply_symm_apply ..

end SharpPeriods.FreeConnection
