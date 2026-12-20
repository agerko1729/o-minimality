module

public import PeriodTensorConnection.Values
public import PeriodTensorConnection.Directions
public import PeriodArithmeticPullback.Solutions
public import PeriodFreeConnection.Fraction

@[expose] public section

/-!
# The chain rule for analytic probes of the principal open
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A}
  (E : ApparentLattice.Extension F q) [IsLocalization.Away q B]

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped Topology AlgebraicGeometry Schemes
variable {n k : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))
  (S : Split A E.lattice) [Smooth (space A).hom] [SheafOfModules.IsLocallyFree S.sh]

open SharpLN.LN Filter
open ArithmeticPullback (speed)
variable {l : ℕ} (p : Space l → Schemes.Point (space B)) (x v : Space l)

omit [Algebra.FormallyEtale A B] [Smooth (space A).hom] in
theorem rates (a : A) : speed (base A B ∘ p) x v a = speed p x v (algebraMap A B a) := by
  have h : evaluateAt (base A B ∘ p) a = evaluateAt p (algebraMap A B a) :=
    funext fun y => (base_read (p y) a).symm
  unfold speed
  rw [h]

omit [Algebra.FormallyEtale A B] [Smooth (space A).hom] in
theorem probe (hp : Probe p x) : Probe (base A B ∘ p) x := by
  have h : Continuous (base A B) := Schemes.continuous_along _
  refine check_probe (full A) _ _ (at_full _) (h.continuousAt.comp hp.continuous) fun c => ?_
  obtain ⟨a,rfl⟩ := (fromRing_bijective (A := A)).2 c
  have e : Op.value (full A) (fromRing (full A) a) ∘ (base A B ∘ p) =
      evaluateAt p (algebraMap A B a) := funext fun y =>
    (evaluate _ (at_full _) a).trans (base_read (p y) a).symm
  rw [e]
  exact FreeConnection.analytic p x hp _

variable (U : Op (space B)) (hx : p x ∈ Op.locus U)
    (δ : Derivation ℂ (Op.ring U) (Op.ring U))

include hx in
theorem rate (hp : Probe p x) (hv : Tangent U p x v δ) (a : B) :
    Op.value U (δ (fromRing U a)) (p x) = speed p x v a := by
  rw [← hv,(scalar p x U hx hp.continuous a).fderiv_eq]
  rfl

variable (V : Op (space A)) (hy : base A B (p x) ∈ Op.locus V)
    (ε : Derivation ℂ (Op.ring V) (Op.ring V))

include hx hy in
theorem slopes (hp : Probe p x) (hv : Tangent U p x v δ) (ht : Tangent V (base A B ∘ p) x v ε)
    (b : Dual S.sh (base A B (p x))) (w : E.lattice) :
    (readings E S (p x) b).eval (((model D F).affine U).apply δ (FreeConnection.lift U w.val)) =
      b.eval ((S.localFlat C E.connection V).apply ε (S.assign V w)) := by
  let t := (readings E S (p x) b).evalMap U.val
  let u := t.comp (copy (fromRing U) (localFrame U r))
  have hs (a : B) (z : Fin r → B) : u (a • z) = read (p x) a • u z := by
    change (readings E S (p x) b).eval (copy _ _ _) = _
    rw [copy_smul,Dual.mul,evaluate U hx]
    rfl
  have ha (z : E.lattice) : u z.val = b.eval (S.assign V z) := reading E S (p x) b U hx V hy z
  have hr (a : A) : Op.value V (ε (fromRing V a)) (base A B (p x)) = speed p x v (algebraMap A B a) :=
    (rate (base A B ∘ p) x v V hy ε (probe p x hp) ht a).trans (rates p x v a)
  rw [FreeConnection.formula,Split.formula,Dual.linear _ U hx,Dual.linear _ V hy]
  simp only [rate p x v U hx δ hp hv,hr]
  have he := weighted E C D (read (p x)) u hs (fun j => speed p x v (D.x j)) w
  simp only [← ArithmeticPullback.chain D p x v hp,smul_eq_mul,ha] at he
  exact he

end SharpPeriods.TensorConnection
