module

public import PeriodTensorConnection.Probe
public import PeriodArithmeticPullback.Comparison
public import PeriodAlgebraicBundle.Disc

@[expose] public section

/-!
# Restriction of horizontal sections and preservation of flat transport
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

variable {O : Set (Schemes.Point (space A))} {w : DualSection S.sh}
  (hw : AlgebraicBundle.Horizontal (S.model C E.connection) O w)

def restrict (w : DualSection S.sh) : DualSection (sheaf B r) :=
  fun y => readings E S y (w (base A B y))

include hw in
theorem good (hp : Probe p x) (hx : p x ∈ base A B ⁻¹' O)
    (U : Op (space B)) (hu : p x ∈ Op.locus U) (δ : Derivation ℂ (Op.ring U) (Op.ring U))
    (ht : Tangent U p x v δ) (a : Op.sections U (sheaf B r)) :
    Equation.Good (model D F) (restrict E S w) U p x v δ a := by
  let t := base A B ∘ p
  have h := probe (A := A) p x hp
  obtain ⟨J,hJ,_⟩ := AlgebraicBundle.shrink S.sh ⊤ (Schemes.origin (t x)) trivial
  have hi : t x ∈ Op.locus J.U := hJ
  obtain ⟨ε,he⟩ := J.tangent_exists h hi v
  let H := Equation.moduleOf (model D F) (restrict E S w) U p x v δ hp hu ht
  have gen (c : E.lattice) : FreeConnection.lift U c.val ∈ H := by
    have eq : Equation.read (restrict E S w) U p (FreeConnection.lift U c.val) =ᶠ[𝓝 x]
        Equation.read w J.U t (S.assign J.U c) := by
      filter_upwards [hp.continuous.eventually ((Op.open_locus U).eventually_mem hu),
        h.continuous.eventually ((Op.open_locus J.U).eventually_mem hi)] with y hy hy'
      exact reading E S (p y) (w _) U hy J.U hy' c
    refine ⟨(hw.analytic _ _ h hx J.U hi _).congr eq.symm,?_⟩
    rw [eq.fderiv_eq]
    exact (hw.rule _ _ h hx J.U hi v ε he _).trans (slopes E C D S p x v U hu δ J.U hi ε hp ht he _ c).symm
  have basis (i : Fin r) : localFrame U r i ∈ H := by
    obtain ⟨d,c,hc,eq⟩ := clears E (standard B r i)
    obtain ⟨b,hb⟩ := (hc.map (fromRing U)).exists_left_inv
    have hh := H.smul_mem b (gen c)
    rwa [← eq,FreeConnection.lift,copy_smul,copy_standard,smul_smul,hb,one_smul] at hh
  change a ∈ H
  rw [← (localFrame U r).sum_repr a]
  exact H.sum_mem fun i _ => H.smul_mem _ (basis i)

def pull : ArithmeticPullback.Pull (S.model C E.connection) (model D F) (base A B) where
  continuous := Schemes.continuous_along _
  equiv := readings E S
  solutions hg := {
    analytic p x hp hx U hu a := (good E C D S p x 0 hg hp hx U hu 0 (Tangent.zero hu) a).1
    rule p x hp hx U hu v δ ht a := (good E C D S p x v hg hp hx U hu δ ht a).2 }

def identifies [Smooth (space B).hom] :
    ArithmeticPullback.Identifies (model D F) (S.model C E.connection) id (base A B) where
  equiv y := ((pull E C D S).equiv y).symm
  carry γ h z hz := by
    apply (pull E C D S).backward _ h
    simpa only [LinearEquiv.apply_symm_apply,id_eq,Function.id_comp] using hz

end SharpPeriods.TensorConnection
