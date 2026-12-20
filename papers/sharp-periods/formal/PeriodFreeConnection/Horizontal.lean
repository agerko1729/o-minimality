module

public import PeriodFreeConnection.Probe
public import PeriodAlgebraicBundle.Frames

@[expose] public section

/-!
# Horizontal period rows give horizontal covectors on every affine open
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


variable {D F p x v} {O : Set (Schemes.Point (space A))} {z : Row A r}

theorem Solves.good (h : Solves D F O z) (hp : Probe p x) (hx : p x ∈ O)
    (U : Op (space A)) (hu : p x ∈ Op.locus U) (δ : Derivation ℂ (Op.ring U) (Op.ring U))
    (ht : Tangent U p x v δ) (a : Op.sections U (sheaf A r)) :
    Equation.Good (model D F) (dual z) U p x v δ a := by
  let H := Equation.moduleOf (model D F) (dual z) U p x v δ hp hu ht
  have gen (i : Fin r) : localFrame U r i ∈ H := by
    have e : Equation.read (dual z) U p (localFrame U r i) =ᶠ[𝓝 x] (fun s => z (p s) i) := by
      filter_upwards [hp.continuous.eventually ((Op.open_locus U).eventually_mem hu)] with t h
      rw [Equation.read,gen_eval _ U h,row_dual]
    obtain ⟨ha,hd⟩ := h p x hp hx i
    refine ⟨ha.congr e.symm,?_⟩
    rw [e.fderiv_eq,hd]
    have eq := slope_eq D F p x v hp U hu δ ht (dual z (p x)) (standard A r i)
    rw [row_dual,lift,copy_standard] at eq
    exact eq
  change a ∈ H
  rw [← (localFrame U r).sum_repr a]
  exact H.sum_mem fun i _ => H.smul_mem _ (gen i)

theorem Solves.horizontal (h : Solves D F O z) :
    AlgebraicBundle.Horizontal (model D F) O (dual z) where
  analytic _ _ hp hx U hu a := (h.good hp hx U hu 0 (Tangent.zero hu) a).1
  rule _ _ hp hx U hu _ δ ht a := (h.good hp hx U hu δ ht a).2

end SharpPeriods.FreeConnection
