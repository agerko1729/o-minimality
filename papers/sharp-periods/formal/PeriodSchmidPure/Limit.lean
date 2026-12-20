module

public import PeriodSchmidPure.Metric

@[expose] public section

/-!
# Opposition of the two limiting filtrations for a polarized variation
-/

noncomputable section

namespace SharpPeriods.SchmidPure

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
open Hodge (Flag upper Pure)
open SchmidScale (weight)
variable {n : ℕ} (F : Flag upper r n) {z : ℂ} (hz : z∈upper)


open SchmidScale (Approaches rank)
open SchmidOrbit (Keeps)
open SchmidCoordinates (Lefschetz)
variable {F} {N : Mat r} {d : Fin r → ℤ} {X Y : SchmidScale.Flag r}

structure LimitFlags (F : Flag upper r n) (N : Mat r) (X Y : SchmidScale.Flag r) : Prop where
  down : Keeps N X (-1)
  up : Keeps N Y 1
  dims : ∀ p,rank (X p)+rank (Y p)=r
  first : ∀ p,∃ b,Approaches (Complex.I • N) b (fun t => (family F t).top p) (X p)
  second : ∀ p,∃ b,Approaches (-(Complex.I • N)) b (fun t => (family F t).bottom p) (Y p)

theorem keeps {s : ℤ} (h : Keeps N X s) (a : ℂ) : Keeps (a • N) X s := by
  intro p v u
  rw [smul_mulVec]
  exact Submodule.smul_mem _ _ (h p v u)

theorem rescaled_metric (h : Deck F N) (j : Lefschetz N d) (w : IsNilpotent N)
    (v : LimitFlags F N X Y) :
    (∀ i j,d i+d j<0 → F.Q i j=0) ∧ ∃ U : Pieces r (n+1),SchmidScale.Limit d (Complex.I • N) F.Q U X Y := by
  have t : Lefschetz (-N) d := by simpa using j.smul (-1) (by norm_num)
  have basis (i) : Pi.single i 1∈RelativeMonodromy.centered (-N).mulVecLin (d i) := by
    rw [← t.canonical w.neg]
    intro k hk
    simp [show k≠i by rintro rfl;omega]
  obtain ⟨l,u,s,U,m,q,a,g⟩ := SchmidMatrix.compact F.grading (-N) F.Q d (family F)
    (h.periodic F) j.sum basis (by
      intro x hx
      change F.Q * F.operator Hodge.parity (height x)=_
      rw [family_eq F hx,operators F (high hx)]
      rfl) (by intro x hx i;rw [family_eq F hx];exact orth F _ i)
  let _ := u
  have y : SchmidScale.Input d (Complex.I • N) F.Q (family F) X Y :=
    ⟨(j.smul _ Complex.I_ne_zero).drops,w.smul _,imaginary (skew w h.isometry),
      keeps v.down _, keeps v.up _, v.dims,v.first,v.second⟩
  exact ⟨SchmidMatrix.vanishes d F.Q s q,U,y.limit s m q a g⟩

theorem rescaled (h : Deck F N) (j : Lefschetz N d) (w : IsNilpotent N)
    (v : LimitFlags F N X Y) :
    ∃ U : Pieces r (n+1),SchmidScale.Limit d (Complex.I • N) F.Q U X Y :=
  (rescaled_metric h j w v).2

theorem opposition (h : Deck F N) (j : Lefschetz N d) (w : IsNilpotent N)
    (v : LimitFlags F N X Y) (k p : ℤ) :
    SchmidScale.Pair (X p) (Y (p-k)) (weight d (k-1)) (weight d k) :=
  (rescaled h j w v).choose_spec.opposed k p


end SharpPeriods.SchmidPure
