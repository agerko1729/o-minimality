module

public import PeriodSchmidFrames.Moving

@[expose] public section

/-!
# The genuine pure period map in the chosen quotient coordinates
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)

variable [TopologicalSpace X] {A : Hodge.Germs V} {test : (ℂ → X) → ℂ → Prop} {l r : ℕ}
  (F : Hodge.Variation A test l) (i : Fin l) {L U : Submodule ℂ (Vec R)} (B : SchmidCoordinates.Frame L U r)

namespace Moving
variable {Y F i} (h : Moving Y F i (L := L) (U := U)) {z : ℂ}

def fibre (hz : z∈upper) := (F.polar (Y.p z) i r (lift Y B z) (h.basis B hz)).some
def Q := (h.fibre B Hodge.i_upper).Q
def P (j : ℕ) (z : ℂ) := if u : z∈upper then (h.fibre B u).P j else 0

theorem inner_eq (hz : z∈upper) (v w : Vec r) :
    Hodge.gram (h.Q B) v w=(F.fibre _).form i (lift Y B z v) (lift Y B z w) := by
  rw [Q,Hodge.Filtered.Presentation.pairing]
  exact Hodge.constant_on_upper (f := fun t => (F.fibre _).form i (lift Y B t v) (lift Y B t w))
    (fun t ht => (F.pull Y h.cont h.test h.flat).forms i t ht (B.s v) (B.s w)
      ((h.basis B ht).mem v) ((h.basis B ht).mem w)) Hodge.i_upper hz

theorem gram_eq (hz : z∈upper) : h.Q B=(h.fibre B hz).Q :=
  Hodge.gram_ext fun v w => (h.inner_eq B hz v w).trans ((h.fibre B hz).pairing v w).symm

theorem polarized (hz : z∈upper) : Hodge.Polarized (F.depth i) (h.Q B) (fun j => h.P B j z) := by
  rw [h.gram_eq B hz]
  simpa only [P,dite_eq_left hz] using (h.fibre B hz).polarized

theorem space (hz : z∈upper) {j : ℕ} (t : j≤F.depth i+1) (v : Vec r) :
    h.P B j z *ᵥ v=v ↔ lift Y B z v∈(F.fibre _).step i j := by
  rw [P,dite_eq_left hz]
  exact (h.fibre B hz).space j t v

def pure : Hodge.Pure upper r (F.depth i) where
  isOpen := Hodge.open_upper
  Q := h.Q B
  unit := (h.fibre B Hodge.i_upper).unit
  herm := (h.fibre B Hodge.i_upper).herm
  P := h.P B
  polarized _ u := h.polarized B u
  horizontal z u j v := by
    apply (h.horizontal B u j v).transverse (fun x => (h.space B u (by omega) x).mpr)
    filter_upwards [Hodge.open_upper.mem_nhds u] with w hw
    exact ⟨(h.polarized B hw).nested _ _ le_rfl (by omega),h.space B hw (by omega)⟩
end Moving


end SharpPeriods.SchmidFrames
