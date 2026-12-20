module

public import PeriodAlgebraicBundleForms.Affine
public import PeriodMixed.Operations

@[expose] public section

/-!
# The connection on relative forms of an individual affine node
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open Cartan

variable {I R K : Type} [CommRing R] [Field K] [Algebra K R] {n : ℕ}
  {D : Calculus K (Fin n)}

structure Node (D : Calculus K (Fin n)) (I R : Type) [CommRing R] [Algebra K R] where
  frame : Frame (Fin n ⊕ I) R
  commute : Cartan.commute frame
  const : ∀ i (a : K), (frame (.inr i)).op (algebraMap K R a) = 0
  lift : ∀ i (a : K), (frame (.inl i)).op (algebraMap K R a) = algebraMap K R (D.diff i a)

namespace Node

variable (P : Node D I R)

theorem scale (a : K) (w : Form I R) : a • w = algebraMap K R a • w :=
  funext fun _ => Algebra.smul_def _ _

def d : Module.End K (Form I R) where
  toAddHom := (exterior (rel P.frame)).toAddHom
  map_smul' a w := by
    change exterior (rel P.frame) (a • w) = a • exterior (rel P.frame) w
    rw [scale,exterior_const (rel P.frame) (fun i => P.const i a),scale]

def groups : Gauss.Groups K (Form I R) where
  closed := (forms I R).restrictScalars K ⊓ P.d.ker
  exact := ((forms I R).restrictScalars K).map P.d
  le := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(show Skew x from hx).exterior,
      Cartan.square (D := rel P.frame) (fun i j => P.commute (.inr i) (.inr j)) x⟩

def action : Connection D (Form I R) where
  op i := act (P.frame (.inl i))
  product i a x := by
    rw [scale,act_smul,P.lift,scale (D.diff i a),scale a]
  commute i j x := funext fun u => P.commute (.inl i) (.inl j) (x u)

theorem acts (i : Fin n) (w : Form I R) :
    P.action.op i (P.d w) = P.d (P.action.op i w) :=
  acts_exterior (D := rel P.frame) (P.frame (.inl i)) (fun j => P.commute (.inl i) (.inr j)) w

theorem closed : Mixed.Stable P.action P.groups.closed := by
  intro i w hw
  refine ⟨(show Skew w from hw.1).act _,?_⟩
  change P.d (P.action.op i w) = 0
  rw [← P.acts,show P.d w = 0 from hw.2,map_zero]

theorem exactStable : Mixed.Stable P.action P.groups.exact := by
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨P.action.op i x,(show Skew x from hx).act _, (P.acts i x).symm⟩

def connection := (Mixed.induced P.groups P.closed P.exactStable).connection

theorem rule {w : Form I R} (hw : w ∈ P.groups.closed) (i : Fin n) :
    P.connection.op i (P.groups.quotient w) = P.groups.quotient (P.action.op i w) :=
  (Mixed.induced P.groups P.closed P.exactStable).act_eq hw i

end Node

end SharpPeriods.DiagramKatz
