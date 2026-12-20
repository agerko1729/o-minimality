module

public import PeriodRationalHodge.Weights

@[expose] public section

/-!
# Transport of graded lattices and complex conjugation along paths
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricComparison HodgeBundles
open Hodge.Decomposition MixedComparison
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {D : Image P} {B : Bifiltered D.F depth} (z : Data P depth)

open RelativeBetti unitInterval
variable {s t : Schemes.Point S} (γ : Path s t) (u : I) {x : Schemes.Point S} (hx : γ u = x)

variable (P)

abbrev fiber := along P.space P.degree P.stable γ u hx

theorem lattice : Agrees (fiber P γ u hx) (P.lattice.carrier s) (P.lattice.carrier x) :=
  transport P.space P.degree P.stable γ u hx (contracts_scheme S).joins _ P.lattice.parallel

variable {P z} (w : Weights z)
include w

theorem moves (i : Fin (l+1)) : Agrees (fiber P γ u hx) (z.1.W s i) (z.1.W x i) :=
  transport P.space P.degree P.stable γ u hx (contracts_scheme S).joins (fun a => z.1.W a i) (w.parallel i)

variable (i : Fin l)

def act : z.1.grade s i ≃ₗ[ℂ] z.1.grade x i :=
  map (fiber P γ u hx) (moves γ u hx w i.castSucc) (moves γ u hx w i.succ)

theorem class_eq (a : z.1.high s i) :
    z.1.cls x i (fiber P γ u hx a.val) = act γ u hx w i ((z.1.low s i).mkQ a) := by
  unfold Flags.cls
  have h : fiber P γ u hx a.val ∈ z.1.high x i := (moves γ u hx w i.succ a.val).mpr a.property
  rw [dite_eq_left h]
  rfl

theorem preserves_integral : Agrees (act γ u hx w i) (Z z s i) (Z z x i) := maps _ _ _ (lattice P γ u hx)

theorem rationals : Agrees (act γ u hx w i) (Q z s i) (Q z x i) := by
  rw [← fraction_eq,← fraction_eq]
  exact agrees_fractions _ (preserves_integral γ u hx w i)

theorem intertwines (r : RationalData z) (v : z.1.grade s i) :
    (z.2.H x i).conjugate (act γ u hx w i v) = act γ u hx w i ((z.2.H s i).conjugate v) := by
  rw [unique w r,unique w r]
  exact natural _ _ (act γ u hx w i).toLinearMap
    (fun a ha => integral _ ((preserves_integral γ u hx w i a).mpr ha)) v

end SharpPeriods.RationalHodge
