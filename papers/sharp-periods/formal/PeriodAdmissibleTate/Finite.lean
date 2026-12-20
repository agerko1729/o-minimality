module

public import PeriodAdmissibleTate.Quotient
public import PeriodRationalHodge

@[expose] public section

/-!
# Graded Hodge preservation implies finite order on that grade
-/

noncomputable section

namespace SharpPeriods.AdmissibleTate

open Set Function RelativeBetti
open Hodge.Decomposition
open scoped ComplexOrder
set_option autoImplicit false

open AlgebraicGeometry GeometricPeriods AdmissibleBetti
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {z : MixedComparison.Data P depth} {s : Schemes.Point S} {γ : Path s s}
  (w : RationalHodge.Weights z) (r : RationalHodge.RationalData z)
abbrev act (i : Fin l) (δ : Path s s) := (RationalHodge.act δ 1 δ.target w i).toLinearMap

/-- Membership of the geometric loop action in the stabilizer of the
pure decomposition. For arbitrary variations this is an extra hypothesis. -/
def Typed (δ : Path s s) := ∀ i j,MapsTo (act w i δ) ((z.2.H s i).H j) ((z.2.H s i).H j)

include r

theorem isometry (h : Typed w γ) (i : Fin l) : Isometry (z.2.H s i) (act w i γ) :=
  ⟨RationalHodge.intertwines γ 1 γ.target w i r,
    RationalHodge.pairing γ 1 γ.target w i r,h i⟩

theorem order (q : Monodromy.Conclusion P γ) (h : Typed w γ) (i : Fin l) :
    (act w i γ) ^ e P s=1 :=
  (isometry w r h i).order (q.homology.weights w i)

theorem trivial (q : Monodromy.Conclusion P γ) (h : Typed w γ) :
    AdmissibleGraded.Trivial (TC P γ ^ e P s-1) (z.1.W s) :=
  fun i => quotient (Monodromy.forms P γ) (RationalHodge.moves γ 1 γ.target w i.castSucc)
    (RationalHodge.moves γ 1 γ.target w i.succ) (order w r q h i)

theorem trivialQ (q : Monodromy.Conclusion P γ) (h : Typed w γ) :
    AdmissibleGraded.Trivial (TQ P γ ^ e P s-1) (rational z.1.W s) := by
  intro i x hx
  have v := trivial w r q h i (show Monodromy.scalar P s x ∈ z.1.W s i.succ from hx)
  change Monodromy.scalar P s ((TQ P γ ^ e P s-1) x) ∈ z.1.W s i.castSucc
  exact (RelativeBetti.Monodromy.powers (Monodromy.moveQ P γ) (Monodromy.forms P γ)
    (Monodromy.scalar P s).toAddMonoidHom (Monodromy.move_value P γ) (e P s) 1 x) ▸ v


end SharpPeriods.AdmissibleTate
