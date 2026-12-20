module

public import PeriodFreeConnection.Sheaf
public import PeriodFreeConnection.Restriction

@[expose] public section

/-!
# Realization of an affine flat differential module on the scheme
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))


def model : Connection (sheaf A r) where
  affine U := flat D F (fromRing U) (localFrame U r)
  res {U V} h {δ ε} he w := by
    let g := Op.res U V h
    let q := Stalk.cut (sheaf A r) (show V.val ≤ U.val from h)
    have l := natural D F (fromRing U) (localFrame U r) δ g (localFrame V r) q
      (cut U V h) ((frame A r).res le_top (show V.val ≤ U.val from h)) ε he w
    rw [show g.comp (fromRing U) = fromRing V from res_on _ _ h] at l
    exact l

def lift (U : Op (space A)) (w : Fin r → A) := copy (fromRing U) (localFrame U r) w

def section_ (w : Fin r → A) : Γ(sheaf A r,⊤) := lift (full A) w

theorem lift_cut (U V : Op (space A)) (h : V ≤ U) (w : Fin r → A) :
    Stalk.cut _ (show V.val ≤ U.val from h) (lift U w) = lift V w := by
  have l := natural_copy (fromRing U) (localFrame U r) (Op.res U V h) (localFrame V r)
    (Stalk.cut (sheaf A r) (show V.val ≤ U.val from h)) (cut U V h)
    ((frame A r).res le_top (show V.val ≤ U.val from h)) w
  rwa [res_on] at l

theorem formula (U : Op (space A)) (δ : Derivation ℂ (Op.ring U) (Op.ring U)) (w : Fin r → A) :
    ((model D F).affine U).apply δ (lift U w) =
      ∑ i, δ (fromRing U (D.x i)) • lift U (F.apply (D.component i) w) :=
  flat_copy D F (fromRing U) (localFrame U r) δ w

end SharpPeriods.FreeConnection
