module

public import PeriodFreeConnection.Model
public import PeriodAlgebraicBundle.Geometric

@[expose] public section

/-!
# Pullback of the global frame to a field-valued point
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)

theorem baseField (U : Op (space A)) (h : p.center ∈ U.val) :
    (p.onRing U h).comp (fromRing U) = Schemes.algebraMapOf p := by
  apply Schemes.spec_inj
  rw [Schemes.spec_comp,fromRing,Schemes.spec_recover,Schemes.spec_recover]
  apply Over.OverMorphism.ext
  exact p.factors U h

theorem allCenter : p.center ∈ (⊤ : (space A).left.Opens) := trivial

def fieldFrame (r : ℕ) : Module.Basis (Fin r) L (p.space (sheaf A r)) :=
  (Stalk.basis (frame A r) p.center (allCenter p)).baseChange L

theorem push_gen (U : Op (space A)) (h : p.center ∈ U.val) (i : Fin r) :
    p.push (sheaf A r) U h (localFrame U r i) = fieldFrame p r i := by
  have eq : Stalk.cut (sheaf A r) (show U.val ≤ (full A).val from le_top)
      (localFrame (full A) r i) = localFrame U r i := (frame A r).res le_top le_top i
  rw [← eq,p.push_cut (sheaf A r) (full A) U (show U ≤ full A from (show U.val ≤ ⊤ from le_top)),fieldFrame,
    Module.Basis.baseChange_apply,Stalk.basis_eq]
  rfl

theorem push_lift (U : Op (space A)) (h : p.center ∈ U.val) (w : Fin r → A) :
    p.push (sheaf A r) U h (lift U w) = copy (Schemes.algebraMapOf p) (fieldFrame p r) w := by
  rw [← baseField p U h]
  exact natural_copy (fromRing U) (localFrame U r) (p.onRing U h) (fieldFrame p r)
    (p.push (sheaf A r) U h) (p.push_smul (sheaf A r) U h) (push_gen p U h) w

end SharpPeriods.FreeConnection
