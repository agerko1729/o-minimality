module

public import PeriodFreeConnection.Affine

@[expose] public section

/-!
# The free sheaf of a fixed rank and its frame on every open
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}


abbrev sheaf (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) : (space A).left.Modules :=
  SheafOfModules.free (Fin r)

instance : SheafOfModules.IsFiniteType (sheaf A r) := by
  let G := SheafOfModules.free.generatingSections (R := (space A).left.ringCatSheaf) (Fin r)
  exact ⟨⟨G.localGeneratorsData,⟨fun _ => ⟨inferInstanceAs (Finite (Fin r))⟩⟩⟩⟩

def trivialization (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) :
    Frame.Triv (sheaf A r) ⊤ (Fin r) := by
  let G := SheafOfModules.free.generatingSections (R := (space A).left.ringCatSheaf) (Fin r)
  have h : IsIso (G.localGeneratorsData.generators (⊤ : (space A).left.Opens)).π :=
    (inferInstance : G.localGeneratorsData.IsLocallyFreeData).isIso _
  exact @asIso _ _ _ _ _ h

abbrev frame (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) :
    Frame.Basis (sheaf A r) ⊤ where
  r := r
  frame h := Frame.basis (trivialization A r) h
  res h k i := by rw [Frame.basis_eq,Frame.basis_eq,Frame.vec_res]

abbrev localFrame (U : Op (space A)) (r : ℕ) :
    Module.Basis (Fin r) (Op.ring U) (Op.sections U (sheaf A r)) :=
  (frame A r).frame le_top

theorem cut (U V : Op (space A)) (h : V ≤ U) (b : Op.ring U) (w : Op.sections U (sheaf A r)) :
    Stalk.cut _ (show V.val ≤ U.val from h) (b • w) =
    Op.res U V h b • Stalk.cut _ (show V.val ≤ U.val from h) w :=
  PresheafOfModules.map_smul (sheaf A r).val (homOfLE (show V.val ≤ U.val from h)).op b w

end SharpPeriods.FreeConnection
