module

public import PeriodFilteredAction.Order
public import PeriodHodgeBundles.Filtration
public import PeriodAlgebraicBundleAction.Sheaf

@[expose] public section

/-!
# Algebraic bifiltrations as filtered left differential modules
-/

namespace SharpPeriods.FilteredAction

open Set Function AlgebraicBundle AlgebraicBundleAction

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeBundles
open scoped Classical AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {M : S.left.Modules} (D : DModule M)
theorem respects (G : ℤ → Part M) (hd : ∀ p, G (p+1) ≤ G p)
    (hl : ∀ p, (G (p+1)).Lowers (G p) D.connection) : Respects D G := by
  intro U P n hp p a ha
  let T := fun j => (G j).sections U
  have hh : Antitone T := antitone_int_of_succ_le fun i => hd i U
  exact compatible (D.affine U) T hh (fun i d _ h => (hl i).mem _ _ U d h) n P hp p a ha

theorem preserves (W : Part M) (h : W.Lowers W D.connection) : Preserves D W := by
  intro U P s hs
  obtain ⟨n,hn⟩ := P.prop
  exact respects D (fun _ => W) (fun _ _ => le_rfl) (fun _ => h) U P n hn 0 s hs

variable {l : ℕ} {d : Fin l → ℕ} {F : Connection M}

def filtered (e : D.connection = F) (B : Bifiltered F d) : FilteredLeft D d where
  W := B.W
  G := B.G
  H := B.H
  shift := B.shift
  induced := B.induced
  increases := B.increases
  decreases := B.decreases
  submodule i := preserves D _ (by rw [e]; exact B.stable i)
  compatible := respects D _ B.decreases (by rw [e]; exact B.griffiths)

def underlying (e : D.connection = F) (B : FilteredLeft D d) : Bifiltered F d where
  W := B.W
  G := B.G
  H := B.H
  shift := B.shift
  induced := B.induced
  increases := B.increases
  decreases := B.decreases
  stable i := by rw [← e]; exact B.algebraic.stable i
  griffiths p := by rw [← e]; exact B.algebraic.griffiths p

def equivalence (e : D.connection = F) : Bifiltered F d ≃ FilteredLeft D d where
  toFun := filtered D e
  invFun := underlying D e
  left_inv _ := rfl
  right_inv _ := rfl

def left (B : Bifiltered F d) : FilteredLeft (lift F) d :=
  filtered (lift F) (AlgebraicBundleAction.underlying F) B

theorem recovers (B : Bifiltered F d) : underlying _ (AlgebraicBundleAction.underlying F) (left B) = B := rfl

end
end SharpPeriods.FilteredAction
