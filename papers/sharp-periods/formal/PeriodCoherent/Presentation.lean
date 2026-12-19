module

public import PeriodCoherent.Rows

@[expose] public section

/-!
# Localization preserves homogeneous generators and relations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M] {j : ℕ}

namespace Pieces
variable (W : Pieces ι A M) (d : Fin j → ℤ) (f : Free ι A j →ₗ[Poly ι A] M)
  (h : ∀ b, ((twist ι A d).piece b).map (f.restrictScalars A) = W.piece b)
  (c : ℤ) (S : Finset ι)

include h in
theorem local_map : ((twist ι A d).localPiece c S).map ((Away.send (mon A S) f).restrictScalars A) =
    W.localPiece c S := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨k,x,hx,rfl⟩ := ((twist ι A d).mem_local c S).mp hv
    refine (W.mem_local c S).mpr ⟨k,f x,?_,(Away.send_fraction _ _ _ _).symm⟩
    rw [← h]
    exact ⟨x,hx,rfl⟩
  · intro w hw
    obtain ⟨k,x,hx,rfl⟩ := (W.mem_local c S).mp hw
    rw [← h] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact ⟨_,((twist ι A d).mem_local c S).mpr ⟨k,u,hu,rfl⟩,Away.send_fraction _ _ _ _⟩

theorem local_relations : (relations d f).localPiece c S =
    (twist ι A d).localPiece c S ⊓ ((Away.send (mon A S) f).restrictScalars A).ker := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨k,x,hx,rfl⟩ := ((relations d f).mem_local c S).mp hv
    refine ⟨((twist ι A d).mem_local c S).mpr ⟨k,x,hx.1,rfl⟩,?_⟩
    change Away.send _ f (Away.fraction _ _ _ _) = 0
    rw [Away.send_fraction,show f x = 0 from hx.2,map_zero]
  · rintro v ⟨hv,hz⟩
    obtain ⟨k,x,hx,rfl⟩ := ((twist ι A d).mem_local c S).mp hv
    change Away.send _ f (Away.fraction _ _ _ _) = 0 at hz
    rw [Away.send_fraction] at hz
    have ht : Away.unit M (mon A S) (f x) = 0 := by rw [← Away.clear _ k,hz,smul_zero]
    obtain ⟨t,ht⟩ := Away.vanish _ ht
    refine ((relations d f).mem_local c S).mpr ⟨k+t,_,⟨(twist ι A d).raise c S hx t,?_⟩,Away.shift _ _ _ _⟩
    exact (map_smul f _ _).trans ht

end Pieces

end SharpPeriods.Coherent
