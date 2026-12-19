module

public import PeriodCoherent.Rows
public import PeriodKoszul.Index

@[expose] public section

/-!
# Projective restriction maps and the fixed-degree Čech diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M] [LinearOrder ι]

namespace Pieces
variable (W : Pieces ι A M) (c : ℤ) {S T U : Finset ι}

theorem restrict_mem (h : S ⊆ T) {v : Away.Loc (mon A S) M} (hv : v ∈ W.localPiece c S) :
    Away.restrict M (prod_sub (vars ι A) h) v ∈ W.localPiece c T := by
  obtain ⟨k,x,hx,rfl⟩ := (W.mem_local c S).mp hv
  have he : mon A T = mon A (T \ S) * mon A S := (prod_sdiff h).symm
  rw [Away.restrict_fraction _ he]
  refine (W.mem_local c T).mpr ⟨k,_,?_,rfl⟩
  have hm := W.mul (prod_forms (T \ S) k) hx
  have ht : (T \ S).card + S.card = T.card := card_sdiff_add_card_eq_card h
  rwa [show weightAt c k T = (↑(k * (T \ S).card) : ℤ) + weightAt c k S by
    unfold weightAt
    rw [← ht]
    push_cast
    ring]

def res (h : S ⊆ T) : W.localPiece c S →ₗ[A] W.localPiece c T :=
  ((Away.restrict M (prod_sub (vars ι A) h)).restrictScalars A).restrict (fun _ hv => W.restrict_mem c h hv)

theorem res_comp (h : S ⊆ T) (g : T ⊆ U) (x : W.localPiece c S) :
    W.res c g (W.res c h x) = W.res c (h.trans g) x :=
  Subtype.ext (Away.restrict_comp (prod_sub (vars ι A) h) (prod_sub (vars ι A) g) x.val)

theorem boundary_mem {v : Cochains M (vars ι A)} (hv : v ∈ W.sections c) :
    boundary M (vars ι A) v ∈ W.sections c := by
  refine (W.mem_sec c _).mpr fun S => (W.localPiece c S).sum_mem fun i _ => ?_
  exact (W.localPiece c S).toAddSubgroup.zsmul_mem
    (W.restrict_mem c (erase_subset i S) (hv _ (Set.mem_univ _))) _

variable [Fintype ι]

def diagram : Cartan.Diagram (index ι) (fun S => W.localPiece c S.val) :=
  Koszul.diagram (fun h => (W.res c h).toAddMonoidHom) (W.res_comp c)

abbrev OpenRow := ∀ S : Face ι, W.localPiece c S.val

def cech : W.OpenRow c →ₗ[A] W.OpenRow c where
  toFun := (W.diagram c).boundary
  map_add' := map_add _
  map_smul' a x := by
    funext S
    change ∑ T : Face ι, incidence S.val T.val • (W.diagram c).send S T (a • x T) =
      a • ∑ T : Face ι, incidence S.val T.val • (W.diagram c).send S T (x T)
    rw [Finset.smul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [smul_comm a]
    unfold Cartan.Diagram.send
    split
    · rename_i h
      exact congrArg (incidence S.val T.val • ·) (map_smul (W.res c h) a (x T))
    · simp

end Pieces

end SharpPeriods.Coherent
