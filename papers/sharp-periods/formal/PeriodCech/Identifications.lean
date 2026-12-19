module

public import PeriodCech.Original
public import PeriodCech.Meeting

@[expose] public section

/-!
# Chart tests in the original coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes Topology

namespace Gluing

variable {a m : ℕ} (G : Gluing a m)

variable (U : Set (RealSpace a))

/-- These tests are written solely on the input Euclidean
charts. They do not refer to the quotient. -/
def relativeSet (c : Fin m) : Set (RealSpace (a+G.dim c)) :=
  {z | initial z ∈ U ∧ ∃ x ∈ G.relative c, G.param c x = initial z ∧ x.val = suffix z}

def overlapSet (c d : Fin m) : Set (RealSpace ((a+G.dim c)+G.dim d)) :=
  {z | initial (initial z) ∈ U ∧ ∃ x y, G.same c d x y ∧
    G.param c x = initial (initial z) ∧ x.val = suffix (initial z) ∧ y.val = suffix z}

theorem relative_eq (c : Fin m) : (G.charts U).meeting c 0 = G.relativeSet U c := by
  ext z
  change RealSpace (a+G.dim c) at z
  constructor
  · rintro ⟨x,⟨hx,hr⟩,he⟩
    obtain ⟨ht,hp⟩ := (G.used_iff U c _ x).mp hx
    have h : x.val ∈ G.part := by simpa [Family.vertex,bundle] using hr
    exact ⟨ht,G.read U c x,(G.in_part _ _).mp ((G.point_read U c x).symm ▸ h),hp,he⟩
  rintro ⟨ht,x,hx,hp,he⟩
  let y := G.write U c x (hp.symm ▸ ht)
  have hy : G.read U c y = x := G.read_write U c x _
  refine ⟨y,⟨(G.used_iff _ _ _ _).mpr ⟨ht,hy.symm ▸ hp⟩,?_⟩,(congrArg Subtype.val hy).trans he⟩
  rw [Family.vertex,Fin.cons_zero]
  exact (G.in_part c x).mpr hx

theorem overlap_eq (c d : Fin m) : (G.charts U).transition c d = G.overlapSet U c d := by
  ext z
  change RealSpace ((a+G.dim c)+G.dim d) at z
  constructor
  · rintro ⟨x,hx,y,_,hxy,h,k⟩
    obtain ⟨ht,hp⟩ := (G.used_iff U c _ x).mp hx
    exact ⟨ht,_,_,(G.point_eq _ _ _ _).mp
      ((G.point_read U c x).trans (hxy.trans (G.point_read U d y).symm)),hp,h,k⟩
  rintro ⟨ht,x,y,hxy,hp,h,k⟩
  have hq := (G.base _ _ _ _ hxy).symm.trans hp
  let u := G.write U c x (hp.symm ▸ ht)
  let v := G.write U d y (hq.symm ▸ ht)
  have hu : G.read U c u = x := G.read_write U c x _
  have hv : G.read U d v = y := G.read_write U d y _
  exact ⟨u,(G.used_iff _ _ _ _).mpr ⟨ht,hu.symm ▸ hp⟩,v,(G.used_iff _ _ _ _).mpr ⟨ht,hv.symm ▸ hq⟩,
    (G.point_eq _ _ _ _).mpr hxy,(congrArg Subtype.val hu).trans h,(congrArg Subtype.val hv).trans k⟩

end Gluing
end SharpPeriods.Cech
