module

public import PeriodPureMeridian.Slit

@[expose] public section

/-! # The two connected components of the intersection -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

namespace Disk
variable (D:Disk X)

def area (b:Bool):=D.c.source ∩ {z|0<(D.rot b z).im}
def upper (b:Bool):=D.c '' D.area b
abbrev ordinate (b:Bool):=D.point (dir b*I)
abbrev anchor (b:Bool):=D.c (D.ordinate b)

theorem spike (b):D.ordinate b∈D.area b:=by
  have t:D.rot b (D.ordinate b)=(D.r/2:ℝ)*I:=by
    simp only [rot,ordinate,point,add_sub_cancel_left]
    rw [mul_left_comm,←mul_assoc (dir b),square,one_mul]
  refine ⟨D.small (by rw [norm_mul,size,norm_I,one_mul]),?_⟩
  change 0<(D.rot _ _).im
  rw [t];simpa using half_pos D.pos

theorem vert (b):D.anchor b∈D.upper b:=⟨_,D.spike b,rfl⟩

theorem region (j):IsPathConnected (D.upper j):=by
  have h:Convex ℝ D.c.source:=D.source.symm ▸ convex_ball _ _
  have p:Convex ℝ (D.area j):=by
    intro x hx y hy a b ha hb e
    refine ⟨h hx.1 hy.1 ha hb e,?_⟩
    change 0<(D.rot j _).im
    rw [combination _ _ _ _ e,add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul]
    rcases hb.eq_or_lt with rfl|k
    · rw [show a=1 by linarith,one_mul,zero_mul,add_zero];exact hx.2
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.2.le) (mul_pos k hy.2)
  exact (p.isPathConnected ⟨_,D.spike j⟩).image' (D.c.continuousOn.mono inter_subset_left)

theorem common (j b):D.upper j ⊆(D.side b).target:=by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  rw [target]
  refine ⟨D.c.map_source hz,Or.inr ?_⟩
  rw [v,D.c.left_inv hz]
  change 0<(D.rot j z).im at h
  cases j <;>cases b <;>simp [rot,dir] at * <;>linarith

theorem split {y:X}(h:y∈(D.side true).target)(t:y∈(D.side false).target):∃j,y∈D.upper j:=by
  have p:(D.v y).im≠0:=by
    rw [target] at h t
    intro k
    have a:=h.2
    have b:=t.2
    simp [dir,slitPlane,k] at a b
    linarith
  rcases lt_or_gt_of_ne p with s|s
  · refine ⟨false,D.c.symm y,⟨D.c.map_target h.1,?_⟩,D.c.right_inv h.1⟩
    simpa [dir,rot,v] using s
  refine ⟨true,D.c.symm y,⟨D.c.map_target h.1,?_⟩,D.c.right_inv h.1⟩
  simpa [dir,rot,v] using s

theorem here (a b):D.anchor a∈(D.side b).target:=D.common a b (D.vert a)

theorem joined :IsPathConnected D.U:=by
  rw [←D.cover]
  exact (D.connected true).union (D.connected false) ⟨D.anchor true,D.here _ _,D.here _ _⟩

end Disk
end SharpPeriods.PureMeridian
