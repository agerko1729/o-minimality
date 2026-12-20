module

public import PeriodPureMeridian.Cone

@[expose] public section

/-! # Two slit neighborhoods of a puncture -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

structure Disk (X:TopCat.{0}) where
  c:Chart X
  a:ℂ
  r:ℝ
  pos:0<r
  source:c.source=Metric.ball a r

def dir (b:Bool):ℂ:=if b then 1 else -1

theorem size (b):‖dir b‖=1:=by cases b <;> simp [dir]
theorem square (b):dir b * dir b=1:=by cases b <;> simp [dir]

theorem star_slit {t:ℝ}(h:0<t):StarConvex ℝ (t:ℂ) slitPlane:=by
  intro z hz a b ha hb e
  rcases hb.eq_or_lt with rfl|k
  · simp [show a=1 by linarith,slitPlane,h]
  rcases hz with p|p
  · left;simpa using add_pos_of_nonneg_of_pos (mul_nonneg ha h.le) (mul_pos k p)
  · right;simpa using mul_ne_zero k.ne' p

namespace Disk
variable (D:Disk X)

abbrev center:=D.c D.a
abbrev full:=D.c.target
def U:=D.full \ {D.center}
def point (z:ℂ):=D.a+(D.r/2:ℝ)*z
def rot (b:Bool)(z:ℂ):=dir b*(z-D.a)
def v (y:X):=D.c.symm y-D.a
def side (b:Bool):Chart X:=D.c.restrOpen ((D.rot b) ⁻¹' slitPlane)
  (isOpen_slitPlane.preimage (by unfold rot;fun_prop))

theorem src :D.a∈D.c.source:=by rw [D.source];exact Metric.mem_ball_self D.pos
theorem middle :D.center∈D.full:=D.c.map_source D.src
@[simp] theorem pivot :D.v D.center=0:=by rw [v,D.c.left_inv D.src,sub_self]

theorem target (b): (D.side b).target={y | y∈D.full ∧ dir b*D.v y∈slitPlane}:=rfl

theorem mem (b) : (D.side b).target⊆D.U:=by
  intro y h
  have t:=slitPlane_ne_zero (show dir b*D.v y∈slitPlane from h.2)
  refine ⟨h.1,?_⟩
  intro e;rw [mem_singleton_iff.mp e,pivot,mul_zero] at t
  exact t rfl

theorem cover : (D.side true).target∪(D.side false).target=D.U:=by
  apply subset_antisymm (union_subset (D.mem _) (D.mem _))
  intro y h
  have t:D.v y≠0:=by
    intro k;exact h.2 ((D.c.right_inv h.1).symm.trans (congrArg D.c (sub_eq_zero.mp k)))
  simp only [target,mem_union,mem_ofPred_eq,h.1,true_and,dir,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
  by_cases k:(D.v y).im=0
  · have l:(D.v y).re≠0:=fun a=>t (ext a k)
    rcases lt_or_gt_of_ne l with e|e
    · right;left;exact neg_pos.mpr e
    left;left;exact e
  left;right;exact k

theorem small {z:ℂ}(h:‖z‖=1):D.point z∈D.c.source:=by
  rw [D.source,Metric.mem_ball,dist_eq_norm,point,add_sub_cancel_left,norm_mul,h,mul_one,
    norm_real,Real.norm_eq_abs,abs_of_pos (half_pos D.pos)]
  linarith [D.pos]

theorem tip (b):D.rot b (D.point (dir b))=(D.r/2:ℝ):=by
  rw [rot,point,add_sub_cancel_left,mul_left_comm,square,mul_one]

theorem belongs (b):D.point (dir b)∈(D.side b).source:=by
  refine ⟨D.small (size b),?_⟩
  change D.rot _ _∈slitPlane
  rw [tip];left;exact half_pos D.pos

theorem combination (j:Bool)(x y:ℂ){a b:ℝ}(e:a+b=1):
    D.rot j (a • x+b • y)=a • (D.rot j x)+ b • (D.rot j y):=by
  simp only [rot,real_smul]
  have k:(a:ℂ)+(b:ℂ)=1:=by exact_mod_cast e
  linear_combination (dir j*D.a)*k

theorem star (j):StarConvex ℝ (D.point (dir j)) (D.side j).source:=by
  have h:Convex ℝ D.c.source:=D.source.symm ▸ convex_ball _ _
  intro y hy a b ha hb e
  refine ⟨h (D.belongs j).1 hy.1 ha hb e,?_⟩
  change D.rot j _∈slitPlane
  rw [combination _ _ _ _ e,tip]
  exact star_slit (half_pos D.pos) hy.2 ha hb e

theorem connected (j):IsPathConnected (D.side j).target:=by
  rw [←(D.side j).image_source_eq_target]
  exact ((D.star j).isPathConnected (D.belongs j)).image' (D.side j).continuousOn

end Disk
end SharpPeriods.PureMeridian
