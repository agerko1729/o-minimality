module

public import PeriodPureMeridian

@[expose] public section

/-! # Independence from the radius of a meridian -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMarks
open PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

structure Small (A:Atlas X) (x:X) extends Disk X where
  pivot : a=(A.chart x).symm x
  agree : c=PureDisk.disk (A.chart x) a r

theorem small (A:Atlas X)(x:X){W:Set X}(h:W∈𝓝 x):∃t:Small A x,t.toDisk.full⊆W:=by
  obtain ⟨r,l,k,_,_,s⟩:=shrink (A.chart x) (A.center x) h univ_mem
  exact ⟨⟨⟨_,_,r,l,k⟩,rfl,rfl⟩,s⟩

variable {A:Atlas X}
namespace Small
variable (t u:Small A x)

@[simp] theorem center:t.toDisk.center=x:=by
  rw [Disk.center,t.agree,t.pivot]
  exact (A.chart x).right_inv (A.center x)

theorem mem:x∈t.toDisk.full:=by simpa only [t.center] using t.toDisk.middle
theorem set_U:t.toDisk.U=t.toDisk.full \ {x}:=by rw [Disk.U,t.center]
theorem map : (t.c:ℂ→X)=A.chart x:=by rw [t.agree];rfl
theorem inverse : (t.c.symm:X→ℂ)=(A.chart x).symm:=by rw [t.agree];rfl

theorem le (h:t.r≤u.r):t.toDisk.full⊆u.toDisk.full:=by
  simp only [Disk.full,t.agree,u.agree,t.pivot,u.pivot,disk_target]
  exact inter_subset_inter_right _ (preimage_mono (Metric.ball_subset_ball h))

theorem coord :t.toDisk.v=u.toDisk.v:=by funext y;rw [Disk.v,Disk.v,t.inverse,u.inverse,t.pivot,u.pivot]
theorem branch (b):t.toDisk.branch b=u.toDisk.branch b:=by funext y;rw [Disk.branch,Disk.branch,t.coord u]

theorem common {y:X}(h:y∈t.toDisk.full)(k:y∈u.toDisk.full):t.toDisk.germ y=u.toDisk.germ y:=by
  have p:t.toDisk.choose y=u.toDisk.choose y:=by
    simp [Disk.choose,Disk.target,t.coord u,h,k]
  rw [Disk.germ,Disk.germ,p,t.branch u]

theorem restrict (h:t.toDisk.full⊆u.toDisk.full):t.toDisk.U⊆u.toDisk.U:=by
  rw [t.set_U,u.set_U];exact sdiff_subset_sdiff_left h

theorem nested (h:t.toDisk.full⊆u.toDisk.full)(c:ClosedIn u.toDisk.U f):t.toDisk.read f=u.toDisk.read f:=by
  obtain ⟨a,l⟩:=u.toDisk.near c
  have p:=t.restrict u h
  calc
    _ = u.toDisk.coeff f * Disk.unitPeriod:=t.toDisk.detect (c.mono p) (a:=a) fun y hy=>by
      rw [t.common u hy.1 (h hy.1)];exact l _ (p hy)
    _ = _:=div_mul_cancel₀ _ Disk.unitPeriod_ne_zero

theorem independent (c:ClosedIn t.toDisk.U f)(d:ClosedIn u.toDisk.U f):t.toDisk.read f=u.toDisk.read f:=by
  rcases le_total t.r u.r with h|h
  · exact t.nested u (t.le u h) d
  exact (u.nested t (u.le t h) c).symm

end Small
end SharpPeriods.PureMarks
