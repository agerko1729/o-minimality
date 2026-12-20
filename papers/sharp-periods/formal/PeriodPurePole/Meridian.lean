module

public import PeriodPurePole.Change

@[expose] public section

/-! # Independence of meridians from the compatible conformal atlas -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {B:Atlas X}(h:PureLogarithm.Compatible A B) (k:PureLogarithm.Compatible B A)

variable (S:PureMarks.System A M)(T:PureMarks.System B M)

theorem detect {u:PureMarks.H M}(t:ReadsIn M f u)(x:M){v:ℂ}{a:X→ℂ}
    (l:∀ᶠy in 𝓝 (x:X),y∈W M→Near f y (a+v • branch A x y)):S.periods u x=v*Disk.unitPeriod:=by
  obtain ⟨s,j⟩:=small A x (inter_mem ((S.c x).open_target.mem_nhds (S.patch x).mem) l)
  have q:s.toDisk.full⊆(S.d x).full:=fun _ b=>(j b).1
  have w:s.toDisk.U⊆W M:=(s.restrict (S.patch x) q).trans (S.punctures x)
  have d:=closed_iff.mpr t.closed
  rw [S.eval t,←s.nested (S.patch x) q (d.mono (S.punctures x))]
  apply s.toDisk.detect (d.mono w) (a:=a)
  intro y hy
  rw [equal _ hy.1]
  exact (j hy.1).2 (w hy)

include h k in
theorem periods :S.periods=T.periods:=by
  apply LinearMap.ext
  intro u
  funext x
  let f:=Disk.representative u
  have c:=Disk.represents u
  let l:=(T.d x).coeff f
  obtain ⟨a,v⟩:=(T.d x).near ((closed_iff.mpr c.closed).mono (T.punctures x))
  have t:∀ᶠy in 𝓝 (x:X),y∈W M→Near f y (a+l • branch B x y):=by
    filter_upwards [(T.c x).open_target.mem_nhds (T.patch x).mem] with y hy w
    have m:y∈(T.d x).U:=T.marked x x.prop ▸ (show y∈T.inner x from ⟨hy,w⟩)
    rw [←equal _ hy];exact v y m
  obtain ⟨_,_,i⟩:=primitive h k (fun y=>(y x.prop).elim) t
  exact (detect S c x i).trans (detect T c x t).symm

end SharpPeriods.PurePole
