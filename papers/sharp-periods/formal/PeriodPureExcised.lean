module

public import PeriodPureExcised.Ambient

@[expose] public section

/-! # The image of the relative restriction and the one-puncture isomorphism -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureExcised
open Schemes (Space Point along)
open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (strip)
open RelativeBetti (pull)
open PureMarks (res)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
variable {U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)

include m in
theorem surjective (h:D.Z.card≤1){N:Mark D.X}(n:N.Finite)(f:MapsTo (along D.i) M N)(k:ℕ):
    Surjective (pull (k+1) (arrow D.i f)):=by
  cases k with
  | zero =>exact fun v=>lifts D m f n v ((absolute D h).2 _)
  | succ j=>exact higher D m f n j

include m in
theorem bijective (h:D.Z.card≤1):Bijective (pull 1 (arrow D.i (mapsTo_image (along D.i) M))):=by
  let n:=m.image (along D.i)
  let f:=arrow D.i (mapsTo_image (along D.i) M)
  let E:=PurePunctured.proper D.X
  have:=RationalHodge.finite (D.full m 1)
  have:=RationalHodge.finite (E.full n 1)
  have k:Module.finrank ℂ (PureRelative.V (Y:=SpaceOf D.X) (along D.i '' M))=
      Module.finrank ℂ (PureRelative.V (Y:=SpaceOf U) M):=by
    rw [PurePairLattice.size E n,PurePairLattice.size D m,ncard_image_of_injective _ (Schemes.along_embedding D.i).injective]
    change 2*PureOpen.genus D.atlas+(0-1)+(M.ncard-1)=_
    omega
  have g:Surjective (pull 1 f):=surjective D m h n (mapsTo_image (along D.i) M) 0
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank k).mpr g,g⟩

end SharpPeriods.PureExcised
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureExcised
open Schemes (Space Point along)
open PureCharts (SpaceOf)
open PurePunctured (Compactification)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (strip)
open RelativeBetti (pull)
open PureMarks (res)
open scoped Schemes
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
variable {U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)

open PureGerms (map hom)
open PureRelative (V)
attribute [local instance] PureOpen.finite_ambient
variable {N:Mark D.X}(s:MapsTo (along D.i) M N)

theorem image (n:N.Finite):(pull 1 (arrow D.i s)).range=(D.mixed m 1).W 1:=by
  have:=D.discrete m
  let q:=PureRelative.equiv (X:=SpaceOf D.X) (Y:=SpaceOf U) D.points
  have l:(D.mixed m 1).W 1=((res (X:=SpaceOf D.X) D.Z).range).comap (D.q M):=(D.result m).weights 1
  rw [l]
  ext v
  change _ ↔ q.symm (strip (X:=SpaceOf U) M 1 v)∈(res (X:=SpaceOf D.X) D.Z).range
  constructor
  · rintro ⟨w,rfl⟩
    rw [square,factor]
    exact ⟨_,(q.symm_apply_apply _).symm⟩
  rintro ⟨w,h⟩
  exact lifts D m s n v ⟨w,(factor D w).trans ((congrArg q h).trans (q.apply_symm_apply _))⟩

structure Claims :Prop where
  relative:∀{U:Space}(D:Compactification U){M:Mark U}(m:M.Finite){N:Mark D.X}(_n:N.Finite)
    (s:MapsTo (along D.i) M N),
    (pull 1 (arrow D.i s)).range=(D.mixed m 1).W 1 ∧
    (∀k,Surjective (pull (k+2) (arrow D.i s))) ∧
    (D.Z.card≤1→∀k,Surjective (pull (k+1) (arrow D.i s)))
  exact:∀{U:Space}(D:Compactification U){M:Mark U}(_m:M.Finite),D.Z.card≤1→
    Bijective (pull 1 (arrow D.i (mapsTo_image (along D.i) M)))

theorem verified :Claims where
  relative D _ m _ n s:=⟨image D m s n,higher D m s n,fun h=>surjective D m h n s⟩
  exact:=@bijective

end SharpPeriods.PureExcised
