module

public import PeriodPureDualRows.Deck

@[expose] public section

/-! # Algebraic covectors and their continuations along every disc -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

variable {m:ℕ}{b:Fin m→Sect P}

open AlgebraicBundle.Arc (logCoord)
open BoundaryLattice (Chart Separate)
open CompactRows (lift)

theorem relation (w:Sect P){z:ℂ}(hz:0<z.im)(i:Fin u.C.r):
    row D.image u.C e w i (u.A.point (atDisc (c:=c) z))=(u.Y.Y (logCoord c z) *ᵥ value u e w z) i:=by
  let a:=BoundaryMixed.read D.image u.C (u.A.point (atDisc (c:=c) z))
  let y:=a.symm (Pi.single i 1)
  have p:(u.cover.b z).symm y=a y ᵥ* u.Y.Y (logCoord c z):=
    BoundaryTransport.coordinate _ _ _ _ hz y
  rw [show a y=Pi.single i 1 from a.apply_symm_apply _,single_one_vecMul] at p
  change e (u.cover.p z) y (w _)=Matrix.row (u.Y.Y (logCoord c z)) i ⬝ᵥ read e (u.cover.b z) (w _)
  erw [read_dot,←p,LinearEquiv.apply_symm_apply]

namespace Model
variable [Smooth X.hom][UniversallyClosed X.hom]{B}(v:Model M N e B b)
include v
theorem meromorphic {w:Sect P}{r:ℂ→Vec u.C.r}(q:Extends B u e w r)(i:Fin u.C.r):
    MeromorphicAt (row D.image u.C e w i ∘ u.A.point) 0:=by
  obtain ⟨J⟩:=BoundaryRegular.unramified u.A.toGerm (BoundaryMixed.rational D u.C) u.Y
    (BoundaryLattice.represents_left 0)
  have g:J.B=0:=by
    apply ext_iff_vecMul.mpr
    intro p
    rw [vecMul_zero]
    exact (CompactRows.invariant (BoundaryLattice.left_closed 0) (by simp) J.labels
      (by rw [J.deck,v.deck u,vecMul_one])).1
  let L:=BoundaryDisc.frame u.Y J.B
  have t:MeromorphicAt (fun z=>(L z *ᵥ r z) i) 0:=
    MeromorphicAt.fun_sum (s:=Finset.univ) fun j _=>(J.rep i j).meromorphic.mul (analyticAt_pi_iff.mp q.1 j).meromorphicAt
  apply t.congr
  obtain ⟨a,_,k⟩:=q.2
  filter_upwards [lift (c:=c) a 1 one_pos] with y hy
  obtain ⟨z,hz,hz',_,j⟩:=hy
  rw [pow_one] at j
  rw [←j,Function.comp_apply,relation u w hz,(k z hz').1]
  have l:L (atDisc (c:=c) z)=u.Y.Y (logCoord c z):=by
    rw [show L=BoundaryDisc.frame u.Y J.B from rfl,atDisc,BoundaryDisc.frame_exp _ _ J.deck (AlgebraicBundle.Arc.left hz),
      BoundaryDisc.untwist,g]
    simp [BoundaryDisc.power]
  rw [l]

theorem regular (D:PerversePeriods.Realization Q d)(C:AlgebraicBundle.Chart D.image.M)(i:Fin m)(j:Fin C.r):
    RegularSections.regular D.image C (row D.image C e (b i) j):=by
  refine (RegularSections.scalar D.image C _ (interior v.pairs B D.image C (b i) (v.follows i) j)).mpr ?_
  intro p k
  let A:RelativeBetti.DiscMonodromy.Germ C.ring:=⟨p,k⟩
  obtain ⟨c,g,⟨Y⟩⟩:=((CurveTest.small A.analytic).and (BoundaryRegular.solutions A C.t (C.matrix D.image.F))).exists
  let a:Frame D c:=⟨C,⟨A,g⟩,Y⟩
  obtain ⟨_,s⟩:=v.continuation a i
  exact v.meromorphic a s j

end Model
end SharpPeriods.PureDualRows
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

variable {m:ℕ}{b:Fin m→Sect P}

structure Result (e:Dual P Q)(B:Motion P X n)(b:Fin m→Sect P):Prop where
  regular:∀{d:ℤ}(D:PerversePeriods.Realization Q d)(C:AlgebraicBundle.Chart D.image.M) i j,
    RegularSections.regular D.image C (row D.image C e (b i) j)
  deck:∀{d:ℤ}{D:PerversePeriods.Realization Q d}{c:ℝ}(u:Frame D c),u.Y.M=1 ∧∀i,∃r,Extends B u e (b i) r

structure Claims :Prop where
  dual:∀{S X:Space}[Smooth S.hom][Smooth X.hom][UniversallyClosed X.hom]{P Q:Pair S}
    {M:Structure P}{N:Structure Q}{e:Dual P Q}{n m:ℕ}{B:Motion P X n}{b:Fin m→Sect P},
    Model M N e B b→Result e B b

theorem verified :Claims :=⟨fun v=>⟨fun D C i j=>v.regular D C i j,fun u=>⟨v.deck u,v.continuation u⟩⟩⟩

end SharpPeriods.PureDualRows
