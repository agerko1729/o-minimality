module

public import PeriodDeligneLogLimits

@[expose] public section

/-! # Algebraicity of period sections on an open curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenPeriodRows
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}

open DeligneTracedMotion (Expansion Avoid Clean Follows)
variable {Z:Finset (Point X)} {A:PureDisk.Atlas (points X)}
variable (p:PureCharts.Algebraic A) (m:Avoid B (Z:=Z)) (l:Log A Z f) (h:Follows B v f)
include p m l in
theorem patch (x:Point S) : ∃ T:Patch (n:=n) f,T.Interior f B.b x := by
  have t (j:Fin n) : ∃a,ProperPrimitives.At a (along (B.b j) x) ∧
      PureGerms.Near f (along (B.b j) x) a := by
    obtain ⟨u,q,a,b,e⟩:=l (along (B.b j) x)
    rw [q (m j x)] at e
    exact ⟨a,DeligneAnalyticCoordinates.regular p b,by simpa using e.self_of_nhds (m j x)⟩
  choose a q U b e using t
  refine ⟨⟨a,U,e⟩,eventually_all.mpr (fun j => (Schemes.continuous_along (B.b j)).continuousAt.eventually (b j)),?_⟩
  exact fun z y w r=> analyticAt_pi_iff.mpr fun j => q j _ _ (ProperPrimitives.probes (B.b j) w) (congrArg _ r)

include p m l h in
set_option maxHeartbeats 800000 in
theorem interior (D:Image P) (C:AlgebraicBundle.Chart D.M) (i:Fin C.r) :
    RationalSections.Holomorphic C.t (row D C v i) := by
  intro y
  obtain ⟨u⟩ := RationalMorphism.inverse C y
  obtain ⟨A,k,a⟩ := patch B p m l (Op.point C.U y)
  let z := RationalEtale.coords C.t y
  have c : RationalMorphism.track C u z=Op.point C.U y := congrArg (Op.point C.U) u.center
  have b (j : Fin n) : AnalyticAt ℂ (fun w => route B.b A.p (Op.point C.U (u.g w)) j) z :=
    analyticAt_pi_iff.mp (a _ z (RationalMorphism.probe C u) c) j
  have r := RegularSections.flat D C _ u (show B.adjust v A.p∈P.germs _ from ⟨_,k,h A⟩) i
  have s (j : Fin n) := RegularSections.flat D C (B.column (Pi.single j 1)) u ⟨_,univ_mem,B.flat _⟩ i
  refine ⟨u,(r.add (Finset.analyticAt_fun_sum Finset.univ (fun j _ => (b j).mul (s j)))).congr ?_⟩
  exact .of_forall fun w => (CompactRows.decompose B D C v A.p (u.g w) i).symm


def Extends (low:Prop) := ∀ (d:ℤ) (D:PerversePeriods.Realization P d),Algebraic D.image v ∧
    ∀ (c:ℝ) (u:Frame D c),∃ r k,Expansion u B v r k ∧ (low → k=0)

include p m l h in
theorem global [Smooth X.hom] [UniversallyClosed X.hom] : Extends B v (Clean A Z f) := by
  intro d D
  have e (c:ℝ) (u:Frame D c):=DeligneTracedMotion.expand u B v p m l h
  refine ⟨(criterion D.image _).mpr (fun C i=>⟨interior B v p m l h D.image C i,?_⟩),e⟩
  intro g t
  let M:RelativeBetti.DiscMonodromy.Germ C.ring:=⟨g,t⟩
  obtain ⟨c,k,⟨Y⟩⟩:=((CurveTest.small M.analytic).and (BoundaryRegular.solutions M C.t (C.matrix D.image.F))).exists
  let a:Frame D c:=⟨C,⟨M,k⟩,Y⟩
  obtain ⟨_,_,q,_⟩:=e c a
  exact DeligneLogLimits.meromorphic a q i

end SharpPeriods.DeligneOpenPeriodRows


end

/-! ## Application to geometric period generators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenPeriodRows
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}

open DeligneTracedMotion (Expansion Avoid Clean Follows)
variable {Z:Finset (Point X)} {A:PureDisk.Atlas (points X)}
open CompactRows (first)
open PurePunctured (Compactification)
variable {U:Space} (E:Compactification U) [T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

def motion : Motion (first P) E.X n:=⟨fun j=>b j≫E.i,L.shift,fun γ p=>L.flat γ P.stable p⟩
theorem avoids : Avoid (motion E L b) (Z:=E.Z) := by
  intro j x
  change along (b j≫E.i) x∈_
  rw [Schemes.along_comp]
  exact E.image.subset (mem_range_self _)
variable (w:Raw (points E.X) 1)
abbrev take:=PureRelative.take (X:=points E.X) (Y:=points U) (M:=E.Z) E.points w
variable (t:diff (take E w)=0)
abbrev period : Sect (first P):=fun x=>L.period x (take E w) t

include q in
theorem follows : Follows (motion E L b) (period E L w t) w := by
  intro A
  apply (BettiModel.flat P.space 1 P.stable _ _).mpr
  intro x y γ h
  let F:=PureRelative.embedding (X:=points E.X) (Y:=points U) (M:=E.Z) E.points
  have r j z : F (L.mark j z)=along ((motion E L b).b j) z:=by
    change along E.i (L.mark j z)=along (b j≫E.i) z
    rw [q,Schemes.along_comp];rfl
  have v j : PureDisk.Pulls (take E w) (A.p j ∘ F) (F ⁻¹' A.U j):=
    fun σ e=>A.pulls j (F.comp σ) e
  have a:=L.corrected_move γ P.stable t (L.local_route γ _ _ v (fun i j=> show F (L.mark j (γ i))∈_ by rw [r];exact h i j))
  simp only [γ.source,γ.target,Function.comp_apply,r] at a
  exact a

include q in
theorem regular (g:Log E.atlas E.Z w) : Extends (motion E L b) (period E L w t) (Clean E.atlas E.Z w) := by
  have : Smooth E.X.hom:=SmoothOfRelativeDimension.smooth 1 _
  have : IsProper E.X.hom:=PureIntrinsic.proper E.X
  exact global _ _ E.algebraic (avoids E L b) g (follows E L b q w t)

def Claims:=∀{S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ} {U:Space} (E:Compactification U)
    [T2Space (Point U)] (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (_:∀j x,L.mark j x=along (b j) x)
    (w:Raw (points E.X) 1) (t:diff (take E w)=0),
    Log E.atlas E.Z w → Extends (motion E L b) (period E L w t) (Clean E.atlas E.Z w)
theorem verified : Claims:=@regular

end SharpPeriods.DeligneOpenPeriodRows
