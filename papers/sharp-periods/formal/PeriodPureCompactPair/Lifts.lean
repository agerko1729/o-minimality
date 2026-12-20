module

public import PeriodPureAll
public import PeriodCompactHodge.Canonical

@[expose] public section

/-! # Analytic representatives of the relative Čech Hodge step -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCompactPair
open PureCharts (Algebraic SpaceOf cm)
open PureDisk (Atlas)
open AlgebraicBundleSheet Schemes PureTangent
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R][Fintype J]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]
    {f:PureCup.Raw (SpaceOf X) 1}


include h in
theorem unfold_sheet (D:Sheet ℂ R J)(y:Character R)(k:RelativePotential.Primitive D u f y):
    PureCharts.Fits (A.chart (applyAt u y)) (applyAt u y) f:=by
  obtain ⟨g,a,U,v,p⟩:=k
  let w:Point X→J→ℂ:=fun z j=>get u (D.frame.x j) z
  have e (y:Character R):w (applyAt u y)=coords D y:=funext fun j=>see u _ y
  let x:=applyAt u y
  have b:AnalyticAt ℂ (w ∘ A.chart x) ((A.chart x).symm x):=
    AnalyticAt.pi fun i=>regular A h u ⟨y,rfl⟩ (D.frame.x i)
  have l:(w ∘ A.chart x) ((A.chart x).symm x)=coords D y:=by
    rw [Function.comp_apply,(A.chart x).right_inv (A.center x)];exact e _
  rw [←l] at a
  refine ⟨g ∘ w,a.comp b,_,(chart_embedding u).isOpenMap.image_mem_nhds v,?_⟩
  intro σ hσ
  obtain ⟨τ,j,rfl⟩:=PureLocal.lift_edge (p:=cm u) (chart_embedding u).isEmbedding hσ
  change f ((cm u).comp τ)=g (w (applyAt u (τ (.single 1))))-g (w (applyAt u (τ (.single 0))))
  rw [e,e];exact p τ j

include h in
theorem analytic [Smooth X.hom](k:RelativePotential.Analytic f):PureDisk.Has A f:=by
  intro x
  obtain ⟨O,y,K,_,D,rfl,t⟩:=RelativePotential.sheet f k x
  have: IsOpenImmersion (AlgebraicBundle.Op.chart O).enter.left:=(AlgebraicBundle.Op.chart O).opened
  exact unfold_sheet A h (AlgebraicBundle.Op.chart O).enter D y t

end SharpPeriods.PureCompactPair
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCompactPair
open PureCharts (Algebraic SpaceOf cm)
open PureDisk (Atlas)
open AlgebraicBundleSheet Schemes PureTangent
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R][Fintype J]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]
    {f:PureCup.Raw (SpaceOf X) 1}


attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
open DeligneMarked (Mark mixed)
variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {N:Mark X}(m:N.Finite)
local notation "P" => PurePunctured.proper X

theorem profile :DeligneProfiles.Profile X:=by
  obtain ⟨g,p⟩:=PureIntrinsic.curve X
  exact DeligneProfiles.curve X p

theorem pure:DeligneTerms.Pure X:=(profile (X:=X)).pure
attribute [local instance] pure
local notation "R" => mixed m
local notation "T" => PurePunctured.Compactification.degreeOne P m

theorem take (f:PureCup.Raw (SpaceOf X) 1):
    PureRelative.take (X:=SpaceOf X) (Y:=SpaceOf X) (M:=∅) (P).points f=f:=by
  funext σ
  apply congrArg f
  apply ContinuousMap.ext;intro z;exact Category.comp_id (σ z)

theorem lifted:(R 1).F 1≤(T).F 1:=by
  have:Smooth (P).X.hom:=SmoothOfRelativeDimension.smooth 1 X.hom
  intro u k
  obtain ⟨f,l,h⟩:=CompactHodge.presented X (DeligneMarked.present m) u k
  change u∈(P).flag N
  refine ⟨f,?_,PureLogarithm.raw_ambient (analytic (P).atlas (P).algebraic h)⟩
  change DeligneRelativeCup.Reads (PureRelative.take (X:=SpaceOf X) (Y:=SpaceOf X) (M:=∅) (P).points f) u
  rw [take];exact l

theorem one:(T).W 1=⊤:=by
  have r:(PureMarks.res (X:=SpaceOf (P).X) (P).Z).range=⊤:=by
    rw [←(P).circles.kernel]
    apply top_unique
    intro v _
    ext x
    exact (Finset.notMem_empty _ x.prop).elim
  rw [(P).W m,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,r,Submodule.comap_top]

end SharpPeriods.PureCompactPair
