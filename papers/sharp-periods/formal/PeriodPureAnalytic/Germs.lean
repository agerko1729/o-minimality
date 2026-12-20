module

public import PeriodPureOpen

@[expose] public section

/-! # Differentiating the actual local comparison primitive -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable [Fintype J][Unique J](D:Sheet ℂ R J)

abbrev line (J:Type)(z:ℂ):J→ℂ:=fun _=>z

theorem slope {g:(J→ℂ)→ℂ}{z:ℂ}(e:AnalyticAt ℂ g (line J z)):
    HasDerivAt (g ∘ line J) (PurePotential.D default g (line J z)) z:=by
  have t:HasDerivAt (line J) (Pi.single default 1) z:=by
    apply hasDerivAt_pi.mpr;intro i
    rw [Subsingleton.elim i default,Pi.single_eq_same]
    exact hasDerivAt_id _
  exact e.differentiableAt.hasFDerivAt.comp_hasDerivAt _ t

abbrev coeff (η:F R):=D.frame.encode 1 η [default]

theorem expand (η:F R):η=coeff D η • d (parameter D):=by
  conv_lhs=>rw [←D.frame.decode_encode η]
  rw [Coframe.Coordinates.decode]
  simp [coeff,parameter,Coframe.Coordinates.decode,Coframe.inverseNat,Cartan.ins,d]
  change DeRham.wedge ℂ (parameter D) 0 (coeff D η • DeRham.symbol ℂ (Fin.elim0:Fin 0→R))=_
  rw [map_smul]
  rw [DeRham.wedge_apply]
  congr 2
  ext i;fin_cases i;rfl

end SharpPeriods.PureAnalytic
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable [Fintype J][Unique J](D:Sheet ℂ R J)

variable {f:PureCup.Raw (SpaceOf X) 1} {η:F R} (y:Character R)

include h in
theorem read (e:PureLocal.Germ D (PureLocal.pull (cm u) f) η y):
    ∃a, PureGerms.Near f (applyAt u y) a ∧
      Regular A (applyAt u y) a ∧ PureLogarithm.D A (applyAt u y) a=form A h u η (applyAt u y):=by
  obtain ⟨g,V,hv,dg,q⟩:=e
  let x:=applyAt u y
  let r:=parameter D
  let b:=get u r
  let a:Values X:=g ∘ line J ∘ b
  have t:x∈O u:=⟨y,rfl⟩
  have c (v:Character R):line J (b (applyAt u v))=coords D v:=by
    rw [PureCharts.values];unfold b;rw [see]
  have k:PureGerms.Near f x a:=by
    refine ⟨_,(chart_embedding u).isOpenMap.image_mem_nhds hv,fun σ hs=>?_⟩
    obtain ⟨τ,hτ,rfl⟩:=PureLocal.lift_edge (p:=cm u) (chart_embedding u).isEmbedding hs
    change f ((cm u).comp τ)=g (line J (b (applyAt u (τ (.single 1)))))-g (line J (b (applyAt u (τ (.single 0)))))
    rw [c,c]
    exact q τ hτ
  have j:line J ((b ∘ A.chart x) (center A x))=coords D y:=
    (congrArg (line J ∘ b) (pivot A x)).trans (c y)
  have l:=dg y (mem_of_mem_nhds hv)
  rw [←j] at l
  have o:AnalyticAt ℂ (b ∘ A.chart x) (center A x):=regular A h u t r
  refine ⟨a,k,(l.1.comp (PureCharts.constantVec _)).comp o,?_⟩
  have v:=((slope l.1).comp _ o.differentiableAt.hasDerivAt).deriv
  rw [l.2] at v
  change PureLogarithm.D A x a=form A h u η x
  rw [expand D η,scalar _ _ _ _ _ t,evaluationD _ _ _ _ t]
  change _= get u (coeff D η) (applyAt u y)*_
  rw [see]
  exact v

end SharpPeriods.PureAnalytic
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

open AlgebraicBundleCech
variable {Y:Space} {m:ℕ} {U:Cover X m} {b:Y⟶X} (T:Regions U b) (p:X⟶affine ℂ) (e:range (along b)=∅)
    (i:Cech.Index m) (l:Cech.level i=0)
    {z:(diagram T p).absolute.Z} {f:PureCup.Raw (SpaceOf X) 1}
    (v:PureLocal.Local (diagram T p) (DeligneCech.atlas T p e) z f)

include h v l in
theorem local_read [SmoothOfRelativeDimension 1 X.hom] (φ:(T i).ring→ₐ[ℂ]R) (k:specMap φ ≫ (T i).into=u)
    (x:Point X)(b':x∈O u):
    ∃a,PureGerms.Near f x a ∧ Regular A x a ∧
      PureLogarithm.D A x a=form A h u (DeRham.pull φ 1 (z.val i 1)) x:=by
  obtain ⟨y,rfl⟩:=b'
  have:=PureCharts.relative u
  obtain ⟨d,hd,J,_,_,⟨D⟩⟩:=PureCharts.framed y
  let w:=principal d ≫ u
  have:IsOpenImmersion w.left:=PureCharts.direct u d
  let y':=Schemes.extend d ⟨y,hd⟩
  have t:applyAt w y'=applyAt u y:=PureCharts.enters u d ⟨y,hd⟩
  let ψ:=(localize d).comp φ
  have eq:PureLocal.liftMap (diagram T p) (DeligneCech.atlas T p e) i ψ=cm w:=by
    apply ContinuousMap.ext
    intro x
    change specMap (x.comp ψ) ≫ (T i).into=specMap x ≫ w
    rw [spec_comp,Category.assoc,show specMap ψ=principal d ≫ specMap φ from spec_comp _ _,Category.assoc,k]
  have g:=v i l ψ D y'
  rw [eq] at g
  obtain ⟨a,r,s,j⟩:=read A h w D y' g
  rw [←t]
  refine ⟨a,r,s,j.trans ?_⟩
  refine (congrArg (fun q=>form A h w q (applyAt w y')) (DeRham.pull_comp φ 1 (localize d) (z.val i 1))).trans ?_
  exact PureTangent.natural A h u w (localize d) rfl _ ⟨y',rfl⟩

end SharpPeriods.PureAnalytic
