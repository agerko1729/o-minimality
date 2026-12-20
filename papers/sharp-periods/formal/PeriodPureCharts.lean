module

public import PeriodPureCharts.Dimension

@[expose] public section

/-! # The first Hodge step on a smooth algebraic curve and the two cup relations -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCharts
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes
variable {X:Space} {R S J:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype J]

open AlgebraicBundleCech PureCup PureDisk
variable {Y:Space} {m:ℕ} {U:Cover X m} {b:Y⟶X} (T:Regions U b) (p:X⟶affine ℂ) (e:range (along b)=∅)

abbrev SpaceOf (X:Space) := DeligneCech.points X

theorem opened (i:Cech.Index m) (hi:Cech.level i=0) : IsOpenImmersion (T i).into.left := by
  have h:¬Schemes.relative i:=by
    obtain ⟨j,rfl⟩:=PureReality.initial hi
    simp [Schemes.relative,eq_comm]
  exact AlgebraicBundleSmooth.opened _ (T i).inside (fun _ v hv=>(T i).universal _ v hv (fun t=>(h t).elim))

theorem map_local (i:Cech.Index m) (d:(T i).ring) :
    PureLocal.liftMap (diagram T p) (DeligneCech.atlas T p e) i (localize d)=cm (principal d ≫ (T i).into) := by
  apply ContinuousMap.ext
  intro y
  change specMap (y.comp (localize d)) ≫ (T i).into = specMap y ≫ principal d ≫ (T i).into
  rw [spec_comp,Category.assoc];rfl

def Supported (x:Point X) (c:Chart X) := ∀(z:(diagram T p).absolute.Z)(f:Raw (SpaceOf X) 1),
    PureLocal.Local (diagram T p) (DeligneCech.atlas T p e) z f → Fits c x f

theorem atPoint [SmoothOfRelativeDimension 1 X.hom] (x:Point X) :
    ∃c:Chart X,Valid c ∧ x∈c.target ∧ Supported T p e x c := by
  obtain ⟨i,hi,y,rfl⟩:=PureReality.lift (DeligneCech.atlas T p e) x
  let u:affine (T i).ring ⟶ X:=(T i).into
  have : IsOpenImmersion u.left:=opened T i hi
  have := relative u
  change Character (T i).ring at y
  obtain ⟨d,hd,J,_,_,⟨D⟩⟩:=framed y
  let t:=principal d ≫ u
  have : IsOpenImmersion t.left:=direct u d
  let v:=Schemes.extend d ⟨y,hd⟩
  have w:applyAt t v=(DeligneCech.atlas T p e).map i y:=enters u d ⟨y,hd⟩
  rw [←w]
  obtain ⟨c,hc,g,hg⟩:=model D t v
  refine ⟨c,⟨_,inferInstance,inferInstance,t,inferInstance,_,g,hg⟩,hc,fun z f hf=>?_⟩
  have k:=hf i hi (localize d) D v
  rw [map_local] at k
  exact fits D t v hg hc k

theorem adapted [SmoothOfRelativeDimension 1 X.hom] : ∃ D:Atlas (SpaceOf X),Algebraic D ∧
    ∀x,Supported T p e x (D.chart x) := by
  choose c hc ec pc using atPoint T p e
  exact ⟨⟨c,ec,fun i j _ h=>transition (hc i) (hc j) h⟩,hc,pc⟩

theorem containment [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [SmoothOfRelativeDimension 1 X.hom] :
    ∃ D:Atlas (SpaceOf X),Algebraic D ∧ DeligneCech.F p e 1 1≤periods D := by
  let A:=PureFibers.regions p b
  obtain ⟨D,h,k⟩:=adapted A p e
  refine ⟨D,h,fun x hx=>?_⟩
  obtain ⟨f,z,hf,_,_,_,hl⟩:=(PureLocal.scheme A p e (PureFibers.layout p b A) x).mp hx
  exact ⟨f,hf,fun y=>k y z f hl⟩

theorem hausdorff [IsSeparated p.left] : T2Space (Point X) := by
  have:=RelativeBetti.BaseChange.affine_t2 ℂ
  exact RelativeBetti.BaseChange.separated p

variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [SmoothOfRelativeDimension 1 X.hom]

def Relations (W:Submodule ℂ (V (SpaceOf X) 1)) :=
  (∀x∈W,∀y∈W,cup (SpaceOf X) x y=0) ∧
  (∀x∈W,cup (SpaceOf X) (conjugation (SpaceOf X) 1 x) x=0 → x=0)

theorem relations [CompactSpace (Point X)] : Relations (DeligneCech.F p e 1 1) := by
  obtain ⟨D,_,h⟩:=containment p e
  have : CompactSpace (SpaceOf X):=inferInstanceAs (CompactSpace (Point X))
  have : T2Space (SpaceOf X):=hausdorff p
  exact ⟨fun _ hx _ hy=>isotropic (h hx) (h hy),fun _ hx=>nonvanishing (h hx)⟩

structure Claims : Prop where
  conformal : ∀ {X : Space} (c d : Chart X), Valid c → Valid d →
    ∀ z ∈ PureSurface.domain c d, AnalyticAt ℂ (PureSurface.trans c d) z
  canonical : ∀ {X : Space} (C D : Atlas (SpaceOf X)), Algebraic C → Algebraic D → periods C = periods D
  curves : ∀ {X Y : Space} {b : Y ⟶ X} (p : X ⟶ affine ℂ) (e : range (along b) = ∅)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]
    [SmoothOfRelativeDimension 1 X.hom],
    (∃ D : Atlas (SpaceOf X), Algebraic D ∧ DeligneCech.F p e 1 1 ≤ periods D) ∧
    (CompactSpace (Point X) → Relations (DeligneCech.F p e 1 1))

theorem verified : Claims where
  conformal _ _ h g _ t := transition h g t
  canonical _ _ h g := compare h g
  curves p e _ _ _ _ _ _ := ⟨containment p e,fun _=>relations p e⟩

end SharpPeriods.PureCharts
