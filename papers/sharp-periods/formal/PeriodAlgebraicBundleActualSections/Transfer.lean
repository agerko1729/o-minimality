module

public import PeriodAlgebraicBundleActualBase

@[expose] public section

/-! # Pulling back regular functions between arbitrary affine sites -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology

variable {S T:Space} (u:T⟶S) {V:S.left.Opens} {W:T.left.Opens} (e:W≤u.left ⁻¹ᵁ V)
    (A:Patch S) (B:Patch T) (f:A.ring→ₐ[ℂ]B.ring)
    (h:specMap f≫A.enter=B.enter≫u) (a:range A.enter.left⊆V) (b:range B.enter.left⊆W)
include h in
theorem regular :
    A.regular a≫CommRingCat.ofHom f.toRingHom=u.left.appLE V W e ≫ B.regular b := by
  unfold Patch.regular
  rw [Category.assoc,←Scheme.ΓSpecIso_naturality,←Category.assoc,←Category.assoc]
  let q := Spec.map (CommRingCat.ofHom f.toRingHom)
  have ha := Scheme.Hom.appLE_comp_appLE q A.enter.left V ⊤ ⊤ (A.above a) (show ⊤ ≤ q ⁻¹ᵁ ⊤ from le_rfl)
  have hb := Scheme.Hom.appLE_comp_appLE B.enter.left u.left V W ⊤ e (B.above b)
  have hc : q≫A.enter.left=B.enter.left≫u.left := congrArg Over.Hom.left h
  have ht : q.appLE ⊤ ⊤ le_rfl=q.appTop := (Scheme.Hom.app_eq_appLE q (U:=⊤)).symm
  rw [ht] at ha
  simp only [hc] at ha
  exact congrArg (· ≫ (Scheme.ΓSpecIso B.ring).hom) (ha.trans hb.symm)

theorem scalar (x:Point T) (hx:origin x∈W) (c:Γ(S.left,V)) :
    Patch.evalRegular x hx (u.left.appLE V W e c)=Patch.evalRegular (along u x) (e hx) c := by
  have hh := regular u e (Patch.test (along u x)) (Patch.test x) (AlgHom.id ℂ ℂ)
    (by rw [spec_id,Category.id_comp];rfl) (Patch.atTest (along u x) (e hx)) (Patch.atTest x hx)
  exact (ConcreteCategory.congr_hom hh c).symm

variable {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S)
local instance compact : QuasiCompact p.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  infer_instance

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## A morphism from the original relative cohomology sheaf -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family Matches extend evaluates)
open AlgebraicBundleSheaf (source read)
open AlgebraicBundleRestriction (forward)
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable {p i k u g}
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep compact
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] (D:Image (family p i k u g))
    {V:S.left.Opens} {W:T.left.Opens} (z:LocalClass.Section p i k V)
variable (r:RegularSingular D.F)

def linear (V:S.left.Opens) : LocalClass.Section p i k V →ₗ[Γ(S.left,V)] Γ(forward (M:=D.M) u,V) where
  toFun z := extend D z le_rfl r
  map_add' a b := by
    refine AlgebraicBundleActualBase.unique D _ (evaluates D _ le_rfl r) ?_
    intro x hx v
    change (family p i k u g).cycles x at v
    change D.period (extend D a le_rfl r + extend D b le_rfl r) x v=_
    rw [AlgebraicBundleSheaf.period_add D x hx]
    refine (congrArg₂ (·+·) (evaluates D a le_rfl r x hx v) (evaluates D b le_rfl r x hx v)).trans ?_
    exact (DFunLike.congr_fun (map_add (LocalClass.evaluate p i k (along u x) hx) a b) _).symm
  map_smul' t a := by
    refine AlgebraicBundleActualBase.unique D _ (evaluates D _ le_rfl r) ?_
    intro x hx v
    change (family p i k u g).cycles x at v
    change D.period (u.left.app V t • extend D a le_rfl r) x v=_
    rw [AlgebraicBundleSheaf.period_smul D x hx,Scheme.Hom.app_eq_appLE u.left,
      scalar u le_rfl x hx]
    refine (congrArg (Patch.evalRegular (along u x) hx t * ·) (evaluates D a le_rfl r x hx v)).trans ?_
    exact (DFunLike.congr_fun (map_smulₛₗ (LocalClass.evaluate p i k (along u x) hx) t a) _).symm

abbrev pull (V:S.left.Opens) := (linear D r V).comp (read p i k V).toLinearMap
theorem natural {U V:S.left.Opens} (j:U≤V) (s:Γ(source p i k,V)) :
    pull D r U (AlgebraicBundle.Stalk.cut _ j s)=AlgebraicBundle.Stalk.cut (forward (M:=D.M) u) j (pull D r V s) := by
  apply AlgebraicBundleActualBase.unique D _ (evaluates D _ le_rfl r)
  have a : u.left ⁻¹ᵁ U ≤ u.left ⁻¹ᵁ V := fun _ h=>j h
  let t := read p i k V s
  have b := AlgebraicBundleActualBase.cut D t (evaluates D t le_rfl r) a
  intro x hx z
  refine (b x hx z).trans ?_
  have eq : read p i k U (AlgebraicBundle.Stalk.cut _ j s)=LocalClass.restrict t j :=
    AlgebraicBundleSheaf.cut ..
  exact DFunLike.congr_fun ((LocalClass.restrict_value t j (along u x) hx).symm.trans
    (congrArg (fun v=>values v (along u x)) eq.symm)) _

def map : source p i k ⟶ forward (M:=D.M) u :=
  AlgebraicBundleRestriction.assemble (pull D r) (fun j s=>natural D r j s)
def Identifies (v:source p i k ⟶ forward (M:=D.M) u) :=
  ∀ (V:S.left.Opens) (s:Γ(source p i k,V)), Matches D (read p i k V s) (show Γ(D.M,u.left ⁻¹ᵁ V) from v.app V s)
theorem identifies : Identifies D (map D r) := fun _ _=>evaluates D _ le_rfl r
include r in
theorem comparison : ∃!e,Identifies D e := by
  refine ⟨map D r,identifies D r,fun e he=>?_⟩
  ext V w
  exact AlgebraicBundleActualBase.unique D _ (he V w) (identifies D r V w)

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## Recognizing related derivations after restricting the source to an étale chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology

open AlgebraicBundle.Operators
variable {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
theorem detect (f:A→ₐ[ℂ]B) (hf:f.toRingHom.Etale) (g:B→ₐ[ℂ]C)
    (v:Derivation ℂ B B) (w:Derivation ℂ C C)
    (h:∀x,w (g (f x))=g (v (f x))) : FormalConnection.Related g v w := by
  let _ := f.toRingHom.toAlgebra
  let _ := g.toRingHom.toAlgebra
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp hf
  have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  have : IsScalarTower ℂ B C := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
  let d : Derivation ℂ B C := {
    __ := (w.toLinearMap.comp g.toLinearMap) - (g.toLinearMap.comp v.toLinearMap)
    map_one_eq_zero' := by
      change w (g 1)-g (v 1)=0
      simp
    leibniz' x y := by
      change w (g (x*y))-g (v (x*y))=g x*(w (g y)-g (v y))+g y*(w (g x)-g (v x))
      rw [map_mul,w.leibniz,v.leibniz]
      simp only [smul_eq_mul,map_add,map_mul]
      ring }
  have e : d.liftKaehlerDifferential=0 := by
    refine LinearMap.ext_on (Localization.span_d ℂ A B) ?_
    rintro _ ⟨a,rfl⟩
    rw [comp_apply,Derivation.liftKaehlerDifferential_comp_D]
    exact sub_eq_zero.mpr (h a)
  intro x
  exact sub_eq_zero.mp ((d.liftKaehlerDifferential_comp_D x).symm.trans (DFunLike.congr_fun e _))

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## Related vector fields on a pulled-back Čech diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundle (Op)
open AlgebraicBundleSheaf.Site (slope algebra Derv deriv gauss)
variable {S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
  (E:LocalClass.Site p i) {B:Patch T} [IsOpenImmersion B.enter.left]
  {f:E.patch.ring→ₐ[ℂ]B.ring} (h:Adapted p i u E.patch B f)

def target : LocalClass.Site (pr₂ p u) (pullMap p u i) := ⟨B,h.atlas E.atlas⟩
variable {V:Op S} {W:Op T} (e:W.val≤u.left ⁻¹ᵁ V.val) (v:Derv V) (w:Derv W)
def Related := ∀x,w (u.left.appLE V.val W.val e x)=u.left.appLE V.val W.val e (v x)
variable (r:Related e v w) (j:E.openSet≤V.val) (l:(target E h).openSet≤W.val)
include r in
theorem related : FormalConnection.Related f (slope j v) (slope l w) := by
  apply detect (algebra j) (AlgebraicBundleSheaf.Site.etale V E.patch j)
  intro x
  let q : Op.ring V →+* Op.ring W := (u.left.appLE V.val W.val e).hom
  have eq (z:Op.ring V) : f (algebra j z) = algebra l (q z) :=
    ConcreteCategory.congr_hom (regular u e E.patch B f h.base j l) z
  have p' : w (q x)=q (v x) := r x
  exact ((congrArg (slope l w) (eq x)).trans (AlgebraicBundleSheaf.Site.relation l w _)).trans
    (((congrArg (algebra l) p').trans (eq (v x)).symm).trans
      (congrArg f (AlgebraicBundleSheaf.Site.relation j v x).symm))

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators
include r in
theorem derivative {k:ℕ} (z:E.Classes k) :
    deriv l w (h.change E.atlas k z)=h.change E.atlas k (deriv j v z) := by
  let _ := locallyFinite (B.projection (pr₂ p u))
  let _ := separated (B.projection (pr₂ p u))

  let A : Regions (h.node.cover E.atlas.cover) (B.mark (pr₂ p u) (pullMap p u i)) :=
    (h.atlas E.atlas).regions
  exact FormalConnection.base_change ((h.covered E.atlas).algebraic E.atlas.regions A)
    (Embeddings.generators _) (Embeddings.generators _) (related E h e v w r j l) z

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## The connection on an arbitrary smaller representative -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology

open AlgebraicBundle (Op)
open AlgebraicBundleSheaf.Site (Derv deriv)
open AlgebraicBundleClasses (realizes)
attribute [local instance] AlgebraicBundleIntrinsic.compact
variable {S:Space} [Smooth S.hom] {P:Pair S} [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
  (D:Image P) (r:RegularSingular D.F) (J:LocalClass.Site P.p P.i)
def openSite {T X Y:Space} {p:X⟶T} {i:Y⟶X} (L:LocalClass.Site p i) : Op T :=
  ⟨L.openSet,isAffineOpen_opensRange L.patch.enter.left⟩
abbrev sectionAt (z:J.Classes P.degree) : Γ(D.M,J.openSet) := (realizes D r).apply (J.rep z).asSection
theorem formula (d:Derv (openSite J)) (z:J.Classes P.degree) :
    (D.F.affine (openSite J)).apply d (sectionAt D r J z) =
      sectionAt D r J (deriv (U:=openSite J) le_rfl d z) := by
  let F := AlgebraicBundleSheaf.read P.p P.i P.degree J.openSet
  let t := F.symm (J.rep z).asSection
  have ht : F t = (J.rep z).asSection := F.apply_symm_apply _
  have hz : Presents (F t) (J.rep z) := by rw [ht];exact ⟨le_rfl,fun _ _=>rfl⟩
  let w := ((AlgebraicBundleSheaf.gauss P).affine (openSite J)).apply d t
  have he := AlgebraicBundleSheaf.actual P.p P.i P.degree (openSite J) d t J z le_rfl hz
  have hw : F w=(J.rep (deriv (U:=openSite J) le_rfl d z)).asSection := by
    apply Subtype.ext;funext x
    exact he.choose_spec x.val x.prop
  have hh := AlgebraicBundleSheaf.horizontal D r (openSite J) d t
  change (D.F.affine _).apply d ((realizes D r).apply (F t))=(realizes D r).apply (F w) at hh
  rw [ht,hw] at hh
  exact hh

end SharpPeriods.AlgebraicBundleActualSections


end

/-! ## Restricting covariant derivatives to an affine site -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualSections
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology

open AlgebraicBundle (Op)
open AlgebraicBundleSheaf.Site (Derv deriv)
variable {S:Space} [Smooth S.hom] {P:Pair S} [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
  (D:Image P) (r:RegularSingular D.F) (J:LocalClass.Site P.p P.i)
theorem atSite {W:Op S} (j:J.openSet≤W.val) (w:Derv W) (y:Γ(D.M,W.val)) (z:J.Classes P.degree)
    (h:AlgebraicBundle.Stalk.cut D.M j y=sectionAt D r J z) :
    AlgebraicBundle.Stalk.cut D.M j ((D.F.affine W).apply w y)=sectionAt D r J (deriv j w z) := by
  let O := openSite J
  have t : O ≤ W := j
  let v := Op.prolong W O t w
  have hv := Op.related W O t w
  have k : deriv (U:=openSite J) le_rfl v z = deriv j w z :=
    congrArg (fun δ=>(AlgebraicBundleSheaf.Site.gauss J.atlas _).apply δ z)
      (AlgebraicBundleSheaf.Site.extend (A:=J) (U:=O) le_rfl t hv).symm
  exact (D.F.res t hv y).trans ((congrArg ((D.F.affine O).apply v) h).trans
    ((formula D r J v z).trans (congrArg (sectionAt D r J) k)))

end SharpPeriods.AlgebraicBundleActualSections
