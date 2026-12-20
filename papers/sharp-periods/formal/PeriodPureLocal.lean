module

public import PeriodPureLocal.Primitives

@[expose] public section

/-! # Holomorphic singular representatives of the first Hodge step -/

noncomputable section

open Set Function Filter CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLocal
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings
variable {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
    {Y : TopCat.{0}} {U : Cech.Cover Y m} (T : U.Atlas ∅ S.space)

open AlgebraicBundleLine
def liftMap (i:Cech.Index m) {R:Type} [CommRing R] [Algebra ℂ R] (p:S.R i →ₐ[ℂ] R) :
    C(points R,Y) := (T.map i).comp (SmoothDescent.pre p)

def Local (z:S.absolute.Z) (f:Raw Y 1) :=
  ∀ (i:Cech.Index m), Cech.level i=0 →
  ∀ {R J:Type} [CommRing R] [Algebra ℂ R] [Fintype J] (p:S.R i →ₐ[ℂ] R) (D:Sheet ℂ R J) (x:Pt R),
    Germ D (pull (liftMap S T i p) f) (DeRham.pull p 1 (z.val i 1)) x

theorem local_of_agrees (z:S.absolute.Z) (f:Raw Y 1) (hf:diff f=0) (e:Agrees S E T z f) : Local S T z f := by
  intro i hi R J _ _ _ p D x
  have a : Integrates (E i) (pull (Y:=points (S.R i)) (T.map i) f) (z.val i 1) := fun σ=>(e i hi σ).symm
  have d : DeRham.d ℂ R 1 (DeRham.pull p 1 (z.val i 1))=0 := by
    rw [←DeRham.pull_d,PureReality.closed S z i hi,map_zero]
  exact germ (a.pull (standard D) p) D (closed_pull (liftMap S T i p) hf) d x

def Realizes (x:V Y 1) := ∃(f:Raw Y 1)(z:S.absolute.Z), Reads f x ∧ S.abs.grade.part 1 z.val=z.val ∧
  z.val∈PureForms.forms S.abs 1 ∧ Agrees S E T z f ∧ Local S T z f

theorem realizes {x:V Y 1} (h:x∈step S E T) : Realizes S E T x := by
  obtain ⟨f,z,hf,a,b,c⟩:=representative S E T h
  exact ⟨f,z,hf,a,b,c,local_of_agrees S E T z f hf.closed c⟩

theorem lift_edge {X:Type} [TopologicalSpace X] {p:C(X,Y)} (hp:Topology.IsEmbedding p)
    {U:Set X} {σ:Simp Y 1} (h:σ∈within (p '' U) 1) : ∃τ∈within U 1,p.comp τ=σ := by
  choose u hu e using h
  have c:Continuous u:=hp.isInducing.continuous_iff.mpr (by rw [show p ∘ u=σ from funext e];exact σ.continuous)
  exact ⟨⟨u,c⟩,hu,ContinuousMap.ext e⟩

theorem unique {x y:V Y 1} {z:S.absolute.Z} {f g:Raw Y 1}
    (hf:Reads f x) (hg:Reads g y) (e:Agrees S E T z f) (d:Agrees S E T z g) : x=y := by
  apply LinearMap.ext
  intro w
  obtain ⟨a,p,q⟩:=U.small_cycle w
  rw [←hf _ _ q,←hg _ _ q]
  refine supported_ext ?_ p
  rintro σ ⟨j,hj⟩
  rw [extend_atom,extend_atom]
  let i:=Cech.single j
  have a' : range (T.map i)=U.opens j:=by rw [T.image,U.intersection_single]
  have k:σ∈within (T.map i '' univ) 1:=by rw [image_univ,a'];exact hj
  obtain ⟨τ,hτ,rfl⟩:=lift_edge (T.embedding i) k
  have hi:Cech.level i=0:=Cech.level_single j
  exact extension (Y:=points (S.R i)) (AlgebraicBundleSheet.full (E i)).captures
    (closed_pull _ hf.closed) (closed_pull _ hg.closed)
    (fun θ=>(e i hi θ).symm.trans (d i hi θ)) τ hτ

def classOf (z:S.absolute.Z) := S.abs.grade.at' 1 (S.absolute.cls z)

theorem at_class (z:S.absolute.Z) (p:S.abs.grade.part 1 z.val=z.val) :
    S.absolute.cls z=(classOf S z).val := by
  change S.absolute.cls z=S.absolute.cls (S.abs.grade.z 1 z)
  exact congrArg S.absolute.cls (Subtype.ext p.symm)

theorem integrates (z:S.absolute.Z) (p:S.abs.grade.part 1 z.val=z.val) (d:z.val∈PureForms.forms S.abs 1) :
    ∃f:Raw Y 1,Reads f (period S E T (classOf S z)) ∧ Agrees S E T z f := by
  obtain ⟨f,v,hf,hv,e⟩:=residual S E T _ z (at_class S z p) d
  obtain ⟨u,hu⟩:=glue S E T v hv
  have t:=hf.add (coboundary u)
  rw [add_zero] at t
  refine ⟨_,t,fun i hi σ=>?_⟩
  have b:=e i hi σ
  rw [PureReality.edge S E v i hi,←hu i hi,←hu i hi] at b
  exact sub_eq_iff_eq_add'.mp b

theorem iff_realizes (x:V Y 1) : x∈step S E T ↔ Realizes S E T x := by
  refine ⟨realizes S E T,?_⟩
  rintro ⟨f,z,hf,p,d,e,_⟩
  obtain ⟨g,hg,v⟩:=integrates S E T z p d
  exact ⟨classOf S z,((PureForms.filtration S.abs).mem 1 1 _).mpr ⟨z,p,d,at_class S z p⟩,
    unique S E T hg hf v e⟩

end SharpPeriods.PureLocal

end

noncomputable section

open Set Function Filter CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLocal
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings

open AlgebraicGeometry Schemes AlgebraicBundleCech
variable {X Y:Space} {m:ℕ} {U:Cover X m} {b:Y⟶X} (T:Regions U b) (p:X⟶affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] (e:range (along b)=∅) (E:AffineRings.Layout (T.covering p).cochains)

theorem scheme (x:V (DeligneCech.points X) 1) : x∈DeligneCech.F p e 1 1 ↔
    Realizes (diagram T p) (DeligneCech.frames T p E) (DeligneCech.atlas T p e) x := by
  rw [←DeligneCech.actual T p e E]
  exact iff_realizes _ _ _ _

structure Claims : Prop where
  local_periods : ∀ {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
    {Y : TopCat.{0}} {U : Cech.Cover Y m} (T : U.Atlas ∅ S.space) (x : V Y 1),
    x ∈ step S E T ↔ Realizes S E T x
  scheme : ∀ {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]
    (e : range (along b) = ∅) (E : AffineRings.Layout (T.covering p).cochains) (x : V (DeligneCech.points X) 1),
    x ∈ DeligneCech.F p e 1 1 ↔ Realizes (diagram T p) (DeligneCech.frames T p E) (DeligneCech.atlas T p e) x

theorem verified : Claims := ⟨@iff_realizes,@scheme⟩

end SharpPeriods.PureLocal
