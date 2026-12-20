module

public import PeriodPureAnalytic.Germs

@[expose] public section

/-! # Compatible Kähler forms on the two charts of the compactification -/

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

open Cech AlgebraicPairs AlgebraicBundleDiagram DeRham PureSpan
variable {Y:Space} {U:Cover X 2} {b:Y⟶X} (T:Regions U b) (p:X⟶affine ℂ)
theorem horizontal (x : (diagram T p).abs.rel.E) (n : ℕ) :
    (diagram T p).abs.block.h x joint n = pull (T.restriction east joint ej_le) n (x east n) - pull (T.restriction west joint wj_le) n (x west n) := by
  let φ : ((diagram T p).abs.block.X joint).E →ₗ[ℂ] Omega ℂ (T joint).ring n := LinearMap.proj n
  change φ ((diagram T p).abs.block.h x joint) = _
  rw [Block.horiz,map_sum]
  let f (i : I) := φ (∑ e,(shape 2).weight i joint e • ((diagram T p).abs.block.map i joint e).f (x i))
  change ∑ i,f i = _
  have eq : ∑ i ∈ ({east,west} : Finset I),f i = ∑ i,f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ h
    unfold f
    rw [map_sum]
    exact Finset.sum_eq_zero fun e _ =>
      (h (by rcases source (adj e) with rfl|rfl <;> simp)).elim
  have term {i : I} (h : Le i joint) : f i = coefficient i joint • pull (T.restriction i joint h) n (x i n) := by
    unfold f
    rw [map_sum]
    simp only [map_smul]
    change ∑e,(shape 2).weight i joint e • pull (T.restriction i joint h) n (x i n) = _
    rw [←Finset.sum_smul,weight_sum]
  rw [←eq,Finset.sum_pair we.symm,term ej_le,term wj_le,sign_e,sign_w,one_smul,neg_smul,one_smul,sub_eq_add_neg]


theorem agrees (z:(diagram T p).absolute.Z)(m:z.val∈PureForms.forms (diagram T p).abs 1):
    pull (T.restriction west joint wj_le) 1 (z.val west 1)=
      pull (T.restriction east joint ej_le) 1 (z.val east 1):=by
  have k:=congrFun (congrFun z.prop joint) 1
  change (diagram T p).abs.block.d z.val joint 1+(diagram T p).abs.block.h z.val joint 1=0 at k
  rw [horizontal,Block.vert] at k
  have e:z.val joint 0=(0:Omega ℂ (T joint).ring 0):=m joint 0 (by omega)
  change (_:ℂ) • DeRham.d ℂ (T joint).ring 0 (z.val joint 0)+_=0 at k
  rw [e,map_zero,smul_zero] at k
  exact (sub_eq_zero.mp ((zero_add _).symm.trans k)).symm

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

open Cech AlgebraicPairs AlgebraicBundleDiagram DeRham PureSpan

variable {Y:Space} {S B:Type}[CommRing S][Algebra ℂ S][CommRing B][Algebra ℂ B]
    {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B} (D:PureDuo.Two X f g)
    {b:Y⟶X} (T:Regions D.cover b) (p:X⟶affine ℂ) (e:range (along b)=∅)

open PureAtlas (coordinates coordinates_eq square)
def first:=coordinates (T west) D.l (by simp [Schemes.relative]) D.w_range
def second:=coordinates (T east) D.r (by simp [Schemes.relative]) D.e_range
def common:=coordinates (T joint) D.o (by simp [Schemes.relative]) D.j_range

theorem consistent (η:F (T west).ring)(ξ:F (T east).ring)
    (k:pull (T.restriction west joint wj_le) 1 η=pull (T.restriction east joint ej_le) 1 ξ):
    pull f 1 (pull (first D T).toAlgHom 1 η)=pull g 1 (pull (second D T).toAlgHom 1 ξ):=by
  have a:specMap (first D T).toAlgHom ≫ (T west).into=D.l:=coordinates_eq ..
  have b:specMap (second D T).toAlgHom ≫ (T east).into=D.r:=coordinates_eq ..
  have c:specMap (common D T).toAlgHom ≫ (T joint).into=D.o:=coordinates_eq ..
  have t:=square T (first D T) (common D T) wj_le f (by rw [a,c,D.wl])
  have s:=square T (second D T) (common D T) ej_le g (by rw [b,c,D.wr])
  rw [←pull_comp,←pull_comp,←t,←s,pull_comp,pull_comp,k]

def Presents (v:PureCup.V (SpaceOf X) 1):=
  ∃(η:PureTangent.F R)(ξ:PureTangent.F S)(u:PureCup.Raw (SpaceOf X) 1),
    pull f 1 η=pull g 1 ξ ∧ PureCup.Reads u v ∧
    (∀x∈O D.l,∃a,PureGerms.Near u x a ∧ Regular A x a ∧ PureLogarithm.D A x a=form A h D.l η x) ∧
    (∀x∈O D.r,∃a,PureGerms.Near u x a ∧ Regular A x a ∧ PureLogarithm.D A x a=form A h D.r ξ x)

include T in
theorem represent [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [SmoothOfRelativeDimension 1 X.hom]
    {v:PureCup.V (SpaceOf X) 1}(r:v∈DeligneCech.F p e 1 1):Presents A h D v:=by
  obtain ⟨u,z,l,_,m,_,t⟩:=(PureLocal.scheme T p e (PureFibers.layout p b T) v).mp r
  refine ⟨_,_,u,consistent D T _ _ (agrees T p z m),l,?_,?_⟩
  · exact local_read A h D.l T p e west degree_w t (first D T).toAlgHom (coordinates_eq ..)
  exact local_read A h D.r T p e east degree_e t (second D T).toAlgHom (coordinates_eq ..)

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

open Cech AlgebraicPairs AlgebraicBundleDiagram DeRham PureSpan

variable {Y:Space} {S B:Type}[CommRing S][Algebra ℂ S][CommRing B][Algebra ℂ B]
    {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B} (D:PureDuo.Two X f g)
    {b:Y⟶X} (T:Regions D.cover b) (p:X⟶affine ℂ) (e:range (along b)=∅)
theorem charted [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [SmoothOfRelativeDimension 1 X.hom]
    {v:PureCup.V (SpaceOf X) 1}(o:PurePolar.Realized p e) (r:v∈PureDisk.periods A):Presents A h D v:=by
  rw [←o.2.1 A h] at r
  have:=locallyFinite p
  have:=separated p
  exact represent A h D (D.cover.regions b) p e r

end SharpPeriods.PureAnalytic
