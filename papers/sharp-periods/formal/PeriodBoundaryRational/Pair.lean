module

public import PeriodBoundaryRational.Comparison

@[expose] public section

/-!
# The actual geometric pair downstairs and its comparison
-/

namespace SharpPeriods.BoundaryRational

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Local topological products descend through local sections
-/

section d39products

open scoped Classical
open Cycles.Transport
namespace Products
variable {S T X Y:Type}[TopologicalSpace S][TopologicalSpace T][TopologicalSpace X][TopologicalSpace Y]
  {A:Family S X}{B:Family T Y}{f:S→T}(g:Schemes.BaseChange A.bundle B.bundle f)

include g in
theorem descend (hf:Function.Surjective f)(he:IsLocalHomeomorph f)(h:A.Trivializes) : B.Trivializes:=by
  rintro t
  obtain ⟨s,rfl⟩:=hf t
  obtain ⟨U,P,hU,hP⟩:=h s
  obtain ⟨e,hs,rfl⟩:=he s
  let V:=e.target ∩ e.symm ⁻¹' U
  have hv:V∈𝓝 (e s):=inter_mem (e.open_target.mem_nhds (e.map_source hs))
    ((e.symm.continuousAt (e.map_source hs)) (by rw [e.left_inv hs];exact hU))
  let l:V→U:=fun z=>⟨e.symm z.val,z.prop.2⟩
  have hl:Continuous l:=(e.symm.continuousOn.mono inter_subset_left).domRestrict.subtype_mk _
  let point (t:T)(a:t∈V):A.bundle.space (e.symm t) ≃ₜ B.bundle.space t:=
    (g.point _).trans (Homeomorph.setCongr (congrArg B.bundle.locus (e.right_inv a.1)))
  let back:B.bundle.total V→A.bundle.total U:=fun z=>
    ⟨(e.symm z.val.1,((point z.val.1 z.prop.1).symm ⟨z.val.2,z.prop.2⟩).val),
      z.prop.1.2,((point z.val.1 z.prop.1).symm ⟨z.val.2,z.prop.2⟩).prop⟩
  have hb:Continuous back:=by
    have h₁:Continuous (fun z:B.bundle.total V=>e.symm z.val.1):=
      (continuous_subtype_val.comp hl).comp ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z=>z.prop.1))
    have h₂:Continuous (fun z:B.bundle.total V=>z.val.2):=continuous_snd.comp continuous_subtype_val
    exact (h₁.prodMk (g.lift.continuous.comp ((h₁.prodMk h₂).subtype_mk
        (fun z=>by rw [e.right_inv z.prop.1.1];exact z.prop.2)))).subtype_mk _
  let Q:Product B.bundle V:=
    {Model:=P.Model
     relative:=P.relative
     iso t a:=(P.iso (e.symm t) a.2).trans (point t a)
     preserves t a v:=by
       have ha:=g.relative _ (P.iso (e.symm t) a.2 v).val (P.iso (e.symm t) a.2 v).prop
       rw [e.right_inv a.1] at ha
       exact (P.preserves _ _ v).trans ha
     projection:=P.projection.comp ⟨back,hb⟩
     inverse t a v:=P.inverse _ _ _}
  exact ⟨V,Q,hv,g.proj.continuous.comp (hP.comp (hl.prodMap continuous_id))⟩

end Products

end d39products

/-!
## The actual geometric pair downstairs and its comparison
-/

section d39pair

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}{M:Marks P m}
  {f:affine B⟶S}
variable {p i}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
variable (q:BoundaryCurves.Cover M (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))
variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
variable [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)
local notation "T" => BoundaryCurves.system M b j q
local notation "up" => BoundaryCurves.pair M b j q

omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left] in
include q hs in
theorem trivializes:(family p i).Trivializes:=
  Products.descend (Schemes.geometric p i f) (BoundaryDescent.onto f hs) (BoundaryCover.local_homeo f) q.trivializes

def pair : GeometricPeriods.Pair S where
  X:=X
  Y:=Y
  p:=p
  i:=i
  degree:=1
  stable:=Local.of_product (trivializes q hs)

def compatible : GeometricComparison.Compatible (pair q hs) up f :=
  MixedInverseImage.matching (pair q hs) f q.stable
theorem integral : MixedInverseImage.Integral (compatible q hs) :=
  fun z=>MixedInverseImage.natural p i 1 f z

omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
  [AlgebraicGeometry.Etale f.left] in
theorem level_zero {V:Type}[AddCommGroup V][Module ℂ V](W:Fin 3→Submodule ℂ V):
    AdmissibleGraded.level W MarkedWeights.centers 0=W 1:=by
  refine le_antisymm (iSup_le fun a=>iSup_le fun ha=>?_)
    (le_iSup_of_le (0:Fin 2) (le_iSup_of_le (show MarkedWeights.centers 0≤0 by decide) le_rfl))
  fin_cases a
  · exact le_rfl
  exact False.elim ((show ¬ MarkedWeights.centers 1≤0 by decide) ha)

variable (L:∀y,Site p i y)
def Covered:=∀x, Nonempty (Model (f:=f) (x:=x) q (L (along f x)))
variable {L}(h:Covered q L)
def selection (y:Point S) : (L y).Data :=
  Classical.choice (by
    obtain ⟨z,rfl⟩:=BoundaryDescent.onto f hs y
    exact ⟨(h z).some.site⟩)

include h in
theorem invariant : BoundaryDescent.Invariant (compatible q hs) T:=by
  let A:=selection q hs h
  let C:=compatible q hs
  have a (z:Point (affine B))(k:ℤ):=
    (h z).some.canonical (A (along f z)) k
  have b₁ (z:Point (affine B)):BoundaryDescent.push C ((T).W 1) z=(A (along f z)).W 0:=by
    have e:=(a z 0).1
    rw [level_zero] at e
    exact e
  have b₂ (z:Point (affine B))(k:ℤ):BoundaryDescent.push C ((T).G k) z=(A (along f z)).F k:=(a z k).2
  have b₀ (z:Point (affine B)):BoundaryDescent.push C ((T).W 0) z=⊥:=by
    rw [BoundaryDescent.push,show (T).W 0 z=⊥ from (T).graded.first z,Submodule.map_bot]
  have b₃ (z:Point (affine B)):BoundaryDescent.push C ((T).W 2) z=⊤:=by
    rw [BoundaryDescent.push,show (T).W 2 z=⊤ from (T).graded.last z,Submodule.map_top,
      LinearMap.range_eq_top.mpr (MixedInverseImage.base C z).surjective]
  have c (J:HodgeWeights.Flag up)(R:HodgeWeights.Flag (pair q hs))
      (hr:∀z,BoundaryDescent.push C J z=R (along f z)):BoundaryDescent.Constant C J:=by
    intro z v hv
    rw [hr,hr,hv]
  constructor
  · intro k
    fin_cases k
    · exact c _ (fun _=>⊥) b₀
    · exact c _ (fun y=>(A y).W 0) b₁
    exact c _ (fun _=>⊤) b₃
  exact fun k=>c _ (fun y=>(A y).F k) (fun z=>b₂ z k)

end d39pair

end
end SharpPeriods.BoundaryRational
