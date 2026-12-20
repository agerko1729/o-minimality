module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import PeriodBoundaryMaps.Theorem
public import PeriodSpecializationAffine.Glue

@[expose] public section

/-!
# Open images and compatible affine charts for smooth maps
-/

namespace SharpPeriods.BoundaryDescent

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## Effective descent of regular functions on smooth complex algebras
-/

section d36ring

open scoped Classical TensorProduct
open Schemes (Character)
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra.Smooth ℂ A][Algebra.Smooth ℂ R]

theorem detects {u v:A}(h:∀x:Character A,x u=x v) : u=v:=by
  have : IsReduced A:=SpecializationAffine.reduced
  apply sub_eq_zero.mp
  exact AlgebraicBundleExtension.detects (⊥:Ideal A) Ideal.isRadical_bot (fun x _=>by rw [map_sub,h,sub_self])

variable (f:A→ₐ[ℂ]R)(hf:f.toRingHom.Smooth)
  (ho:Surjective (fun x:Character R=>x.comp f))
include hf ho
theorem regular (v:R)(h:∀x y:Character R,x.comp f=y.comp f → x v=y v) :
    ∃!u:A,f u=v :=by
  let _:=f.toRingHom.toAlgebra
  have : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun z=>(f.commutes z).symm
  have : Algebra.Smooth A R := RingHom.smooth_algebraMap.mp hf
  have := Algebra.Smooth.flat A R
  have : Module.FaithfullyFlat A R:=by
    refine ⟨fun m hm=>?_⟩
    obtain ⟨x,hx⟩:=AlgebraicBundleFree.complex_quotient m
    obtain ⟨y,hy⟩:=ho x
    rw [Ideal.smul_top_eq_map,←hx]
    apply (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr
    intro he
    have hu: (RingHom.ker x).map (algebraMap A R)≤RingHom.ker y:=
      Ideal.map_le_iff_le_comap.mpr fun b hb=>(DFunLike.congr_fun hy b).trans hb
    rw [he] at hu
    exact (RingHom.ker_isPrime y).ne_top (top_unique hu)
  let P:= R ⊗[A] R
  have : Algebra.Smooth R P:=Algebra.Smooth.baseChange A R R
  have : Algebra.Smooth ℂ P:= Algebra.Smooth.comp ℂ R P
  let a:R→ₐ[ℂ]P:=Algebra.TensorProduct.includeLeft
  let b:R→ₐ[ℂ]P:=(Algebra.TensorProduct.includeRight:R→ₐ[A]P).restrictScalars ℂ
  have he:a.comp f=b.comp f:=by
    apply AlgHom.ext
    intro t
    exact ((Algebra.TensorProduct.includeLeft:R→ₐ[A]P).commutes t).trans
      ((Algebra.TensorProduct.includeRight:R→ₐ[A]P).commutes t).symm
  have eqn:a v=b v:=detects fun x=>h (x.comp a) (x.comp b) (by rw [AlgHom.comp_assoc,AlgHom.comp_assoc,he])
  have hd:Algebra.TensorProduct.includeLeftSubRight A R v=0 := sub_eq_zero.mpr eqn
  obtain ⟨u,hu⟩:=((Algebra.IsEffective.of_faithfullyFlat A R) v).mp hd
  exact ⟨u,hu,fun w hw=>FaithfulSMul.algebraMap_injective A R (hw.trans hu.symm)⟩

end d36ring

/-!
## Open images and compatible affine charts for smooth maps
-/

section d36shrink

open AlgebraicGeometry AlgebraicBundle
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along Character)
open TransverseSpecialization (ring ring_character)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom](f:X⟶Y)

theorem lifts {O:X.left.Opens}{y:Point Y}(hy:origin y∈f.left '' (O:Set X.left)) :
    ∃x:Point X,origin x∈O ∧ along f x=y:=by
  obtain ⟨s,hs,h⟩:=hy
  obtain ⟨x,hx,hg⟩:=MixedStalks.specializes s hs
  exact ⟨x,hx,Schemes.origin_injective (hg.mem_closed ((Schemes.origin_closed y).preimage f.left.continuous) h)⟩

theorem onto (h:Function.Surjective f.left):Surjective (along f):=by
  intro y
  obtain ⟨x,hx⟩:=h (origin y)
  obtain ⟨z,_,hz⟩:=lifts f (O:=⊤) ⟨x,trivial,hx⟩
  exact ⟨z,hz⟩

variable (U:Op X)(V:Op Y)(h:U.val≤f.left ⁻¹ᵁ V.val)
omit [Smooth Y.hom] in
theorem chars {x:Point X}(hx:x∈Op.locus U) :
    (Op.char U hx).comp (ring f U V h)=Op.char V (x:=along f x) (h hx):=
  AlgHom.ext fun a=>ring_character f U V h hx a

omit [Smooth Y.hom] in
theorem points (p:Character (Op.ring U)) : Op.point V (p.comp (ring f U V h))=along f (Op.point U p):=by
  have he:=chars f U V h (Op.mem U p)
  rw [Op.char_point] at he
  exact (congrArg (Op.point V) he).trans (Op.point_char V _)

def Hits:=∀y∈Op.locus V,∃x∈Op.locus U,along f x=y

omit [Smooth Y.hom] in
theorem chars_onto (a:Hits f U V):
    Surjective (fun p:Character (Op.ring U)=>p.comp (ring f U V h)):=by
  intro v
  obtain ⟨x,hx,e⟩:=a _ (Op.mem V v)
  refine ⟨Op.char U hx,(Op.embedding V).injective ?_⟩
  rw [points,Op.point_char,e]

omit [Smooth X.hom] in
theorem basic {y:Point X}(hy:y∈Op.locus U)(a:Op.ring U):
    y∈Op.locus (Op.basic U a) ↔ Op.char U hy a ≠ 0 :=
  (MixedStalks.basic y hy a).trans (by rw [show MixedStalks.scalar y hy a=Op.char U hy a from
    (Stalk.char_germ y U hy a).trans (Op.value_eq ..)])

variable [Smooth f.left]
omit [Smooth Y.hom] in
theorem smooth: (ring f U V h).toRingHom.Smooth :=
  (HasRingHomProperty.iff_appLE (P:=@Smooth)).mp inferInstance V U h

include h in
omit [Smooth f.left] in
theorem localize (hf:IsOpenMap f.left) {x:Point X}(hx:x∈Op.locus U):∃(A:Op X)(B:Op Y),
    A≤U ∧ B≤V ∧ x∈Op.locus A ∧ A.val≤f.left ⁻¹ᵁ B.val ∧ Hits f A B :=by
  let W:Y.left.Opens:=⟨f.left '' (U.val:Set X.left),hf _ U.val.isOpen⟩
  obtain ⟨r,hr,hr'⟩:=V.2.exists_basicOpen_le (⟨origin (along f x),⟨origin x,hx,rfl⟩⟩:W) (h hx)
  let A:=Op.basic U (ring f U V h r)
  let B:=Op.basic V r
  have a:A≤U:=Op.basic_le ..
  have he {t:Point X}(ht:t∈Op.locus U): t∈Op.locus A ↔ along f t∈Op.locus B := by
    rw [show A=Op.basic U _ from rfl,show B=Op.basic V r from rfl,
      basic U ht,basic V (show along f t∈Op.locus V from h ht),ring_character]
  refine ⟨A,B,a,Op.basic_le ..,(he hx).mpr hr',?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hg⟩:=MixedStalks.specializes z hz
    exact hg.mem_open (f.left ⁻¹ᵁ B.val).isOpen ((he (a hy)).mp hy)
  intro y hy
  obtain ⟨z,hz,rfl⟩:=lifts f (hr hy)
  exact ⟨z,(he hz).mpr hy,rfl⟩

theorem function {v:Op.ring U}(g:Hits f U V)(a:∀(x y:Point X)(hx:x∈Op.locus U)(hy:y∈Op.locus U),
      along f x=along f y → Op.char U hx v=Op.char U hy v):
    ∃!u:Op.ring V,ring f U V h u=v:=by
  refine regular _ (smooth f U V h) (chars_onto f U V h g) v fun x y e=>?_
  have hv:=a _ _ (Op.mem U x) (Op.mem U y)
    ((points f U V h x).symm.trans ((congrArg (Op.point V) e).trans (points f U V h y)))
  simpa only [Op.char_point] using hv

end d36shrink

end
end SharpPeriods.BoundaryDescent
