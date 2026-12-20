module

public import PeriodBoundaryDescent.Theorem

@[expose] public section

/-!
# Étale maps are local homeomorphisms in the complex topology
-/

namespace SharpPeriods.BoundaryCover

open Set Function Filter Topology CategoryTheory AlgebraicGeometry AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Étale pullback of local coordinates on the complex points
-/

section d37coord

open scoped Classical Schemes AlgebraicGeometry AffineRings
open Schemes (origin Point Character along)
open RationalEtale (coords)
variable {X Y:Schemes.Space}{M:X.left.Modules}{N:Y.left.Modules}

theorem dimension {R:Type}[CommRing R][Nontrivial R][Algebra ℂ R]{n:ℕ}
    {t:Fin n→R}{d:Fin n→Derivation ℂ R R}(c:Variation.Coordinates t d) :
    Module.finrank R (DeRham.One ℂ R)=n:=by
  have h:LinearIndependent R (fun j=>KaehlerDifferential.D ℂ R (t j)):=by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he:=congrArg (d i).liftKaehlerDifferential ha
    simpa [map_sum,map_smul,Derivation.liftKaehlerDifferential_comp_D,c.dual,smul_eq_mul] using he
  exact (Module.finrank_eq_card_basis (Module.Basis.mk h c.span.ge)).trans (Fintype.card_fin _)

variable (U:Chart M)
theorem homeo : IsLocalHomeomorph (coords U.t):=by
  have cont:Continuous (coords U.t):=continuous_pi fun _=>AffineRings.continuous_eval _
  have open_:IsOpenMap (coords U.t):=by
    refine IsOpenMap.of_nhds_le fun x s hs=>?_
    obtain ⟨h⟩:=RationalMorphism.inverse U x
    exact (h.right.and (h.tendsto hs)).mono fun _ ⟨e,h'⟩=>e ▸ h'
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x=>?_
  obtain ⟨h⟩:=RationalMorphism.inverse U x
  obtain ⟨s,hs,ho,hx⟩:=mem_nhds_iff.mp h.left
  refine ⟨s,ho.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cont.comp continuous_subtype_val) ?_ (open_.comp ho.isOpenEmbedding_subtypeVal.isOpenMap)⟩
  intro a b e
  exact Subtype.ext ((hs a.prop).symm.trans ((congrArg h.g e).trans (hs b.prop)))

variable (V:Chart N)(q:V.ring→ₐ[ℂ]U.ring)
theorem etale (e:q.toRingHom.Etale) : IsLocalHomeomorph (fun x:Character U.ring=>x.comp q):=by
  let _:=q.toRingHom.toAlgebra
  have : IsScalarTower ℂ V.ring U.ring:=IsScalarTower.of_algebraMap_eq fun z=>(q.commutes z).symm
  have : Algebra.Etale V.ring U.ring:=RingHom.etale_algebraMap.mp e
  have h:=Fields.transported (L:=U.ring) V.coordinates
  have hn:U.n=V.n:=(dimension U.coordinates).symm.trans (dimension h)
  let B:Chart M:={U with
    n:=V.n
    t:=q ∘ V.t
    d:=Variation.Localization.prolong V.ring U.ring ∘ V.d
    coordinates:=h
    Q:=hn ▸ U.Q}
  have ha:IsLocalHomeomorph (coords V.t ∘ (fun x:Character U.ring=>x.comp q)):=homeo B
  apply ha.of_comp (homeo V)
  exact AffineRings.character_embedding.isInducing.continuous_iff.mpr
    (continuous_pi fun j=>AffineRings.continuous_eval (q j))

end d37coord

/-!
## Étale maps are local homeomorphisms in the complex topology
-/

section d37local

open scoped Classical Schemes AlgebraicGeometry AffineRings
open Schemes (origin Point Character along)
open RationalEtale (coords)
variable {X Y:Schemes.Space}{M:X.left.Modules}{N:Y.left.Modules}

section
variable {R S:Type}[TopologicalSpace R][TopologicalSpace S](f:R→S)
def Around (x:R) := ∃(A:Type)(_ : TopologicalSpace A)(g:A→R),
    x∈range g ∧ IsOpenEmbedding g ∧ IsLocalHomeomorph (f ∘ g)

theorem on_charts (hf:Continuous f)(h:∀x,Around f x) : IsLocalHomeomorph f:=by
  have e:IsOpenMap f:=by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨A,i,g,⟨v,rfl⟩,hg,hh⟩:=h x
    let _:=i
    exact mem_of_superset (hh.isOpenMap.image_mem_nhds (hg.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)))
      (fun _ ⟨a,ha,he⟩=>⟨_,ha,he⟩)
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x=>?_
  obtain ⟨A,i,g,⟨v,rfl⟩,hg,hh⟩:=h x
  let _:=i
  obtain ⟨U,hU,eU⟩:=isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hh v
  obtain ⟨V,iV,hV,xV⟩:=mem_nhds_iff.mp hU
  let W:=g '' V
  have hw:IsOpen W:=hg.isOpenMap V hV
  refine ⟨W,hw.mem_nhds ⟨v,xV,rfl⟩,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.comp continuous_subtype_val) ?_ (e.comp hw.isOpenEmbedding_subtypeVal.isOpenMap)⟩
  rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩ eqn
  have h':(⟨a,iV ha⟩:U)=⟨b,iV hb⟩:=eU.injective eqn
  exact Subtype.ext (congrArg (fun u:U=>g u.val) h')
end

variable [Smooth X.hom][Smooth Y.hom](f:X⟶Y)[AlgebraicGeometry.Etale f.left]
theorem on_modules (M:X.left.Modules)(N:Y.left.Modules)
    [SheafOfModules.IsLocallyFree M][SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N][SheafOfModules.IsFiniteType N] :
    IsLocalHomeomorph (along f):=by
  apply on_charts _ (Schemes.continuous_along _)
  intro x
  obtain ⟨V,hV,_⟩:=shrink N ⊤ (origin (along f x)) trivial
  obtain ⟨U,hU,h⟩:=shrink M (f.left ⁻¹ᵁ V.U.val) (origin x) hV
  let g:=TransverseSpecialization.ring f U.U V.U h
  have he:g.toRingHom.Etale:=(HasRingHomProperty.iff_appLE (P:=@AlgebraicGeometry.Etale)).mp inferInstance V.U U.U h
  refine ⟨_,inferInstance,Op.point U.U,⟨_,Op.point_char U.U hU⟩,Op.embedding _,?_⟩
  have eqn:along f ∘ Op.point U.U=Op.point V.U ∘ (fun q=>q.comp g):=
    funext fun q=>(BoundaryDescent.points _ _ _ h q).symm
  rw [eqn]
  exact (Op.embedding V.U).isLocalHomeomorph.comp (etale U V g he)

theorem local_homeo : IsLocalHomeomorph (along f):=by
  have h (S:Schemes.Space):SheafOfModules.IsFiniteType (SheafOfModules.free (R:=S.left.ringCatSheaf) Unit):=by
    let G:=SheafOfModules.free.generatingSections (R:=S.left.ringCatSheaf) Unit
    exact ⟨⟨G.localGeneratorsData,⟨fun _ => ⟨inferInstanceAs (Finite Unit)⟩⟩⟩⟩
  let _:=h X
  let _:=h Y
  exact on_modules f (SheafOfModules.free Unit) (SheafOfModules.free Unit)

end d37local

end
end SharpPeriods.BoundaryCover
