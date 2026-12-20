module

public import PeriodBoundaryLefschetz.Fiber

@[expose] public section

/-!
# An actual complex fiber sharing any finite list of geometric data
-/

namespace SharpPeriods.BoundaryLefschetz

open Set Function Cardinal

set_option autoImplicit false

noncomputable section

/-!
## Compatible coefficient changes induce maps on reduced fibers
-/

section d46map

open scoped Classical TensorProduct
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc T right)
open BoundaryParameter (π reduced)
variable {A R E:Type}[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][IsScalarTower ℂ A R]

variable {F U V:Type}[Field F][Algebra ℂ F][CommRing U][CommRing V][Algebra E U][Algebra F V]
  {t:A→ₐ[ℂ]E}{t':A→ₐ[ℂ]F}{i:R→+*U}{j:R→+*V}
  (h:Reduced t i)(g:Reduced t' j)
  {u:Finset A}{v:Finset R}{s:Finset ℂ}

include h
theorem Reduced.scalars (c:ℂ):i (algebraMap ℂ R c)=algebraMap E U (algebraMap ℂ E c):=by
  rw [IsScalarTower.algebraMap_apply ℂ A R,h.base,t.commutes]

theorem Reduced.identity (hv:Determines R v)(a:U→+*U)
    (e:∀z,a (algebraMap E U z)=algebraMap E U z)(f:∀b∈v,a (i b)=i b):a=RingHom.id U:=by
  have he:a.comp i=i:=hv _ _ _ (fun c=>by
    change a (i _)=_
    rw [h.scalars,e]) f
  exact h.uniq _ _ _ e (DFunLike.congr_fun he)

include g
theorem Reduced.send (hu:Determines A u)(hi:∀a∈u,algebraMap A R a∈v)(hp:Permits R v s)
    (a:E→+*F)(ha:∀c∈s,a (algebraMap ℂ E c)=algebraMap ℂ F c)(ht:∀b∈u,a (t b)=t' b):
    ∃q:U→+*V,(∀z,q (algebraMap E U z)=algebraMap F V (a z)) ∧ ∀r∈v,q (i r)=j r:=by
  have:=g.red
  let b:=(algebraMap F V).comp a
  obtain ⟨c,hc,hd⟩:=hp V j (b.comp (algebraMap ℂ E)) (fun d h' =>by
    rw [g.scalars,←ha d h']
    rfl)
  have eqn:c.comp (algebraMap A R)=b.comp t.toRingHom:=by
    refine hu V _ _ (fun z=>?_) (fun z hz=>?_)
    · change c (algebraMap A R (algebraMap ℂ A z))=b (t (algebraMap ℂ A z))
      rw [←IsScalarTower.algebraMap_apply,hc,t.commutes]
      rfl
    change c (algebraMap A R z)=algebraMap F V (a (t z))
    rw [hd _ (hi z hz),g.base,ht z hz]
  obtain ⟨f,e,l⟩:=h.lift V b c (DFunLike.congr_fun eqn)
  exact ⟨f,e,fun z hz=>(l z).trans (hd z hz)⟩

end d46map

/-!
## An isomorphism of fibers across an abstract field isomorphism
-/

section d46equiv

open scoped Classical TensorProduct
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc T right)
open BoundaryParameter (π reduced)
variable {A R E:Type}[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][IsScalarTower ℂ A R]

variable {F U V:Type}[Field F][Algebra ℂ F][CommRing U][CommRing V][Algebra E U][Algebra F V]
  {t:A→ₐ[ℂ]E}{t':A→ₐ[ℂ]F}{i:R→+*U}{j:R→+*V}
  (h:Reduced t i)(g:Reduced t' j)
  {u:Finset A}{v:Finset R}{s:Finset ℂ}

include h g
theorem Reduced.equiv (hu:Determines A u)(hv:Determines R v)
    (hi:∀a∈u,algebraMap A R a∈v)(hp:Permits R v s)
    (a:E≃+*F)(ha:∀c∈s,a (algebraMap ℂ E c)=algebraMap ℂ F c)(ht:∀b∈u,a (t b)=t' b):
    ∃q:U≃+*V,(∀z,q (algebraMap E U z)=algebraMap F V (a z)) ∧ ∀r∈v,q (i r)=j r:=by
  obtain ⟨f,hf,ef⟩:=h.send g hu hi hp a.toRingHom ha ht
  obtain ⟨k,hk,ek⟩:=g.send h hu hi hp a.symm.toRingHom
    (fun c hc=>by rw [←ha c hc];exact a.symm_apply_apply _)
    (fun c hc=>by rw [←ht c hc];exact a.symm_apply_apply _)
  have l:k.comp f=RingHom.id U:=by
    refine h.identity hv _ (fun z=>?_) (fun x hx=>?_)
    · rw [RingHom.comp_apply,hf,hk]
      exact congrArg _ (a.symm_apply_apply z)
    rw [RingHom.comp_apply,ef x hx,ek x hx]
  have r:f.comp k=RingHom.id V:=by
    refine g.identity hv _ (fun z=>?_) (fun x hx=>?_)
    · rw [RingHom.comp_apply,hk,hf]
      exact congrArg _ (a.apply_symm_apply z)
    rw [RingHom.comp_apply,ek x hx,ef x hx]
  let b:U≃+*V:={toFun:=f,invFun:=k,left_inv:=DFunLike.congr_fun l,right_inv:=DFunLike.congr_fun r,
                 map_add':=f.map_add,map_mul':=f.map_mul}
  exact ⟨b,hf,ef⟩

end d46equiv

/-!
## An actual complex fiber sharing any finite list of geometric data
-/

section d46spec

open scoped Schemes AffineRings Classical TensorProduct
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc T right)
open BoundaryParameter (π reduced)
variable {A R E:Type}[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][IsScalarTower ℂ A R]

open BoundaryAffine.Fiber (Q quot)
variable (A R E)[Algebra A E][IsScalarTower ℂ A E]
  [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][IsAlgClosed E]

theorem specialize (he:#E = #ℂ)(X:Finset A)(Y:Finset R)(Z:Finset ℂ):
    ∃(x:Pt A)(a:ℂ≃+*E)(b:Q R x≃+*reduced A R E),
      (∀c,b (algebraMap ℂ _ c)=algebraMap E _ (a c)) ∧
      (∀c∈Z,a c=algebraMap ℂ E c) ∧ (∀z∈X,a (atPt x z)=algebraMap A E z) ∧
      (∀r∈Y,b (quot R x r)=restrictR A R E r):=by
  obtain ⟨u,hu⟩:=determines A
  obtain ⟨v,hv⟩:=determines R
  let U:=u∪X
  let V:=v∪Y∪U.image (algebraMap A R)
  have hU:Determines A U:=fun D _ f g e j=>hu D f g e (fun k hk=>j k (Finset.mem_union_left _ hk))
  have hV:Determines R V:=fun D _ f g e j=>hv D f g e (fun k hk=>j k
    (Finset.mem_union_left _ (Finset.mem_union_left _ hk)))
  have eV:∀b∈U,algebraMap A R b∈V:=fun _ h=>Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨s,hs⟩:=permits A U
  obtain ⟨t,ht⟩:=permits R V
  obtain ⟨a,ha⟩:=scalars E he (s∪t∪Z)
  have h₁:∀c∈s,a c=algebraMap ℂ E c:=fun _ h=>ha _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have h₂:∀c∈t,a c=algebraMap ℂ E c:=fun _ h=>ha _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨f,hf,ef⟩:=hs ℂ (a.symm.toRingHom.comp (algebraMap A E)) (RingHom.id ℂ) (fun c hc=>by
    change a.symm (algebraMap A E (algebraMap ℂ A c))=c
    rw [←IsScalarTower.algebraMap_apply,←h₁ c hc,a.symm_apply_apply])
  let d:A→ₐ[ℂ]ℂ:={f with commutes':=hf}
  let x:Pt A:=Schemes.specMap d
  have ed:atPt x=d:=(Schemes.affineHomeo A).symm_apply_apply d
  have ep:∀z∈U,a (atPt x z)=algebraMap A E z:=by
    intro z hz
    rw [ed]
    change a (f z)=_
    rw [ef z hz]
    exact a.apply_symm_apply _
  obtain ⟨b,hb,eb⟩:=(point R x).equiv (geometric A R E) hU hV eV ht a h₂ ep
  exact ⟨x,a,b,hb,fun _ h=>ha _ (Finset.mem_union_right _ h),
    fun _ h=>ep _ (Finset.mem_union_right _ h),fun _ h=>eb _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩

end d46spec

end
end SharpPeriods.BoundaryLefschetz
