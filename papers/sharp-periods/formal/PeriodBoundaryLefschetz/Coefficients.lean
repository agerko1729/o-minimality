module

public import PeriodBoundaryLefschetz.Cardinals

@[expose] public section

/-!
# Altering constants without changing selected polynomial values
-/

namespace SharpPeriods.BoundaryLefschetz

open Set Function Cardinal

set_option autoImplicit false

noncomputable section

/-!
## Finite data controlling homomorphisms and their coefficient changes
-/

section d46data

open scoped Classical
variable (R:Type)[CommRing R][Algebra ℂ R]

def Determines (u:Finset R):Prop:=∀(D:Type)[CommRing D](f g:R→+*D),
  (∀c:ℂ,f (algebraMap ℂ R c)=g (algebraMap ℂ R c)) → (∀x∈u,f x=g x) → f=g

def Permits (u:Finset R)(s:Finset ℂ):Prop:=∀(D:Type)[CommRing D](f:R→+*D)(g:ℂ→+*D),
  (∀c∈s,f (algebraMap ℂ R c)=g c) →
  ∃h:R→+*D,(∀c,h (algebraMap ℂ R c)=g c) ∧ ∀x∈u,h x=f x

open MvPolynomial
variable {n:ℕ}
abbrev Poly (n:ℕ):=MvPolynomial (Fin n) ℂ

theorem determines [h:Algebra.FiniteType ℂ R]:∃u,Determines R u:=by
  obtain ⟨n,q,hq⟩:=Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine ⟨Finset.univ.image (fun i=>q (X i)),fun _ _ f g a b=>?_⟩
  have e:f.comp q.toRingHom=g.comp q.toRingHom:=ringHom_ext
    (by intro c;change f (q (algebraMap ℂ _ c))=g (q (algebraMap ℂ _ c)); rw [q.commutes,a])
    (fun i=>b (q (X i)) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩:=hq z
  exact DFunLike.congr_fun e p

def Controls (p:Poly n)(s:Finset ℂ):Prop:=∀(D:Type)[CommRing D](f g:Poly n→+*D),
    (∀c∈s,f (C c)=g (C c)) → (∀i,f (X i)=g (X i)) → f p=g p

theorem control (p:Poly n):∃s,Controls p s:=by
  induction p using MvPolynomial.induction_on with
  | C c=>exact ⟨{c},fun _ _ _ _ e _=>e c (Finset.mem_singleton_self _)⟩
  | add p q hp hq=>
    obtain ⟨s,a⟩:=hp
    obtain ⟨t,b⟩:=hq
    refine ⟨s∪t,fun D _ f g l m=>?_⟩
    rw [map_add,map_add,a D f g (fun c h=>l c (Finset.mem_union_left t h)) m,
        b D f g (fun c h=>l c (Finset.mem_union_right s h)) m]
  | mul_X p i hp=>
    obtain ⟨s,a⟩:=hp
    refine ⟨s,fun D _ f g l m=>?_⟩
    rw [map_mul,map_mul,a D f g l m,m]

theorem controls (t:Finset (Poly n)):∃s,∀p∈t,Controls p s:=by
  choose k hk using control (n:=n)
  exact ⟨t.biUnion k,fun p hp D _ f g h b=>hk p D f g
    (fun c hc=>h c (Finset.mem_biUnion.mpr ⟨p,hp,hc⟩)) b⟩

end d46data

/-!
## Altering constants without changing selected polynomial values
-/

section d46perm

open scoped Classical
variable (R:Type)[CommRing R][Algebra ℂ R]

open MvPolynomial

theorem permits [h:Algebra.FiniteType ℂ R](u:Finset R):∃s,Permits R u s:=by
  obtain ⟨n,p,hp⟩:=Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  choose v hv using hp
  have hs:Surjective p:=fun x=>⟨_,hv x⟩
  obtain ⟨t,ht⟩:=IsNoetherian.noetherian (RingHom.ker p.toRingHom)
  obtain ⟨s,hc⟩:=controls (t∪u.image v)
  refine ⟨s,fun D _ f g he=>?_⟩
  let w:=f.comp p.toRingHom
  let j:=eval₂Hom g (fun i=>w (X i))
  have ha (r:Poly n)(hr:r∈t∪u.image v):w r=j r:=by
    refine hc r hr D w j ?_ ?_
    · intro c e
      change f (p (algebraMap ℂ _ c))=eval₂Hom _ _ (C c)
      rw [p.commutes,eval₂Hom_C,he c e]
    intro i
    exact (eval₂_X g (fun i=>w (X i)) i).symm
  have hk:RingHom.ker p.toRingHom≤RingHom.ker j:=by
    rw [←ht,Submodule.span_le]
    intro r hr
    have hb:r∈RingHom.ker p.toRingHom:=ht ▸ Submodule.subset_span hr
    change j r=0
    rw [←ha r (Finset.mem_union_left _ hr)]
    exact (congrArg f hb).trans (map_zero f)
  let q:=p.toRingHom.liftOfSurjective hs ⟨j,hk⟩
  have eqn (r:Poly n):q (p r)=j r:=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp p.toRingHom hs ⟨j,hk⟩) r
  refine ⟨q,fun c=>?_,fun x hx=>?_⟩
  · rw [←p.commutes c,eqn]
    exact eval₂Hom_C _ _ _
  rw [←hv x,eqn,←ha (v x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
  rfl

end d46perm

end
end SharpPeriods.BoundaryLefschetz
