module

public import PeriodBoundaryGeometricSystem.Theorem

@[expose] public section

/-!
# Spreading a finite projection after flat base change
-/

namespace SharpPeriods.BoundaryDimension

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Integral equations for a finite projection
-/

section d83eq

open scoped Classical
open MvPolynomial (eval₂Hom)
variable {k B k' B':Type} [CommRing k][CommRing B][CommRing k'][CommRing B']
    [Algebra k B][Algebra k' B'] {n:ℕ}

abbrev Poly (n:ℕ)(k:Type)[CommRing k]:=MvPolynomial (Fin n) k
abbrev coord (k:Type)[CommRing k][Algebra k B](t:Fin n→B):Poly n k→+*B:=eval₂Hom (algebraMap k B) t
abbrev Integral (k:Type)[CommRing k][Algebra k B](t:Fin n→B)(x:B):=(coord k t).IsIntegralElem x
abbrev liftPoly (n:ℕ)(f:k→+*k'):Poly n k→+*Poly n k':=MvPolynomial.map f

variable (f:k→+*k')(g:B→+*B')(e:g.comp (algebraMap k B)=(algebraMap k' B').comp f)
      (t:Fin n→B)(x:B)(p:Polynomial (Poly n k))

include e in
theorem square:g.comp (coord k t)=(coord k' (g ∘ t)).comp (liftPoly n f):=by
  apply RingHom.ext
  intro u
  exact (MvPolynomial.eval₂_comp_left g _ t u).trans (by
    rw [e]; exact (MvPolynomial.eval₂_map f (g ∘ t) _ u).symm)

include e in
theorem passes:g (p.eval₂ (coord k t) x)=(p.map (liftPoly n f)).eval₂ (coord k' (g ∘ t)) (g x):=by
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,square f g e]

include e in
theorem push (h:Integral k t x):Integral k' (g ∘ t) (g x):=by
  obtain ⟨w,hw,a⟩:=h
  refine ⟨_,hw.map (liftPoly n f),?_⟩
  rw [←passes f g e,a,map_zero]

include e in
theorem reflect (a:Injective f)(b:Injective g)(v:(p.map (liftPoly n f)).Monic)
    (u:(p.map (liftPoly n f)).eval₂ (coord k' (g ∘ t)) (g x)=0):Integral k t x:=by
  refine ⟨p,Polynomial.monic_of_injective (MvPolynomial.map_injective _ a) v,b ?_⟩
  rw [passes f g e,u,map_zero]

end d83eq

/-!
## Dimension bounds by Noether normalization and incomparability
-/

section d83norm

open scoped Classical
variable (k B:Type)[Field k][CommRing B][Algebra k B] {n:ℕ}

abbrev Bound (R:Type)[CommRing R](d:ℕ):=ringKrullDim R≤d

theorem normalize [Algebra.FiniteType k B]{d:ℕ}(h:Bound B d):
    ∃(n:ℕ)(t:Fin n→B),n≤d ∧ ∀x,Integral k t x:=by
  rcases subsingleton_or_nontrivial B with a|a
  · exact ⟨0,fun _=>0,Nat.zero_le _,fun _=>⟨1,Polynomial.monic_one,Subsingleton.elim _ _⟩⟩
  obtain ⟨m,f,hf,v⟩:=exists_integral_inj_algHom_of_fg k B
  have l:m≤d:=Nat.cast_le.mp ((SpecializationDimension.lower f hf).trans h)
  rw [MvPolynomial.aeval_unique f] at v
  exact ⟨m,_,l,v⟩

theorem dimension (t:Fin n→B)(h:∀x,Integral k t x):Bound B n:=by
  let _ := (coord k t).toAlgebra
  have :Algebra.IsIntegral (Poly n k) B:=⟨h⟩
  have v:StrictMono (PrimeSpectrum.comap (algebraMap (Poly n k) B)):=fun x y u=>
    Ideal.IsIntegral.under_lt_under (R:=Poly n k) (show x.asIdeal<y.asIdeal from u)
  have p:ringKrullDim (Poly n k)=n:=by
    have z:ringKrullDim k=0:=Order.krullDim_eq_zero_of_unique
    simp [Poly,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,z]
  exact (Order.krullDim_le_of_strictMono _ v).trans p.le

theorem generators {R:Type}[CommRing R][Algebra k R](q:R→ₐ[k]B)(hq:Surjective q)
    (s:Finset R)(hs:Algebra.adjoin k (s:Set R)=⊤)(t:Fin n→B)(h:∀x∈s,Integral k t (q x)):Bound B n:=by
  let _ := (coord k t).toAlgebra
  have u (x:R):IsIntegral (Poly n k) (q x):=by
    have e:x∈Algebra.adjoin k (s:Set R):=hs.symm ▸ Algebra.mem_top
    induction e using Algebra.adjoin_induction with
    | mem x hx=>exact h x hx
    | algebraMap c=>
      rw [q.commutes]
      have a:algebraMap k B c=algebraMap (Poly n k) B (MvPolynomial.C c):=by
        change _=MvPolynomial.eval₂ _ t (MvPolynomial.C c)
        rw [MvPolynomial.eval₂_C]
      rw [a]
      exact isIntegral_algebraMap
    | add a b _ _ ha hb=>rw [map_add];exact ha.add hb
    | mul a b _ _ ha hb=>rw [map_mul];exact ha.mul hb
  apply dimension k B t
  intro x
  obtain ⟨y,rfl⟩:=hq x
  exact u y

end d83norm

/-!
## Finitely many coefficients suffice to realize the monic equations
-/

section d83poly

open scoped Classical TensorProduct
open BoundaryAffine (T inc right)
open BoundarySpreading (Base large exists_range tensor unit injects Removes)
variable {A E R:Type}[CommRing A][CommRing R][Field E]
   [Algebra ℂ A][Algebra A E][Algebra A R]{n:ℕ}
local notation "L" => large (id : Base A E→_)

theorem poly (p:Poly n E):∀ᶠU in L,p∈range (liftPoly n U.f.toRingHom):=by
  induction p using MvPolynomial.induction_on with
  | C a=>
    filter_upwards [exists_range id a] with U h
    obtain ⟨v,rfl⟩:=h
    exact ⟨_,MvPolynomial.map_C _ _⟩
  | add p q h t=>
    filter_upwards [h,t] with U h t
    obtain ⟨w,rfl⟩:=h
    obtain ⟨z,rfl⟩:=t
    exact ⟨w+z,map_add ..⟩
  | mul_X p i h=>
    filter_upwards [h] with U h
    obtain ⟨w,rfl⟩:=h
    exact ⟨w*MvPolynomial.X i,by rw [map_mul];exact congrArg _ (MvPolynomial.map_X ..)⟩

theorem polynomial (p:Polynomial (Poly n E)):∀ᶠU in L,p∈range (Polynomial.map (liftPoly n U.f.toRingHom)):=by
  induction p using Polynomial.induction_on' with
  | monomial k a=>
    filter_upwards [poly a] with U h
    obtain ⟨b,rfl⟩:=h
    exact ⟨Polynomial.monomial k b,Polynomial.map_monomial ..⟩
  | add a b h t=>
    filter_upwards [h,t] with U h t
    obtain ⟨w,rfl⟩:=h
    obtain ⟨z,rfl⟩:=t
    exact ⟨w+z,Polynomial.map_add ..⟩

theorem family (v:Fin n→T A R E):∀ᶠU in L,∃w:Fin n→T A R U.B,BoundarySpreading.test U.f ∘ w=v:=by
  have h:∀ᶠU in L,∀i,v i∈range (BoundarySpreading.test U.f):=eventually_all.mpr fun i=>tensor id (v i)
  filter_upwards [h] with U k
  choose w hw using k
  exact ⟨w,funext hw⟩

variable (R) (U:Base A E)
theorem left:
    (BoundarySpreading.test (R:=R) U.f).toRingHom.comp (algebraMap U.B (T A R U.B))=
      (algebraMap E (T A R E)).comp U.f.toRingHom:=by
  ext x
  rfl

variable [Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
theorem lifts (z:R):BoundarySpreading.test U.f (right A R U.B z)=right A R E z:=by
  change U.f 1 ⊗ₜ[A] z=1 ⊗ₜ[A] z
  rw [map_one]

variable {R} (t:Fin n→T A R E)(x:R)
theorem equation (h:Integral E t (right A R E x)):
    ∀ᶠV in L,Injective (BoundarySpreading.test (R:=R) V.f) → ∀w:Fin n→T A R V.B,BoundarySpreading.test V.f ∘ w=t →
      Integral V.B w (right A R V.B x):=by
  obtain ⟨p,a,b⟩:=h
  filter_upwards [polynomial p] with V u j w hw
  obtain ⟨q,hq⟩:=u
  refine reflect _ _ (left R V) w _ q V.inj j (hq.symm ▸ a) ?_
  change (q.map _).eval₂ (coord E (BoundarySpreading.test V.f ∘ w)) (BoundarySpreading.test V.f (right A R V.B x))=0
  rw [hq,hw,lifts];exact b

end d83poly

/-!
## Spreading a finite projection after flat base change
-/

section d83spread

open scoped Classical TensorProduct
open BoundaryAffine (T inc right)
open BoundarySpreading (Base large exists_range tensor unit injects Removes)
variable {A E R:Type}[CommRing A][CommRing R][Field E]
   [Algebra ℂ A][Algebra A E][Algebra A R]{n:ℕ}
local notation "L" => large (id : Base A E→_)
variable [Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]

def Witness (s:Finset R)(d:ℕ)(U:Base A E):Prop:=
  ∃(m:ℕ)(w:Fin m→T A R U.B),m≤d ∧ ∀x∈s,Integral U.B w (right A R U.B x)

variable [IsDomain A][Algebra.FiniteType ℂ R](a:Injective (algebraMap A E))
include a in
theorem spread (s:Finset R){d:ℕ}(h:Bound (T A R E) d):
    ∀ᶠU in L,Module.Flat A U.B → Witness s d U:=by
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  obtain ⟨m,t,u,x⟩:=normalize E _ h
  obtain ⟨c,hc,v⟩:=BoundarySpreading.clear A R
  have b:∀ᶠU in L,∀r∈s,Injective (BoundarySpreading.test (R:=R) U.f) →
      ∀w:Fin m→T A R U.B,BoundarySpreading.test U.f ∘ w=t → Integral U.B w (right A R U.B r):=
    (eventually_all_finset s).mpr (fun r _=>equation t r (x _))
  filter_upwards [b,family t,unit id (algebraMap A E c) ((map_ne_zero_iff _ a).mpr hc)] with U g j q w
  have:=w
  obtain ⟨l,hl⟩:=j
  have f:=injects U.f U.inj v (q _ (U.f.commutes c))
  exact ⟨m,l,u,fun r hr=>g r hr f l hl⟩

end d83spread

end
end SharpPeriods.BoundaryDimension
