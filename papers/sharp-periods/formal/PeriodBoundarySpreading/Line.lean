module

public import PeriodBoundarySpreading.Basis

@[expose] public section

/-!
# Descent of any fixed finite set of regular functions
-/

namespace SharpPeriods.BoundarySpreading

open Set Function Filter Topology DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Simultaneous spreading of poles and marked sections
-/

section d43line

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)

variable (A) in
structure Line where
  source : Base A E
  poles:Poles source.B n
  marks:Marks poles m
  a : ∀i,source.f (poles.a i)=P.a i
  b : ∀j,source.f (marks.b j)=M.b j

variable (A)
omit [Algebra ℂ E] [IsScalarTower ℂ A E] in
theorem lines : ∀ᶠz in large (id:Base A E→_),∃w:Line A M,w.source=z:=by
  let f:=Sum.elim P.a M.b
  have b:∀ᶠz in large (id:Base A E→_),∀i,f i∈range z.f:=
    Filter.eventually_all.mpr (fun i=>exists_range _ _)
  have c:∀ᶠz in large (id:Base A E→_),∀i j,f i≠f j → ∀x:z.B,z.f x=f i-f j → IsUnit x:=by
    refine Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>?_
    by_cases h:f i=f j
    · exact .of_forall fun _ e=>(e h).elim
    filter_upwards [unit (id:Base A E→_) _ (sub_ne_zero.mpr h)] with z hz _
    exact hz
  filter_upwards [b,c] with z hb hc
  choose v e using hb
  have d (i j)(p:IsUnit (f i-f j)):IsUnit (v i-v j):=
    hc _ _ (sub_ne_zero.mp p.ne_zero) _ (by rw [map_sub,e,e])
  let Q:Poles z.B n:=⟨fun i=>v (.inl i),fun i j h=>d (.inl i) (.inl j) (P.distinct i j h)⟩
  let N:Marks Q m:=⟨fun i=>v (.inr i),fun i j h=>d (.inr i) (.inr j) (M.distinct i j h),
    fun i j=>d (.inr j) (.inl i) (M.avoids i j)⟩
  exact ⟨⟨z,Q,N,fun i=>e (.inl i),fun j=>e (.inr j)⟩,rfl⟩

end d43line

/-!
## Injective comparison of the punctured polynomial rings
-/

section d43lineMap

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
namespace Line
variable {M}(L:Line A M)
open DeligneLineBase (send base)
local notation "ι" => L.source.j
local notation "Q" => L.poles

abbrev φ: (Q).Ring→ₐ[ℂ]P.Ring:=send Q ((base E P.Ring).comp ι) P.t (by
  intro i
  change IsUnit (P.t-P.c (L.source.f ((Q).a i)))
  rw [L.a]
  exact P.unit i)
theorem on_c (x:L.source.B):L.φ ((Q).c x)=P.c (L.source.f x):=DeligneLineBase.send_c ..
theorem on_t:L.φ (Q).t=P.t:=DeligneLineBase.send_t ..
theorem on_g (i:Fin n):L.φ ((Q).g i)=P.g i:=by
  rw [Poles.g,map_sub,on_t,on_c,L.a]
theorem on_u (i:Fin n):L.φ ((Q).u i)=P.u i:=by
  apply (P.unit i).mul_left_cancel
  rw [P.mul,←on_g L,←map_mul,(Q).mul,map_one]
theorem on_polynomial (v:Polynomial L.source.B):L.φ ((Q).lift v)=P.lift (v.map (ι).toRingHom):=by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add,map_add,map_add,map_add,ha,hb]
  | monomial k x=>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,Poles.constant,Poles.constant,on_c]
    exact congrArg _ (congrArg (fun y=>y^k) L.on_t)
theorem inj:Injective L.φ:=by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨k,p,hp⟩:=IsLocalization.Away.surj (Q).den v
  have e:P.lift (p.map (ι).toRingHom)=0:=by rw [←on_polynomial,←hp,map_mul,hv,zero_mul]
  have h:p=0:=Polynomial.map_injective (ι).toRingHom L.source.inj (by rw [Polynomial.map_zero];exact (map_eq_zero_iff _ P.injective).mp e)
  apply ((IsLocalization.Away.algebraMap_isUnit (S:=(Q).Ring) (Q).den).pow k).mul_right_cancel
  rw [hp,h,map_zero,zero_mul]

theorem polynomial:L.φ (MarkedScheme.polynomial L.marks)=MarkedScheme.polynomial M:=by
  unfold MarkedScheme.polynomial
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _=>by rw [map_sub,L.on_t,L.on_c,L.b]
theorem eval (x:(Q).Ring)(i:Fin (m+1)):L.source.f (L.marks.eval x i)=M.eval (L.φ x) i:=by
  let a: (Q).Ring→ₐ[ℂ]E:=(ι).comp ((L.marks.at' i).restrictScalars ℂ)
  let b: (Q).Ring→ₐ[ℂ]E:= ((M.at' i).restrictScalars ℂ).comp L.φ
  have h:a=b:=DeligneLineBase.ext _ (by
    intro v
    change L.source.f (L.marks.at' i ((Q).c v))=M.at' i (L.φ ((Q).c v))
    rw [L.on_c,AlgHom.commutes,AlgHom.commutes];rfl) (by
    change L.source.f (L.marks.eval (Q).t i)=M.eval (L.φ (Q).t) i
    rw [L.on_t,Marks.at_t,Marks.at_t,L.b])
  exact DFunLike.congr_fun h x
end Line

end d43lineMap

/-!
## Descent of any fixed finite set of regular functions
-/

section d43lift

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
namespace Line
variable {M}(L:Line A M)
open DeligneLineBase (send base)
local notation "ι" => L.source.j
local notation "Q" => L.poles

variable {Z:Type*}(u:Z→Line A M)
local notation "F" => large (Line.source ∘ u)
def supported : Subalgebra E P.Ring where
  carrier:={v|∀ᶠz in F,v∈(u z).φ.range}
  zero_mem':=by simp only [mem_ofPred_eq] at *; filter_upwards [] with x; exact (u x).φ.range.zero_mem
  one_mem':=by simp only [mem_ofPred_eq] at *; filter_upwards [] with x; exact (u x).φ.range.one_mem
  add_mem' a b:=by simp only [mem_ofPred_eq] at *; filter_upwards [a,b] with x h e;exact (u x).φ.range.add_mem h e
  mul_mem' a b:=by simp only [mem_ofPred_eq] at *; filter_upwards [a,b] with x h e;exact (u x).φ.range.mul_mem h e
  algebraMap_mem' e:=by
    filter_upwards [exists_range (Line.source ∘ u) e] with z hz
    obtain ⟨x,rfl⟩:=hz
    exact ⟨_,(u z).on_c x⟩

theorem supported_all:supported u=⊤:=by
  apply BoundaryParameter.generated
  · change ∀ᶠz in F,P.t∈(u z).φ.range
    exact .of_forall (fun z=>⟨_,(u z).on_t⟩)
  intro i
  change ∀ᶠz in F,P.u i∈(u z).φ.range
  exact .of_forall fun z=>⟨_,(u z).on_u i⟩

theorem lift (v:P.Ring):∀ᶠz in F,v∈range (u z).φ:=(supported_all u).ge (show v∈⊤ from trivial)
end Line

end d43lift

end
end SharpPeriods.BoundarySpreading
