module

public import PeriodBoundaryParameter.Coordinate

@[expose] public section

/-!
# A nonzero denominator for the entire finite normalization
-/

namespace SharpPeriods.BoundaryParameter

open Set Function Polynomial DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Finite normalization by an integral coordinate and inverse pole factors
-/

section d42integral

open scoped Classical
variable {E:Type}[Field E]{R:Type}[CommRing R][Algebra E R]
variable {n:ℕ}(P:Poles E n)

theorem generated {B:Type}[CommRing B](L:Poles B n)(S:Subalgebra B L.Ring)
    (h:L.t∈S)(g:∀i,L.u i∈S):S=⊤:=by
  have e:S.toSubmodule=⊤:=L.generate _ (by
    intro q
    change L.lift q ∈ S
    induction q using Polynomial.induction_on' with
    | add u v hu hv=>rw [map_add];exact S.add_mem hu hv
    | monomial k x=>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,L.constant]
      exact S.mul_mem (S.algebraMap_mem x) (S.pow_mem h _)) (fun i k=>S.pow_mem (g i) _)
  exact top_unique fun _ _=>e.ge Submodule.mem_top

theorem coordinate : embed P P.t=t:=(embed_lift P X).trans at_X
theorem inverse (i:Fin n):embed P (P.u i)=(t-c (P.a i))⁻¹:=by
  have h:=congrArg (embed P) (P.mul i)
  rw [map_mul,map_one,Poles.g,map_sub,coordinate,AlgHom.commutes] at h
  exact eq_inv_of_mul_eq_one_right h

structure Normalization where
  n:ℕ
  poles:Poles E n
  a:R→ₐ[E]poles.Ring
  inj:Injective a
  finite:a.toRingHom.Finite
  frac:∀v:poles.Ring,∃x y:R,x≠0 ∧ a x*v=a y

variable (f:R→ₐ[E] RatFunc E)
theorem finite [IsDomain R](a:R→ₐ[E]P.Ring)(e:(embed P).comp a=f)
    (p:occurs P f)(ht:Integral f t):a.toRingHom.Finite:=by
  let _:=a.toRingHom.toAlgebra
  have :IsScalarTower E R P.Ring:=IsScalarTower.of_algebraMap_eq fun x=>(a.commutes x).symm
  have:=P.smooth
  have:=Algebra.FiniteType.of_restrictScalars_finiteType E R P.Ring
  let S:Subalgebra E P.Ring:=(integralClosure R P.Ring).restrictScalars E
  have valid (x:P.Ring)(hx:Integral f (embed P x)):x∈S:=by
    obtain ⟨v,hv,z⟩:=hx
    refine ⟨v,hv,injects P ?_⟩
    change (embed P).toRingHom (v.eval₂ a.toRingHom x)=(embed P).toRingHom 0
    rw [map_zero,hom_eval₂,show (embed P).toRingHom.comp a.toRingHom=f.toRingHom from congrArg AlgHom.toRingHom e]
    exact z
  have h:S=⊤:=by
    apply generated P S (valid _ (by rw [coordinate];exact ht))
    intro i
    obtain ⟨r,hr⟩:=p i
    apply valid
    rw [inverse]
    exact at_root f r _ ((mem_roots (f r).denom_ne_zero).mp hr)
  have :Algebra.IsIntegral R P.Ring:=⟨fun x=>h.ge (show x∈⊤ from trivial)⟩
  exact (show Module.Finite R P.Ring from Algebra.IsIntegral.finite)

end d42integral

/-!
## Rationality of the geometric generic function field
-/

section d42from

open scoped Classical
variable {E:Type}[Field E]{R:Type}[CommRing R][Algebra E R]
variable [IsAlgClosed E](f:R→ₐ[E]RatFunc E)
theorem normalization [Algebra.FiniteType E R] (h : Generates f) :
    Nonempty (Normalization (E:=E) (R:=R)) := by
  have:=h.inj.isDomain f
  obtain ⟨g,hg,t⟩ := prepare f h
  obtain ⟨n,P,a,e,p⟩ := poles g
  have u (x) : embed P (a x)=g x := DFunLike.congr_fun e x
  refine ⟨⟨n,P,a,?_,finite P g a e p t,fun x => ?_⟩⟩
  · intro x y w;apply hg.inj;rw [← u,← u,w]
  obtain ⟨v,w,hv,hw⟩ := hg.frac (embed P x)
  exact ⟨v,w,hv,injects P (by rw [map_mul,u,u,hw])⟩

theorem rational [IsDomain R] [Algebra.FiniteType E R]
    (e : FractionRing R ≃ₐ[E] RatFunc E) : Nonempty (Normalization (E:=E) (R:=R)) := by
  let j := Algebra.algHom E R (FractionRing R)
  let f := e.toAlgHom.comp j
  refine normalization f ⟨e.injective.comp (IsFractionRing.injective _ _),fun x => ?_⟩
  obtain ⟨b,a,ha,hb⟩ := IsFractionRing.div_surjective R (e.symm x)
  have hn : j a≠0 := by
    rw [← map_zero j]
    exact (IsFractionRing.injective _ _).ne (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  refine ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp ha,?_⟩
  change e (j a)*x=e (j b)
  rw [← e.apply_symm_apply x,← map_mul,mul_comm]
  exact congrArg e ((div_eq_iff hn).mp hb).symm

end d42from

/-!
## A nonzero denominator for the entire finite normalization
-/

section d42cond

open scoped Classical
variable {E:Type}[Field E]{R:Type}[CommRing R][Algebra E R]
variable [IsDomain R](D:Normalization (E:=E) (R:=R))
def Conductor (c:R):=∀v:D.poles.Ring,∃b:R,D.a b=D.a c*v

theorem conductor:∃c:R,c≠0 ∧ Conductor D c:=by
  let _:=D.a.toRingHom.toAlgebra
  have :Module.Finite R D.poles.Ring:=D.finite
  obtain ⟨w,hw⟩:=(Module.Finite.fg_top:(⊤:Submodule R D.poles.Ring).FG)
  choose x y hx hxy using D.frac
  refine ⟨∏i∈w,x i,Finset.prod_ne_zero_iff.mpr fun i _=>hx i,fun v=>?_⟩
  have h:v∈Submodule.span R (w:Set D.poles.Ring):=hw.ge Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨d,hd⟩:=Finset.dvd_prod_of_mem x hv
    exact ⟨d*y v,by rw [hd,map_mul,map_mul,←hxy];ring⟩
  | zero=>exact ⟨0,by simp⟩
  | add a b _ _ t u=>
    obtain ⟨c,hc⟩:=t
    obtain ⟨d,hd⟩:=u
    exact ⟨c+d,by rw [map_add,mul_add,hc,hd]⟩
  | smul r v _ t=>
    obtain ⟨c,hc⟩:=t
    exact ⟨r*c,by rw [map_mul,hc,Algebra.smul_def,mul_left_comm];rfl⟩

end d42cond

end
end SharpPeriods.BoundaryParameter
