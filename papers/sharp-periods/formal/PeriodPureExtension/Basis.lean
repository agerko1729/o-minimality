module

public import PeriodPureSerre

@[expose] public section

/-! # Extending an algebra basis by clearing denominators on both sides -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureExtension
open PureCurve (P L incl reverse)
variable {A B:Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] [Algebra P A] [Algebra L B]
    {J:Type} [Fintype J] (b:Module.Basis J P A)
    (p:P→ₐ[ℂ]L) (f:A→ₐ[ℂ]B)

structure Line : Prop where
  unit : IsUnit (p Polynomial.X)
  bound : ∀x:L,∃n:ℕ,∀k≥n,∃t:P,p Polynomial.X ^ k*x=p t

open LaurentPolynomial
theorem left : Line incl where
  unit:=by rw [PureCurve.incl_X];exact isUnit_T _
  bound x:=by
    obtain ⟨n,h⟩:=PureBirkhoff.enough x
    refine ⟨n,fun k s=>?_⟩
    obtain ⟨v,e⟩:=h _ s
    exact ⟨v,by rw [PureCurve.incl_X,T_pow,mul_one,mul_comm,e]⟩

theorem right : Line reverse where
  unit:=by rw [PureCurve.reverse_X];exact isUnit_T _
  bound x:=by
    let f:L≃ₐ[ℂ]L:=invert
    have t:f.toAlgHom.comp incl=reverse:=by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply,PureCurve.incl_X,PureCurve.reverse_X]
      exact invert_T 1
    have h (v:P):f (incl v)=reverse v:=DFunLike.congr_fun t v
    obtain ⟨n,a⟩:=left.bound (f.symm x)
    refine ⟨n,fun k s=>?_⟩
    obtain ⟨v,e⟩:=a _ s
    exact ⟨v,by simpa only [map_mul,map_pow,h,AlgEquiv.apply_symm_apply] using congrArg f e⟩

structure Away : Prop where
  bind : ∀x,f (algebraMap P A x)=algebraMap L B (p x)
  injective : Injective f
  clear : ∀x, Proj.Cleared f (algebraMap P A Polynomial.X) x

namespace Away
variable {f p} (a:Away p f) (u:Line p)
include a u

theorem independent : LinearIndependent L (fun i=>f (b i)):=by
  rw [Fintype.linearIndependent_iff]
  intro c h
  choose n e using fun i=>u.bound (c i)
  let N:=Finset.univ.sup n
  choose v k using fun i=>e i N (Finset.le_sup (f:=n) (Finset.mem_univ i))
  have g:∑i,v i • b i=0:=by
    apply a.injective
    rw [map_sum,map_zero]
    have t:=congrArg (fun x:B=>p Polynomial.X ^ N • x) h
    rw [smul_zero,Finset.smul_sum] at t
    refine (Finset.sum_congr rfl fun i _=>?_).trans t
    rw [PureTrace.equivariant p f a.bind,←k,mul_smul]
  have r:=Fintype.linearIndependent_iff.mp b.linearIndependent v g
  intro i
  apply (u.unit.pow N).mul_left_cancel
  rw [k,r,map_zero,mul_zero]

theorem generate : ⊤≤Submodule.span L (range (fun i=>f (b i))) :=by
  let U:=Submodule.span L (range (fun i=>f (b i)))
  have m(y:A):f y∈U:=by
    rw [←b.sum_repr y,map_sum]
    refine U.sum_mem fun i _=>?_
    rw [PureTrace.equivariant p f a.bind]
    exact U.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  intro x _
  obtain ⟨k,y,h⟩:=a.clear x
  apply (U.smul_mem_iff_of_isUnit (u.unit.pow k)).mp
  rw [Algebra.smul_def,map_pow,←a.bind,←h]
  exact m y

def frame:=Module.Basis.mk (a.independent b u) (a.generate b u)

theorem eq (i:J):a.frame b u i=f (b i):=Module.Basis.mk_apply ..

end Away
end SharpPeriods.PureExtension
