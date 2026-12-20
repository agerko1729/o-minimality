module

public import PeriodPureFiniteLine.Line

@[expose] public section

/-! # Vanishing of higher Kähler forms from projectivity and generic rank one -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureFiniteLine
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable [IsDomain R] [IsDomain A]

variable (G:Generator ℂ R)

open scoped ExteriorAlgebra
omit [Algebra ℂ A] [IsDomain A] in
theorem projective {V:Type} [AddCommGroup V] [Module A V] [Module.Projective A V] (n:ℕ):
    Module.Projective A (⋀[A]^n V):=by
  obtain ⟨s,h⟩:=Module.projective_def.mp (inferInstance : Module.Projective A V)
  let t:=Finsupp.linearCombination A (id:V→V)
  have k:t.comp s=LinearMap.id:=LinearMap.ext h
  exact Module.Projective.of_split (exteriorPower.map n s) (exteriorPower.map n t)
    (by rw [←exteriorPower.map_comp,k,exteriorPower.map_id])

variable [Module.Projective A (Ω A)]
omit [DecidableEq J] in
include b G in
theorem higher {n:ℕ} (h:1<n):Subsingleton (DeRham.Omega ℂ A n):=by
  have := projective (A:=A) (V:=Ω A) n
  let T:=exteriorPower.ιMulti A n (M:=Ω A)
  have z:T (fun _=>root G)=0:=T.map_eq_zero_of_eq _ (i:=⟨0,by omega⟩) (j:=⟨1,h⟩) rfl (by simp)
  have l (v:Fin n→Ω A):T v=0:=by
    choose a c k u using fun i=>span b G (v i)
    have p:(∏i,a i)≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>k i
    apply smul_right_injective (⋀[A]^n (Ω A)) p
    change (∏i,a i) • T v=_ • 0
    rw [←T.map_smul_univ,funext u,T.map_smul_univ,z,smul_zero,smul_zero]
  have e:(⊤:Submodule A (⋀[A]^n (Ω A)))≤⊥:=by
    rw [←exteriorPower.ιMulti_span,Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    exact l v
  exact ⟨fun x y=>(DeRham.exterior ℂ A n).injective ((e Submodule.mem_top).trans (e Submodule.mem_top).symm)⟩

end SharpPeriods.PureFiniteLine
