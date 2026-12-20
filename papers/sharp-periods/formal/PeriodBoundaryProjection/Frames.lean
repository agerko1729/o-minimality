module

public import PeriodBoundaryProjection.Algebra

@[expose] public section

/-!
# The normalized logarithm is functorial for noninvertible maps
-/

namespace SharpPeriods.BoundaryProjection

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## The constant rectangular map between horizontal frames
-/

section d30flat

open Hodge (Vec CoverFrame upper)
open scoped Classical
variable {X:Type} [TopologicalSpace X] {V W:X→Type}
  [∀x,AddCommGroup (V x)] [∀x,Module ℂ (V x)] [∀x,AddCommGroup (W x)] [∀x,Module ℂ (W x)]
  {r s : ℕ} {M : Exponential.Mat r} {N : Exponential.Mat s}
  (A : Hodge.Germs V) (B : Hodge.Germs W)
  (U : CoverFrame V M) (Y : CoverFrame W N) (F : ∀x,V x→ₗ[ℂ]W x)
def EqualBase := ∀z∈upper,U.p z=Y.p z
def Same (u : Vec r →ₗ[ℂ] Vec s) := EqualBase U Y ∧ ∀z∈upper,∀v,HEq (Y.b z (u v)) (F (U.p z) (U.b z v))

omit [TopologicalSpace X] in
theorem point {x y : X} (h:x=y) (u:Vec r ≃ₗ[ℂ] V x) (v:Vec s ≃ₗ[ℂ] W y) :
    ∃e:Vec r →ₗ[ℂ] Vec s,∀w,HEq (v (e w)) (F x (u w)) := by
  subst y
  exact ⟨v.symm.toLinearMap.comp ((F x).comp u.toLinearMap),fun _=>heq_of_eq (v.apply_symm_apply _)⟩

theorem identify (hA : BoundaryInvariance.Unique B)
    (hF : ∀x,∀f∈A x,(fun y=>F y (f y))∈B x) (hu : U.Flat A) (hy : Y.Flat B) (h : EqualBase U Y)
    (hc : ∀z∈upper,ContinuousAt U.p z) : ∃!u,Same U Y F u := by
  have hp (z : ℂ) : ∃e:Vec r →ₗ[ℂ] Vec s,z∈upper → ∀w,HEq (Y.b z (e w)) (F (U.p z) (U.b z w)) := by
    by_cases hz : z∈upper
    · obtain ⟨u,hu⟩ := point F (h z hz) (U.b z) (Y.b z)
      exact ⟨u,fun _=>hu⟩
    obtain ⟨u,_⟩ := point F (h _ Hodge.i_upper) (U.b Complex.I) (Y.b Complex.I)
    exact ⟨u,fun k=>(hz k).elim⟩
  choose e he using hp
  have ht (v : Vec r) (z : ℂ) (hz : z∈upper) : ∀ᶠw in 𝓝 z,e w v=e z v := by
    obtain ⟨f,hf,hf'⟩ := hu _ hz v
    obtain ⟨g,hg,hg'⟩ := hy _ hz (e z v)
    have hm := he z hz v
    rw [hf'.self_of_nhds,hg'.self_of_nhds,←h z hz] at hm
    have hv := hA (U.p z) g ((h z hz).symm ▸ hg) _ (hF _ _ hf) (eq_of_heq hm)
    filter_upwards [hf',hg',(hc _ hz).eventually hv,
      (isOpen_lt continuous_const Complex.continuous_im).eventually_mem hz] with w ha hb ht hw
    apply (Y.b w).injective
    refine eq_of_heq ((he w hw v).trans ?_)
    rw [ha,hb,←h w hw,ht]
  refine ⟨e Complex.I,⟨h,fun z hz v=>?_⟩,fun f hh=>?_⟩
  · rw [Hodge.constant_on_upper (f:=fun z=>e z v) (ht v) Hodge.i_upper hz]
    exact he _ hz v
  exact LinearMap.ext fun v=>(Y.b Complex.I).injective
    (eq_of_heq ((hh.2 _ Hodge.i_upper v).trans (he _ Hodge.i_upper v).symm))

variable {u:Vec r→ₗ[ℂ]Vec s} (h:Same U Y F u)
omit [TopologicalSpace X] in
theorem apply_heq {x y:X}{v:V x}{w:V y} (he:x=y) (hv:HEq v w) : HEq (F x v) (F y w) := by
  subst y
  exact heq_of_eq (congrArg (F x) (eq_of_heq hv))

include h
omit [TopologicalSpace X] in
theorem Same.deck (v:Vec r) : u (M *ᵥ v)=N *ᵥ u v := by
  let z := Complex.I
  apply (Y.b (z+1)).injective
  exact eq_of_heq ((h.2 _ (Hodge.shift_upper Hodge.i_upper) _).trans
    ((apply_heq F (U.periodic _ Hodge.i_upper) (U.shift _ Hodge.i_upper v)).trans
      ((h.2 _ Hodge.i_upper v).symm.trans (Y.shift _ Hodge.i_upper _).symm)))

omit [TopologicalSpace X] in
theorem Same.space (P:∀x,Submodule ℂ (V x)){z:ℂ}(hz:z∈upper) :
    ((P _).comap (U.b z).toLinearMap).map u=((P _).map (F _)).comap (Y.b z).toLinearMap := by
  have aux {x y:X} (a:x=y) (L:Vec r≃ₗ[ℂ]V x) (K:Vec s≃ₗ[ℂ]W y)
      (b:∀w,HEq (K (u w)) (F x (L w))) :
      ((P x).comap L.toLinearMap).map u=((P y).map (F y)).comap K.toLinearMap := by
    subst y
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨L w,hw,(eq_of_heq (b w)).symm⟩
    rintro ⟨w,hw,he⟩
    obtain ⟨v,rfl⟩ := L.surjective w
    exact ⟨v,hw,K.injective ((eq_of_heq (b v)).trans he)⟩
  exact aux (h.1 z hz) _ _ (h.2 z hz)

omit [TopologicalSpace X] in
theorem Same.onto (hf:∀x,Surjective (F x)) : Surjective u := by
  apply LinearMap.range_eq_top.mp
  have ht := h.space U Y F (fun _=>⊤) Hodge.i_upper
  simpa only [Submodule.comap_top,Submodule.map_top,LinearMap.range_eq_top.mpr (hf _)] using ht

end d30flat

/-!
## Polynomial and exponential calculus for rectangular maps
-/

section d30inter

open BoundaryLattice Exponential
open Hodge (Vec)
open scoped Matrix.Norms.Operator Classical
variable {r s:ℕ} {A B:Mat r} {C D:Mat s} {f:Vec r→ₗ[ℂ]Vec s}
def Inter (f:Vec r→ₗ[ℂ]Vec s) (B:Mat r)(D:Mat s) := ∀x,f (x ᵥ* B)=f x ᵥ* D
theorem identity : Inter f 1 1 := fun x=>by rw [vecMul_one,vecMul_one]

namespace Inter
variable (h:Inter f A C)
include h
theorem add (k:Inter f B D) : Inter f (A+B) (C+D) := fun x=>by rw [vecMul_add,vecMul_add,map_add,h,k]
theorem sub (k:Inter f B D) : Inter f (A-B) (C-D) := fun x=>by rw [vecMul_sub,vecMul_sub,map_sub,h,k]
theorem mul (k:Inter f B D) : Inter f (A*B) (C*D) := fun x=>by rw [←vecMul_vecMul,←vecMul_vecMul,k,h]
theorem smul (c:ℂ) : Inter f (c•A) (c•C) := fun x=>by rw [vecMul_smul,vecMul_smul,map_smul,h]
theorem pow (n:ℕ) : Inter f (A^n) (C^n) := by
  induction n with
  | zero => simp only [pow_zero];exact identity
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem poly (p:Polynomial ℂ) : Inter f (Polynomial.aeval A p) (Polynomial.aeval C p) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add];exact a.add b
  | monomial n a =>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (h.pow n).smul a

theorem exp : Inter f (NormedSpace.exp A) (NormedSpace.exp C) := by
  intro x
  let u:Mat r→L[ℂ]Vec s := LinearMap.toContinuousLinearMap (f.comp (vecMulBilin ℂ ℂ x))
  let v:Mat s→L[ℂ]Vec s := LinearMap.toContinuousLinearMap (vecMulBilin ℂ ℂ (f x))
  have a:HasSum _ _ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).mapL u
  have b:HasSum _ _ := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) C).mapL v
  refine a.unique (b.congr_fun fun n=>?_)
  exact (h.pow n).smul _ x

theorem power (z:ℂ) : Inter f (BoundaryDisc.power A z) (BoundaryDisc.power C z) := (h.smul z).exp
theorem factors (q:List ℚ) :
    Inter f (Lattice.factors (RingHom.id ℂ) A q) (Lattice.factors (RingHom.id ℂ) C q) := by
  induction q with
  | nil => exact identity
  | cons b q ih => exact (h.sub (identity.smul (b:ℂ))).mul ih
end Inter

theorem append (A:Mat r) (q t:List ℚ) :
    Lattice.factors (RingHom.id ℂ) A (q++t)=
      Lattice.factors (RingHom.id ℂ) A q * Lattice.factors (RingHom.id ℂ) A t := by
  induction q with
  | nil => simp [Lattice.factors]
  | cons a q ih => simp only [List.cons_append,Lattice.factors,ih,mul_assoc]

end d30inter

/-!
## The normalized logarithm is functorial for noninvertible maps
-/

section d30resid

open BoundaryLattice Exponential
open Hodge (Vec)
open scoped Matrix.Norms.Operator Classical
variable {r s:ℕ} {A B:Mat r} {C D:Mat s} {f:Vec r→ₗ[ℂ]Vec s}
variable {I:Set ℚ}

theorem Inter.descend (h:Inter f A C) (he:Surjective f)(hp:Inter f A D) : C=D := by
  apply ext_iff_vecMul.mpr
  intro y
  obtain ⟨x,rfl⟩:=he y
  exact (h x).symm.trans (hp x)

/-- Spectral interpolation on the direct sum gives one polynomial for both logarithms. -/
theorem simultaneous (hi:Separate I)(ha:Labels I A)(hb:Labels I C) :
    ∃p:Poly,A=Polynomial.aeval (BoundaryDisc.power A turn) p ∧ C=Polynomial.aeval (BoundaryDisc.power C turn) p := by
  let t:=Module.finrank ℂ (Vec r × Vec s)
  let u:Vec t≃ₗ[ℂ]Vec r × Vec s := (Module.finBasis ℂ _).equivFun.symm
  let a:Vec t→ₗ[ℂ]Vec r := (LinearMap.fst ℂ _ _).comp u.toLinearMap
  let b:Vec t→ₗ[ℂ]Vec s := (LinearMap.snd ℂ _ _).comp u.toLinearMap
  let F:=u.symm.toLinearMap.comp ((A.vecMulLinear.prodMap C.vecMulLinear).comp u.toLinearMap)
  let E:Mat t:=((Matrix.toLin').symm F)ᵀ
  have he (x:Vec t) : u (x ᵥ* E)=(a x ᵥ* A,b x ᵥ* C) := by
    rw [show E=_ from rfl,vecMul_transpose,←toLin'_apply,LinearEquiv.apply_symm_apply]
    exact u.apply_symm_apply _
  have e₁:Inter a E A:=fun x=>congrArg Prod.fst (he x)
  have e₂:Inter b E C:=fun x=>congrArg Prod.snd (he x)
  have hE:Labels I E:=by
    obtain ⟨v,hv,ev⟩:=ha
    obtain ⟨w,hw,ew⟩:=hb
    refine ⟨v++w,fun x hx=>(List.mem_append.mp hx).elim (hv x) (hw x),ext_iff_vecMul.mpr fun x=>?_⟩
    apply u.injective
    apply Prod.ext
    · change a _=a _
      rw [e₁.factors,append,ev,zero_mul,vecMul_zero,vecMul_zero,map_zero]
    change b _=b _
    rw [e₂.factors,append,ew,mul_zero,vecMul_zero,vecMul_zero,map_zero]
  have hl (x) (hx:(endo (BoundaryDisc.power E turn)).HasEigenvalue x) : ∃q∈I,Complex.exp (turn*(q:ℂ))=x := by
    obtain ⟨y,hy,h⟩ := CurveTest.logarithm_eigenvalue hx
    obtain ⟨q,hq,rfl⟩ := hE.spectrum y hy
    exact ⟨q,hq,h⟩
  obtain ⟨p,hp,hl⟩ := polynomial_residue hl
  have hu := unique_residue hi hE hl hp.symm
  have e₁' := (e₁.power turn).poly p
  have e₂' := (e₂.power turn).poly p
  rw [←hu] at e₁' e₂'
  exact ⟨p,e₁.descend (fun y=>⟨u.symm (y,0),congrArg Prod.fst (u.apply_symm_apply _)⟩) e₁',
    e₂.descend (fun y=>⟨u.symm (0,y),congrArg Prod.snd (u.apply_symm_apply _)⟩) e₂'⟩

theorem Inter.residue (h:Inter f (BoundaryDisc.power A turn) (BoundaryDisc.power C turn))
    (hi:Separate I)(ha:Labels I A)(hb:Labels I C) : Inter f A C := by
  obtain ⟨p,hp,hq⟩:=simultaneous hi ha hb
  exact hp ▸ hq ▸ h.poly p

theorem Inter.space (h:Inter f A C) (P:Submodule ℂ (Vec r)) :
    (P.map A.vecMulLinear).map f=(P.map f).map C.vecMulLinear := by
  rw [←Submodule.map_comp,←Submodule.map_comp,show f.comp A.vecMulLinear=C.vecMulLinear.comp f from LinearMap.ext h]

end d30resid

end
end SharpPeriods.BoundaryProjection
