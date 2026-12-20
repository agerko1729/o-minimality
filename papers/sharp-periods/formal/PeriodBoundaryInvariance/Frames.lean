module

public import PeriodBoundaryTransport.Weights

@[expose] public section

/-!
# Holomorphic subbundle and flag comparisons
-/

namespace SharpPeriods.BoundaryInvariance

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Unique identification of two horizontal cohomology frames
-/

section d10flat

open Hodge (Vec CoverFrame upper)
open scoped Classical
variable {X:Type} [TopologicalSpace X] {V:X→Type} [∀x,AddCommGroup (V x)] [∀x,Module ℂ (V x)]
  {r s : ℕ} {M : Exponential.Mat r} {N : Exponential.Mat s}
  (A : Hodge.Germs V) (U : CoverFrame V M) (Y : CoverFrame V N)
def EqualBase := ∀z∈upper,U.p z=Y.p z
def Same (u : Vec r ≃ₗ[ℂ] Vec s) := EqualBase U Y ∧ ∀z∈upper,∀v,HEq (Y.b z (u v)) (U.b z v)
def Unique := ∀x,∀f∈A x,∀g∈A x,f x=g x → ∀ᶠ y in 𝓝 x,f y=g y

omit [TopologicalSpace X] in
theorem point {x y : X} (h:x=y) (u:Vec r ≃ₗ[ℂ] V x) (v:Vec s ≃ₗ[ℂ] V y) :
    ∃e:Vec r ≃ₗ[ℂ] Vec s,∀w,HEq (v (e w)) (u w) := by
  subst y
  exact ⟨u.trans v.symm,fun _=>heq_of_eq (v.apply_symm_apply _)⟩

theorem identify (hA : Unique A) (hu : U.Flat A) (hy : Y.Flat A) (h : EqualBase U Y)
    (hc : ∀z∈upper,ContinuousAt U.p z) : ∃!u,Same U Y u := by
  have hp (z : ℂ) : ∃e:Vec r ≃ₗ[ℂ] Vec s,z∈upper → ∀w,HEq (Y.b z (e w)) (U.b z w) := by
    by_cases hz : z∈upper
    · obtain ⟨u,hu⟩ := point (h z hz) (U.b z) (Y.b z)
      exact ⟨u,fun _=>hu⟩
    obtain ⟨u,_⟩ := point (h _ Hodge.i_upper) (U.b Complex.I) (Y.b Complex.I)
    exact ⟨u,fun k=>(hz k).elim⟩
  choose e he using hp
  have ht (v : Vec r) (z : ℂ) (hz : z∈upper) : ∀ᶠw in 𝓝 z,e w v=e z v := by
    obtain ⟨f,hf,hf'⟩ := hu _ hz v
    obtain ⟨g,hg,hg'⟩ := hy _ hz (e z v)
    have hm := he z hz v
    rw [hf'.self_of_nhds,hg'.self_of_nhds,←h z hz] at hm
    have hv := hA (U.p z) g ((h z hz).symm ▸ hg) f hf (eq_of_heq hm)
    filter_upwards [hf',hg',(hc _ hz).eventually hv,
      (isOpen_lt continuous_const Complex.continuous_im).eventually_mem hz] with w ha hb ht hw
    apply (Y.b w).injective
    refine eq_of_heq ((he w hw v).trans ?_)
    rw [ha,hb,←h w hw,ht]
  refine ⟨e Complex.I,⟨h,fun z hz v=>?_⟩,fun f hh=>?_⟩
  · rw [Hodge.constant_on_upper (f:=fun z=>e z v) (ht v) Hodge.i_upper hz]
    exact he _ hz v
  exact LinearEquiv.ext fun v=>(Y.b Complex.I).injective
    (eq_of_heq ((hh.2 _ Hodge.i_upper v).trans (he _ Hodge.i_upper v).symm))

omit [TopologicalSpace X] in
theorem Same.deck {u : Vec r ≃ₗ[ℂ] Vec s} (h : Same U Y u) (v : Vec r) : u (M *ᵥ v)=N *ᵥ u v := by
  let z := Complex.I
  apply (Y.b (z+1)).injective
  exact eq_of_heq ((h.2 _ (Hodge.shift_upper Hodge.i_upper) _).trans
    ((U.shift _ Hodge.i_upper v).trans ((h.2 _ Hodge.i_upper v).symm.trans (Y.shift _ Hodge.i_upper _).symm)))

omit [TopologicalSpace X] in
theorem Same.space {u : Vec r ≃ₗ[ℂ] Vec s} (h : Same U Y u) (W : ∀x,Submodule ℂ (V x)) {z:ℂ} (hz:z∈upper) :
    ((W _).comap (U.b z).toLinearMap).map u.toLinearMap=(W _).comap (Y.b z).toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv]
  have eqn := h.2 z hz (u.symm x)
  rw [u.apply_symm_apply] at eqn
  have aux {x y:X} {v:V x} {w:V y} (a:x=y) (b:HEq w v) : v∈W x ↔ w∈W y := by
    subst y
    rw [eq_of_heq b]
  exact aux (h.1 _ hz) eqn

end d10flat

/-!
## Normalized logarithms intertwine all changes of horizontal frame
-/

section d10similar

open Exponential BoundaryLattice
open scoped Classical Matrix.Norms.Operator
variable {r s : ℕ}
theorem same_rank (u : Hodge.Vec r ≃ₗ[ℂ] Hodge.Vec s) : r=s := by
  simpa only [Hodge.Vec,Module.finrank_fin_fun] using u.finrank_eq

def entries (u : Hodge.Vec r ≃ₗ[ℂ] Hodge.Vec s) : Rect ℂ r s :=
  ((Matrix.toLin').symm u.toLinearMap)ᵀ

theorem entries_apply (u : Hodge.Vec r ≃ₗ[ℂ] Hodge.Vec s) (x : Hodge.Vec r) :
    x ᵥ* entries u = u x := by
  rw [entries,vecMul_transpose,←toLin'_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem entries_unit (u : Hodge.Vec r ≃ₗ[ℂ] Hodge.Vec r) : IsUnit (entries u) := by
  apply vecMul_injective_iff_isUnit.mp
  simpa only [entries_apply] using u.injective

theorem conjugated {A B U : Mat r} {I : Set ℚ} (hs : Separate I) (ha : Labels I A)
    (hb : Labels I B) (hu : IsUnit U)
    (h : U*BoundaryDisc.power B turn=BoundaryDisc.power A turn*U) : SemiconjBy U B A := by
  let E := U⁻¹*A*U
  have hc : SemiconjBy U E A := by
    unfold SemiconjBy E
    rw [←mul_assoc,←mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),one_mul]
  have he : E.charpoly=A.charpoly := by
    rw [show E=U⁻¹*A*U from rfl,charpoly_mul_comm,←mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),one_mul]
  have hi : Labels I E := Spectrum.labels fun a hh=>ha.spectrum a
    ((Disc.eigenvalue_iff_root _ _).mpr (he ▸ (Disc.eigenvalue_iff_root _ _).mp hh))
  have hp : BoundaryDisc.power B turn=BoundaryDisc.power E turn :=
    hu.mul_left_cancel (h.trans ((hc.smul_right turn).exp_right).eq.symm)
  rwa [unique_residue hs hb hi hp]

theorem intertwines {A M : Mat r} {B N : Mat s} (u : Hodge.Vec r ≃ₗ[ℂ] Hodge.Vec s)
    (hm : ∀v,u (v ᵥ* M)=u v ᵥ* N) {e : ℕ} {I : Set ℚ}
    (hs : Separate I) (ha : Labels I A) (hb : Labels I B)
    (hp : BoundaryDisc.power A turn=M^e) (hq : BoundaryDisc.power B turn=N^e) :
    entries u*B=A*entries u ∧
      ∀z,entries u*BoundaryDisc.power B z=BoundaryDisc.power A z*entries u := by
  have h := same_rank u
  subst s
  have hk : SemiconjBy (entries u) N M := by
    apply ext_iff_vecMul.mpr
    intro v
    rw [←vecMul_vecMul,←vecMul_vecMul,entries_apply,entries_apply,hm]
  have he := conjugated hs ha hb (entries_unit u) (by rw [hp,hq];exact hk.pow_right e)
  exact ⟨he,fun z=>(he.smul_right z).exp_right⟩

end d10similar

/-!
## Holomorphic subbundle and flag comparisons
-/

section d10act

open Exponential BoundaryLattice
open scoped Classical Matrix.Norms.Operator
variable {r s : ℕ}
open BoundarySpaces (Sub Family Extends Realizes StableDimension)
variable (u : Hodge.Vec r ≃ₗ[ℂ] Hodge.Vec s)
abbrev act (P : Sub ℂ r) := P.map u.toLinearMap
theorem vec (P : Sub ℂ r) : act u P=P.map (entries u).vecMulLinear :=
  congrArg (fun f=>P.map f) (LinearMap.ext fun v=>(entries_apply _ v).symm)
theorem commutes {A : Mat r} {B : Mat s} (h : entries u*B=A*entries u) (P : Sub ℂ r) :
    act u (P.map A.vecMulLinear)=(act u P).map B.vecMulLinear := by
  rw [vec,vec,←BoundaryTransport.vec_product,←BoundaryTransport.vec_product,h]

theorem extensions {P : Sub ℂ r} {F : Family r} {G : Family s} (h : Extends F P)
    (he : act u ∘ F =ᶠ[𝓝[≠] 0] G) : Extends G (act u P) := by
  obtain ⟨n,v,ha,hi,rfl,hf⟩ := h
  let f := u.toContinuousLinearEquiv.toContinuousLinearMap
  have ht (z) : act u (BoundarySpaces.span (fun i=>v i z)) =
      BoundarySpaces.span (fun i=>u (v i z)) :=
    (BoundaryFlag.span_eq _ _).symm.trans (BoundarySpaces.span_maps _ _)
  refine ⟨n,fun i z=>u (v i z),fun i=>(f.analyticAt _).comp (ha i),
    (u.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr u.injective)).mpr hi,(ht 0).symm,?_⟩
  filter_upwards [hf,he] with z ha hb
  rw [←hb,Function.comp_apply,ha,ht]

theorem rank (P Q : Sub ℂ r) :
    Module.finrank ℂ ↥(act u P⊓act u Q)=Module.finrank ℂ ↥(P⊓Q) := by
  rw [act,act,←Submodule.map_inf _ u.injective,LinearEquiv.finrank_map_eq]

theorem stable {P Q : Sub ℂ r} {F W : Family r} {G U : Family s}
    (he : act u ∘ F=ᶠ[𝓝[≠] 0] G) (hq : act u ∘ W=ᶠ[𝓝[≠] 0] U) :
    StableDimension F W P Q ↔ StableDimension G U (act u P) (act u Q) := by
  apply eventually_congr
  filter_upwards [he,hq] with z a b
  rw [←a,←b,Function.comp_apply,Function.comp_apply,rank,rank]

end d10act

end
end SharpPeriods.BoundaryInvariance
