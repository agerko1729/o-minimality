module

public import PeriodBoundaryPuiseux.Theorem

@[expose] public section

/-!
# Lifting a chosen meromorphic perturbation outside a coordinate hypersurface
-/

namespace SharpPeriods.BoundaryDense

open Set Function Filter Topology CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryRegular

set_option autoImplicit false

noncomputable section

/-!
## A polynomial obstruction on the étale coordinates of a proper closed subset
-/

section d28pol

open scoped Classical CurveTest CurveTest.DiscGerm
variable {R:Type}[CommRing R][Algebra ℂ R] {n:ℕ}{u:Fin n→R}{d:Fin n→Derivation ℂ R R}
  (hc:Variation.Coordinates u d)

open MvPolynomial (aeval)
abbrev Poly (n:ℕ) := MvPolynomial (Fin n) ℂ
variable [IsDomain R][Algebra.FiniteType ℂ R]
include hc in
theorem avoider (b:R)(hb:b≠0) : ∃p:Poly n,aeval u p≠0 ∧ b ∣ aeval u p := by
  let L:=FractionRing R
  let f:R→ₐ[ℂ]L:=IsScalarTower.toAlgHom ℂ R L
  let v:=f ∘ u
  let F:=IntermediateField.adjoin ℂ (range v)
  have ht: IsIntegral F (f b) := RelativeBetti.DiscMonodromy.coframe hc F f
    (fun i=>IntermediateField.subset_adjoin _ _ (mem_range_self i)) b
  have he (p:Poly n) : aeval v p=f (aeval u p) :=
    (DFunLike.congr_fun (MvPolynomial.comp_aeval u f) p).symm
  let Q := fun x:L=> ∃(p:Poly n)(y:R),aeval v p≠0 ∧ x*(aeval v p)=f y
  have main {x:L} (hx:x∈Algebra.adjoin F {f b}) : Q x := by
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rw [mem_singleton_iff.mp h]
      exact ⟨1,b,by simp,by simp⟩
    | algebraMap t =>
      by_cases h:t.val=0
      · exact ⟨1,0,by simp,by change t.val*_=f 0;rw [h,zero_mul,map_zero]⟩
      obtain ⟨p,q,hq⟩ := (IntermediateField.mem_adjoin_range_iff ℂ v t.val).mp t.property
      have hh : aeval v q≠0 := fun ht=>h (by rw [hq,ht,div_zero])
      exact ⟨q,aeval u p,hh,((eq_div_iff hh).mp hq).trans (he _)⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,a,hp,ha⟩ := hx
      obtain ⟨q,c,hq,hd⟩ := hy
      refine ⟨p*q,a*aeval u q+c*aeval u p,by rw [map_mul];exact mul_ne_zero hp hq,?_⟩
      rw [map_mul,map_add,map_mul,map_mul,←ha,←hd,←he,←he]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨p,a,hp,ha⟩ := hx
      obtain ⟨q,c,hq,hd⟩ := hy
      refine ⟨p*q,a*c,by rw [map_mul];exact mul_ne_zero hp hq,?_⟩
      rw [map_mul,map_mul,←ha,←hd,mul_mul_mul_comm]
  obtain ⟨p,a,hp,ha⟩ := main ht.inv_mem_adjoin
  have hn : f b≠0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hb
  refine ⟨p,fun h=>hp (by rw [he,h,map_zero]),a,?_⟩
  apply IsFractionRing.injective R L
  change f (aeval u p)=f (b*a)
  rw [map_mul,←ha,←he,mul_inv_cancel_left₀ hn]

end d28pol

/-!
## Lifting a chosen meromorphic perturbation outside a coordinate hypersurface
-/

section d28grid

open scoped Classical CurveTest CurveTest.DiscGerm
variable {R:Type}[CommRing R][Algebra ℂ R] {n:ℕ}{u:Fin n→R}{d:Fin n→Derivation ℂ R R}
  (hc:Variation.Coordinates u d)

open MvPolynomial (aeval)
open BoundaryPull (nz)
theorem displace (p:Poly n)(hp:p≠0)(w:Fin n→K)(k:ℕ) :
    ∃c:Fin n→ℂ,aeval (fun i=>w i + BoundaryPull.t^k * algebraMap ℂ K (c i)) p≠0 := by
  let g := fun i x=>w i + BoundaryPull.t^k * algebraMap ℂ K x
  have hi (i) : Injective (g i) := fun _ _ he=>(algebraMap ℂ K).injective
    (mul_left_cancel₀ (pow_ne_zero _ nz) (add_left_cancel he))
  by_contra h
  push Not at h
  have hh : MvPolynomial.map (algebraMap ℂ K) p=0 := by
    apply MvPolynomial.funext_set (fun i=>range (g i)) (fun i=>infinite_range_of_injective (hi i))
    intro x hx
    choose c hc using fun i=>hx i (mem_univ i)
    rw [←funext hc,map_zero,MvPolynomial.eval_map]
    exact h c
  exact hp ((MvPolynomial.map_injective _ (algebraMap ℂ K).injective) (hh.trans (map_zero _).symm))

open Variation.SmoothBase RelativeBetti.DiscMonodromy
open scoped AffineRings
variable (Q:Equations R n) (A:RelativeBetti.DiscMonodromy.Germ R)
include hc
theorem move (j:ℕ) (b:Poly n)(hb:b≠0) :
    ∃D:R→ₐ[ℂ]K,D (aeval u b)≠0 ∧
      ∀i,Small j (D (Q.morphism (MvPolynomial.X i))-A.germ (Q.morphism (MvPolynomial.X i))) := by
  let p := Q.system u
  let a := coords Q A
  have hm : MerVec a := fun _ => A.meromorphic _
  have hA (z : ℂ) : IsUnit (AlgebraicChart.matrix p (a z)) :=
    ((AlgebraicBundle.all_points Q u hc _).mpr (coords_locus Q A z)).1
  obtain ⟨k,hk⟩ := motion p a hm (.of_forall hA) j
  obtain ⟨c,hc'⟩ := displace b hb (A.germ ∘ u) (k+1)
  let b' := fun i (z:ℂ)=>z*c i
  have h₀ (i) : b' i 0=0:=zero_mul _
  have hb' (i) : AnalyticAt ℂ (b' i) 0:=analyticAt_id.mul analyticAt_const
  let q (z : ℂ) : Vec (n+Q.a) := Fin.append (fun i => b' i z) 0
  have hq : AnalyticAt ℂ q 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [q,Fin.append_left] using hb' i
    | right i => simp only [Fin.append_right];exact analyticAt_const
  have hB : q 0=0 := by
    funext i
    induction i using Fin.addCases <;> simp [q,h₀]
  obtain ⟨x,y,hx,hy,hxy,hw⟩ := hk q hq hB
  have ht (w : Vec (n+Q.a)) (i : Fin n) :
      AlgebraicChart.evaluate p w (i.castAdd Q.a) = val (Q.repr (u i)) w := by
    change val (Q.system u _) w = _
    simp only [Equations.system,Fin.append_left]
  have hs (w : Vec (n+Q.a)) (j : Fin Q.a) :
      AlgebraicChart.evaluate p w (Fin.natAdd n j) = val (Q.equation j) w := by
    change val (Q.system u _) w = _
    simp only [Equations.system,Fin.append_right]
  have hv : ∀ᶠ z in 𝓝[≠] 0,Locus Q (x z) := by
    filter_upwards [hw] with z hz i
    have e := congrFun hz (Fin.natAdd n i)
    simpa only [hs,Pi.add_apply,Pi.smul_apply,q,Fin.append_right,Pi.zero_apply,smul_zero,add_zero,a,
      coords_locus Q A z i] using e
  let g (z : ℂ) := if h : Locus Q (x z) then model Q (x z) h else A.point 0
  have hg (f : R) : (fun z=>val (Q.repr f) (x z)) =ᶠ[𝓝[≠] 0] (fun z=>g z f) := by
    filter_upwards [hv] with z hz
    rw [show g z = _ from dite_eq_left hz,reading]
  let C : RelativeBetti.DiscMonodromy.Germ R := ⟨g,fun f=>(hx.eval (Q.repr f)).congr (hg f)⟩

  have hi (i : Fin n) : C.germ (u i) = A.germ (u i)+BoundaryPull.t^(k+1)*algebraMap ℂ K (c i) := by
    have hh := (A.germ_rep (u i)).add ((Rep.parameter.pow (k+1)).mul (Rep.const (c i)))
    refine (C.germ_rep _).unique (hh.congr ?_)
    filter_upwards [hw,hg (u i)] with z hz hgz
    have e := congrFun hz (i.castAdd Q.a)
    have hi : Q.morphism (Q.repr (u i)) = u i := Q.affine.lift_eq _
    simp only [ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,coords_value,hi,q,Fin.append_left,b',←mul_assoc,←pow_succ] at e
    exact e.symm.trans hgz
  have he := DFunLike.congr_fun (MvPolynomial.comp_aeval u C.germ) b
  refine ⟨C.germ,?_,fun i=>Small.of_analytic (C.germ_rep _) (A.germ_rep _) (analyticAt_pi_iff.mp hy i) ?_⟩
  · change C.germ (aeval u b)=_ at he
    rw [he,funext hi]
    exact hc'
  filter_upwards [hv] with z hz
  change g z (Q.morphism (MvPolynomial.X i)) = a z i + z^j * y z i
  rw [show g z = _ from dite_eq_left hz,model,AlgHom.liftOfSurjective_apply,MvPolynomial.aeval_X,hxy]
  rfl

theorem approximate [Algebra.Smooth ℂ R] [IsDomain R] (a:R→ₐ[ℂ]K)(q:R)(hq:q≠0) :
    ∃g:ℕ→(R→ₐ[ℂ]K),(∀k,g k q≠0) ∧ ∀b,Converges (fun k=>g k b) (a b) := by
  let U := (smooth_equations hc).some
  obtain ⟨p,hp,v,hv⟩ := avoider hc q hq
  obtain ⟨B,rfl⟩ := models a
  choose g hg h using fun j=>move hc U B j p (fun he=>hp (by rw [he,map_zero]))
  refine ⟨g,fun k he=>hg k (by rw [hv,map_mul,he,zero_mul]),?_⟩
  exact Converges.polynomials U.morphism U.onto fun i=>Converges.of_order fun j=>h j i

end d28grid

end
end SharpPeriods.BoundaryDense
