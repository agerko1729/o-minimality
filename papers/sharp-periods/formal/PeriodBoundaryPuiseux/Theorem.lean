module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Jacobson.Ring
public import PeriodBoundaryOverlap.Theorem
public import PeriodBoundaryPuiseux.Roots

@[expose] public section

/-!
# Both boundary tests under arbitrary surjective morphisms locally of finite type
-/

namespace SharpPeriods.BoundaryPuiseux

open Set Function Filter Topology Alteration Alteration.Clusters

set_option autoImplicit false

noncomputable section

/-!
## Splitting over the field of meromorphic germs after a power substitution
-/

section d27lists

open scoped Classical CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K Rep fn fn_rep read trace)
open BoundaryCyclic (cover)
variable {r:ℕ}

theorem sub {x y:K}{f g:ℂ→ℂ}(hx:Rep x f)(hy:Rep y g) : Rep (x-y) (fun z=>f z-g z) := by
  change read (x-y)=trace (f-g)
  rw [map_sub,map_sub,hx,hy]

theorem prod {v:Fin r→K}{f:Fin r→ℂ→ℂ} (h:∀i,Rep (v i) (f i)) :
    Rep (∏i,v i) (fun z=>∏i,f i z) := by
  rw [show (fun z=>∏i,f i z)=∏i,f i from funext fun _=>(Finset.prod_apply ..).symm]
  rw [Rep,map_prod,map_prod]
  exact Finset.prod_congr rfl fun i _=>h i

instance cover_nonzero (r:ℕ) : NeZero (common r) := ⟨(common_pos r).ne'⟩
abbrev change (r:ℕ) := (cover (common r)).field
abbrev coefficients (p:Polynomial K)(i:Fin p.natDegree) := fn (p.coeff i.val)
abbrev atPoint (p:Polynomial K)(z:ℂ) := form (fun i=>coefficients p i (z^(common p.natDegree)))

theorem evaluate (p:Polynomial K)(hp:p.Monic)(x:K) :
    Rep ((p.map (change p.natDegree).toRingHom).eval x) (fun z=>(atPoint p z).eval (fn x z)) := by
  have hh (j:ℕ)(hj:j<p.natDegree+1) :
      Rep (change p.natDegree (p.coeff j)) (fun z=>(atPoint p z).coeff j) := by
    by_cases hk:j<p.natDegree
    · simp only [atPoint,form_coeff,dite_eq_left hk]
      exact (cover _).rep (fn_rep _)
    have hj' : j=p.natDegree:=by omega
    subst j
    simp only [hp.coeff_natDegree,map_one,atPoint,form_coeff,lt_self_iff_false,↓reduceDIte,↓reduceIte]
    exact Rep.one
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
  have he (z) : (atPoint p z).eval (fn x z)=∑j∈Finset.range (p.natDegree+1),(atPoint p z).coeff j*(fn x z)^j := by
    rw [Polynomial.eval_eq_sum_range,atPoint,form_nat]
  simp_rw [he]
  exact Rep.sum _ fun j hj=>(hh j (Finset.mem_range.mp hj)).mul ((fn_rep x).pow j)

theorem factors (p:Polynomial K)(hp:p.Monic) :
    ∃v:Fin p.natDegree→K,p.map (change p.natDegree).toRingHom=∏i,(Polynomial.X-Polynomial.C (v i)) := by
  obtain ⟨u,hu,he⟩ := lists (coefficients p) (fun _=>(fn_rep _).meromorphic)
  choose v hv using fun i=>CurveTest.DiscGerm.represent (hu i)
  let _ : Infinite K := Infinite.of_injective _ (algebraMap ℂ K).injective
  refine ⟨v,Polynomial.funext fun x=>?_⟩
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have ht := prod (fun i=>sub (fn_rep x) (hv i))
  refine (evaluate p hp x).unique (ht.congr ?_)
  filter_upwards [he] with z hz
  unfold atPoint
  rw [hz,Probe.factors,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem splits (p:Polynomial K)(hp:p.Monic) : (p.map (change p.natDegree).toRingHom).Splits := by
  obtain ⟨v,hv⟩ := factors p hp
  rw [hv]
  exact Polynomial.Splits.prod fun i _=>.X_sub_C (v i)

theorem root (p:Polynomial K)(hp:p.Monic)(hr:0<p.natDegree) :
    ∃x:K,p.eval₂ (change p.natDegree).toRingHom x=0 := by
  obtain ⟨v,hv⟩ := factors p hp
  let i:Fin p.natDegree := ⟨0,hr⟩
  refine ⟨v i,?_⟩
  rw [←Polynomial.eval_map,hv,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end d27lists

/-!
## The ramified lifting of finite meromorphic field extensions
-/

section d27extend

open scoped Classical CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K Rep fn fn_rep read trace)
open BoundaryCyclic (cover)
variable {r:ℕ}

theorem finite_extension (L:Type)[Field L][Algebra K L][FiniteDimensional K L] :
    ∃u:L→+*K,u.comp (algebraMap K L)=(change (Module.finrank K L)).toRingHom := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let b:=Field.powerBasisOfFiniteOfSeparable K L
  let p:=minpoly K b.gen
  have hd : p.natDegree = Module.finrank K L := b.natDegree_minpoly.trans b.finrank.symm
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b.gen)
  have hr : 0<p.natDegree := by rw [hd];exact Module.finrank_pos
  obtain ⟨x,hx⟩ := root p hp hr
  let _ : Algebra K K := (change p.natDegree).toRingHom.toAlgebra
  let u:=b.lift x hx
  refine ⟨u.toRingHom,?_⟩
  rw [←hd]
  exact RingHom.ext fun z=>u.commutes z

end d27extend

/-!
## A ramified point on any nonempty finite type meromorphic fiber
-/

section d27zar

open scoped Classical CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K Rep fn fn_rep read trace)
open BoundaryCyclic (cover)
variable {r:ℕ}

theorem algebra (A:Type)[CommRing A][Algebra K A][Algebra.FiniteType K A][Nontrivial A] :
    ∃(m:ℕ)(u:A→+*K),u.comp (algebraMap K A)=(change m).toRingHom := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let _ := hI
  let _ := Ideal.Quotient.field I
  let _ := finite_of_finite_type_of_isJacobsonRing K (A⧸I)
  obtain ⟨u,hu⟩ := finite_extension (A⧸I)
  exact ⟨Module.finrank K (A⧸I),u.comp (Ideal.Quotient.mk I),hu⟩

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
theorem fiber {S:Scheme}(f:S⟶Spec (CommRingCat.of K))[LocallyOfFiniteType f] (x:S) :
    ∃(m:ℕ)(t:Spec (CommRingCat.of K)⟶S),t ≫ f=Spec.map (CommRingCat.ofHom (change m).toRingHom) := by
  let A := S.affineOpenCover.X (S.affineCover.idx x)
  let j : Spec A ⟶ S := S.affineCover.f (S.affineCover.idx x)
  let _ : IsOpenImmersion j := S.affineCover.map_prop _
  have hx : x∈range j := S.affineCover.covers x
  let _ : Nontrivial A := PrimeSpectrum.nontrivial hx.choose
  let g := Spec.preimage (j ≫ f)
  let _ : Algebra K A := g.hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap K A))=j ≫ f := Spec.map_preimage _
  let _ : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp (he.symm ▸ (inferInstance:LocallyOfFiniteType (j ≫ f))))
  obtain ⟨m,u,hu⟩ := algebra A
  refine ⟨m,Spec.map (CommRingCat.ofHom u) ≫ j,?_⟩
  rw [Category.assoc,←he,←Spec.map_comp,←CommRingCat.ofHom_comp,hu]

end d27zar

/-!
## The image criterion for lifting a meromorphic field point
-/

section d27lift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeometricPeriods
open scoped Classical CurveTest CurveTest.DiscGerm Schemes AlgebraicGeometry
open CurveTest.DiscGerm (K)
open AlgebraicBundle (FieldPoint)
open BoundaryCyclic (cover)
variable {X Y Z:Schemes.Space}(i:Z⟶X)

def Above (a:FieldPoint X K) :=
    ∃(m:ℕ)(b:FieldPoint Z K),b ≫ i=Schemes.specMap (change m) ≫ a

theorem lift [LocallyOfFiniteType i.left](a:FieldPoint X K) :
    Above i a ↔ a.center∈range i.left := by
  constructor
  · rintro ⟨m,b,hb⟩
    have he := congrArg FieldPoint.center hb
    have hm : (Schemes.specMap (change m)).left (IsLocalRing.closedPoint K)=IsLocalRing.closedPoint K :=
      Subsingleton.elim (α:=PrimeSpectrum K) _ _
    refine ⟨b.center,?_⟩
    change i.left b.center=a.left ((Schemes.specMap (change m)).left (IsLocalRing.closedPoint K)) at he
    rwa [hm] at he
  rintro ⟨y,hy⟩
  let g : Spec (CommRingCat.of K) ⟶ X.left := a.left
  let f := i.left
  obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f:=g) (g:=f) (IsLocalRing.closedPoint K) y hy.symm
  obtain ⟨m,t,ht⟩ := fiber (pullback.fst g f) z
  let u := t ≫ pullback.snd g f
  have he : u ≫ i.left=(Schemes.specMap (change m) ≫ a).left := by
    change (t ≫ pullback.snd g f) ≫ f=Spec.map _ ≫ g
    rw [Category.assoc,←pullback.condition,←Category.assoc,ht]
  let b : FieldPoint Z K := Over.homMk u (by
    rw [←i.w,←Category.assoc,he]
    exact (Schemes.specMap (change m) ≫ a).w)
  exact ⟨m,b,Over.OverMorphism.ext he⟩

theorem lifts [LocallyOfFiniteType i.left] [AlgebraicGeometry.Surjective i.left] : BoundaryOverlap.Lifts i := by
  intro a
  obtain ⟨m,b,hb⟩ := (lift i a).mpr (i.left.surjective a.center)
  exact ⟨common m,inferInstance,b,hb⟩

end d27lift

/-!
## Both boundary tests under arbitrary surjective morphisms locally of finite type
-/

section d27cert

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeometricPeriods
open scoped Classical CurveTest CurveTest.DiscGerm Schemes AlgebraicGeometry
open CurveTest.DiscGerm (K)
open AlgebraicBundle (FieldPoint)
open BoundaryCyclic (cover)
variable {X Y Z:Schemes.Space}(i:Z⟶X)

open BoundaryOverlap (Patch Covers Result)
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  {T:MixedFlags.System P l k}{D:PerversePeriods.Realization P d}(h:MixedFlags.Accepted T D)
  {i}(j:Z⟶Y)

include h in
theorem criterion [LocallyOfFiniteType i.left][AlgebraicGeometry.Surjective i.left]
    [UniversallyClosed Y.hom][Mono j.left] (U:Set (Patch T D i j))(hu:Covers U) :
    Result U := BoundaryOverlap.result h U hu (lifts i)

def Claims : Prop :=
  (∀r:ℕ,Enumerates r ∧ ∀a:Fin r→ℂ→ℂ,(∀i,MeromorphicAt (a i) 0) → HodgeRoots.Lists a (common r)) ∧
  (∀p:Polynomial K,p.Monic →
    ∃v:Fin p.natDegree→K,p.map (change p.natDegree).toRingHom=∏i,(Polynomial.X-Polynomial.C (v i))) ∧
  (∀(L:Type)[Field L][Algebra K L][FiniteDimensional K L],
    ∃u:L→+*K,u.comp (algebraMap K L)=(change (Module.finrank K L)).toRingHom) ∧
  (∀(X Z:Schemes.Space)(i:Z⟶X)[LocallyOfFiniteType i.left](a:FieldPoint X K),Above i a ↔ a.center∈range i.left) ∧
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    ∀(Y Z:Schemes.Space)(i:Z⟶X)[LocallyOfFiniteType i.left][AlgebraicGeometry.Surjective i.left]
    (j:Z⟶Y)[UniversallyClosed Y.hom][Mono j.left](U:Set (Patch T D i j)),Covers U → Result U

theorem verified : Claims :=
  ⟨fun r=>⟨analytic r,lists⟩,factors,finite_extension,fun _ _ i _=>lift i,
      fun _ _ _ _ _ _ _ _ h _ _ _ _ _ j _ _ U=>criterion h j U⟩

end d27cert

end
end SharpPeriods.BoundaryPuiseux
