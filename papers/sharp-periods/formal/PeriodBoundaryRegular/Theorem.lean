module

public import PeriodBoundaryRegular.Adic
public import PeriodRelativeBettiDisc.Approximate
public import PeriodSpecializationStrata.Patch

@[expose] public section

/-!
# Disc regularity from algebraic curve tests by a finite jet calculation
-/

namespace SharpPeriods.BoundaryRegular

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Solving perturbations at arbitrarily high orders
-/

section d4motion

open Variation.SmoothBase RelativeBetti.DiscMonodromy
open scoped Classical CurveTest CurveTest.DiscGerm AffineRings Topology
variable {m : ℕ} (p : Fin m → Poly m) (a : ℂ → Vec m)
open AlgebraicChart
/- The proof of `DiscMonodromy.perturb` works for every sufficiently large power.
Keeping this quantifier controls the resulting change in every coordinate. -/
private theorem perturb_large (h : MerVec a) (hi : ∀ᶠ z in 𝓝[≠] (0:ℂ), IsUnit (matrix p (a z))) :
    ∀ᶠ k : ℕ in atTop, ∃ (u : ℂ × Vec m → Vec m), AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), u (z,0) = 0) ∧ ∀ᶠ t in 𝓝 (0:ℂ × Vec m), t.1 ≠ 0 →
        AlgebraicChart.evaluate p (step p a k t.1 (u t)) = AlgebraicChart.evaluate p (a t.1) + t.1^k • t.2 := by
  obtain ⟨r,hr,he⟩ := remainder p a h
  filter_upwards [eventually_gt_atTop 0,eventually_all.mpr hr] with k hk hp
  let b : ℂ × Vec m → Triple m := fun t => (t.1,t.2,t.1^k)
  let g : ℂ × Vec m → Vec m := fun t => t.2 + t.1^k • r (b t)
  have hb : AnalyticAt ℂ b 0 := analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_fst.fun_pow k))
  have hz : b 0 = 0 := by simp [b,hk.ne']
  have hd : AnalyticAt ℂ (fun t : Triple m => t.1^k • r t) (b 0) := by
    rw [hz]
    exact AnalyticAt.pi hp
  have hg : AnalyticAt ℂ g 0 := analyticAt_snd.fun_add (hd.comp hb)
  have h₀ (v) : g (0,v) = v := by simp [g,hk.ne']
  have hs (z : ℂ) (v) (hu : IsUnit (matrix p (a z))) :
      AlgebraicChart.evaluate p (step p a k z v) = AlgebraicChart.evaluate p (a z) + z^k • g (z,v) := by
    rw [step,he z _ _ hu]
    simp [g,b,smul_add,smul_smul,pow_two,add_assoc]
  have ht := eventually_nhdsWithin_iff.mp hi
  have hn : ∀ᶠ z in 𝓝 (0:ℂ), g (z,0) = 0 := by
    filter_upwards [ht] with z hh
    by_cases e : z = 0
    · rw [e,h₀]
    have hw := hs z 0 (hh e)
    simp only [step,mulVec_zero,smul_zero,add_zero] at hw
    exact (smul_eq_zero.mp (add_eq_left.mp hw.symm)).resolve_left (pow_ne_zero k e)
  obtain ⟨u,hu,hu₀,h₁,h₂⟩ := solve hg h₀ hn
  refine ⟨u,hu,hu₀,h₁,?_⟩
  filter_upwards [h₂,(continuous_fst.continuousAt (x := (0:ℂ × Vec m))).eventually ht] with t h' hw he'
  rw [hs _ _ (hw he'),h']


private theorem clears {f : ℂ→ℂ} (h : MeromorphicAt f 0) :
    ∀ᶠk:ℕ in atTop, AnalyticAt ℂ (fun z=>z^k*f z) 0 := by
  obtain ⟨i,hi⟩ := h
  simp only [sub_zero,smul_eq_mul] at hi
  filter_upwards [eventually_ge_atTop i] with k hk
  have he := (analyticAt_id.fun_pow (k-i)).fun_mul hi
  simpa only [id_eq,←mul_assoc,←pow_add,Nat.sub_add_cancel hk] using he

theorem motion (h : MerVec a) (hi : ∀ᶠ z in 𝓝[≠] (0:ℂ), IsUnit (matrix p (a z))) (n : ℕ) :
    ∃k:ℕ,∀b:ℂ→Vec m,AnalyticAt ℂ b 0 → b 0=0 →
      ∃ (x y : ℂ→Vec m),MerVec x ∧ AnalyticAt ℂ y 0 ∧
        (∀ z,x z=a z+z^n • y z) ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
          AlgebraicChart.evaluate p (x z) = AlgebraicChart.evaluate p (a z)+ z^k • b z := by
  have hm := mer_inverse p a h
  have hh := eventually_all.mpr fun i=>eventually_all.mpr fun j=>clears (hm i j)
  have hp : ∀ᶠ k : ℕ in atTop,∀ i j,AnalyticAt ℂ (fun z=>z^(k-n)*inverse p a z i j) 0 := by
    obtain ⟨v,hv⟩ := eventually_atTop.mp hh
    filter_upwards [eventually_ge_atTop (v+n)] with k hk
    exact hv _ (by omega)
  obtain ⟨k,hk,hd,u,hu,_,_,he⟩ :=
    ((eventually_ge_atTop n).and (hp.and (perturb_large p a h hi))).exists
  refine ⟨k,fun b hb hb₀=>?_⟩
  let v := fun z : ℂ=>(z,b z)
  have hv : AnalyticAt ℂ v 0 := analyticAt_id.prod hb
  have hz : v 0=0 := by simp [v,hb₀]
  let g := fun z=>u (v z)
  have hg : AnalyticAt ℂ g 0 := (hz.symm ▸ hu).comp hv
  let y := fun z=>z^(k-n) • (inverse p a z *ᵥ g z)
  let x := fun z=>step p a k z (g z)
  have hy : AnalyticAt ℂ y 0 := by
    refine AnalyticAt.pi fun i=>?_
    simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum,←mul_assoc]
    exact Finset.analyticAt_fun_sum _ fun j _=>(hd i j).fun_mul (analyticAt_pi_iff.mp hg j)
  have hx (z : ℂ) : x z = a z + z^n • y z := by
    simp only [x,y,step,smul_smul,←pow_add,Nat.add_sub_of_le hk]
  refine ⟨x,y,?_,hy,hx,?_⟩
  · intro i
    simp only [hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (h i).fun_add ((analyticAt_id.fun_pow n).fun_mul (analyticAt_pi_iff.mp hy i)).meromorphicAt
  rw [←hz] at he
  filter_upwards [(hv.continuousAt.eventually he).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h hz
  exact h hz

end d4motion

/-!
## Approximation of the whole affine point by algebraic arcs to any finite order
-/

section d4approx

open Variation.SmoothBase RelativeBetti.DiscMonodromy
open scoped Classical CurveTest CurveTest.DiscGerm AffineRings Topology
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (Q : Equations R n)
  {u : Fin n → R} {d : Fin n → Derivation ℂ R R} (hc : Variation.Coordinates u d)
  (A : RelativeBetti.DiscMonodromy.Germ R)
include hc
theorem interpolates [Algebra.FiniteType ℂ R] (j : ℕ) : ∃ (c : ℝ) (γ : Arc R c),
    ∀ i, Small j (γ.germ (Q.morphism (MvPolynomial.X i)) - A.germ (Q.morphism (MvPolynomial.X i))) := by
  let p := Q.system u
  let a := coords Q A
  have hm : MerVec a := fun _ => A.meromorphic _
  have hA (z : ℂ) : IsUnit (AlgebraicChart.matrix p (a z)) :=
    ((AlgebraicBundle.all_points Q u hc _).mpr (coords_locus Q A z)).1
  obtain ⟨k,hk⟩ := motion p a hm (.of_forall hA) j
  choose r hr b hb h₀ he using fun i => approximate (A.meromorphic (u i)) k
  let q (z : ℂ) : Vec (n+Q.a) := Fin.append (fun i => b i z) 0
  have hq : AnalyticAt ℂ q 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [q,Fin.append_left] using hb i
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
  have hi (i : Fin n) : C.germ (u i)∈ground := by
    have hh : Rep (r i) (fun z=>val (Q.repr (u i)) (x z)) := by
      apply (he i).congr
      filter_upwards [hw] with z hz
      have e := congrFun hz (i.castAdd Q.a)
      have hi : Q.morphism (Q.repr (u i)) = u i := Q.affine.lift_eq _
      simpa only [ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,coords_value,hi,q,Fin.append_left] using e.symm
    rw [(C.germ_rep (u i)).unique (hh.congr (hg _))]
    exact hr i
  obtain ⟨c,hc'⟩ := (CurveTest.small C.analytic).exists
  let D : CurveTest.Arc R c := ⟨C.point,fun i z hz hd => hc' z hz hd i,
    C.meromorphic,fun b=>RelativeBetti.DiscMonodromy.algebraic (C.germ_rep b) (coframe (L:=K) hc ground C.germ hi b)⟩
  refine ⟨c,D,fun i=>Small.of_analytic (D.germ_rep _) (A.germ_rep _) (analyticAt_pi_iff.mp hy i) ?_⟩
  filter_upwards [hv] with z hz
  change g z (Q.morphism (MvPolynomial.X i)) = a z i + z^j * y z i
  rw [show g z = _ from dite_eq_left hz,model,AlgHom.liftOfSurjective_apply,MvPolynomial.aeval_X,hxy]
  rfl

theorem approximates [Algebra.Smooth ℂ R] :
    ∃ (c : ℕ→ℝ) (γ : ∀j,Arc R (c j)),∀ b,Converges (fun j=>(γ j).germ b) (A.germ b) := by
  let _ : Nontrivial R := (A.point 0).toRingHom.domain_nontrivial
  let Q := (smooth_equations hc).some
  choose c γ h using interpolates Q hc A
  exact ⟨c,γ,Converges.polynomials Q.morphism Q.onto fun i=>Converges.of_order fun j=>h j i⟩

end d4approx

/-!
## Approximation preserving all algebraic equations of the original germ
-/

section d4image

open RelativeBetti.DiscMonodromy Variation.SmoothBase
open scoped Classical CurveTest CurveTest.DiscGerm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra ℂ R] [Algebra ℂ B]

def compose {c : ℝ} (γ : Arc B c) (g : R →ₐ[ℂ] B) : Arc R c :=
  ⟨fun z=>(γ.point z).comp g,fun x=>γ.analytic (g x),fun x=>γ.meromorphic (g x),fun x=>γ.algebraic (g x)⟩

theorem compose_germ {c : ℝ} (γ : Arc B c) (g : R →ₐ[ℂ] B) :
    (compose γ g).germ=γ.germ.comp g :=
  AlgHom.ext fun x=>((compose γ g).germ_rep x).unique (γ.germ_rep (g x))

theorem algebraic_regular {r s : ℕ} {w : Fin r→R} {Y : Fin r→Sq R s} [Algebra.FiniteType ℂ R] (h : Test w Y) {c : ℝ} (γ : Arc R c) :
    Nearby.Regular (connection (BoundaryLattice.pull w Y γ.germ)) := by
  obtain ⟨F⟩ := γ.solution w Y
  obtain ⟨Z⟩ := BoundaryLattice.arc h γ F (represents_left 0)
  obtain ⟨hp,hu,q,_,ht⟩ := Z.normal (BoundaryLattice.pulls w Y γ)
  exact ⟨_,q,hp,hu,ht⟩

variable [Algebra.FiniteType ℂ R] (f : R →ₐ[ℂ] K)

theorem approximation :
    ∃ (c : ℕ→ℝ) (γ : ∀j,Arc R (c j)),(∀ b,Converges (fun j=>(γ j).germ b) (f b)) ∧
      ∀j z b,f b=0 → (γ j).point z b=0 := by
  let A := f.range
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨x,hx,hh⟩ := SpecializationStrata.generic_smooth A
  let C := Localization.Away x
  let g := (IsScalarTower.toAlgHom ℂ A C).comp f.rangeRestrict
  have hu : IsUnit (A.val x) := isUnit_iff_ne_zero.mpr fun h=>hx (Subtype.ext h)
  let a : C →ₐ[ℂ] K := IsLocalization.Away.liftAlgHom x hu
  have he (b) : a (g b)=f b := by
    change IsLocalization.Away.liftAlgHom x hu (algebraMap A C (f.rangeRestrict b))=f b
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  let _ : Nontrivial C := a.toRingHom.domain_nontrivial
  let _ : Algebra.IsStandardSmooth ℂ C := hh
  obtain ⟨D,hD⟩ := models (B:=C) a
  obtain ⟨n,t,d,hc⟩ := standard_coordinates C
  obtain ⟨c,γ,hγ⟩ := approximates hc D
  refine ⟨c,fun j=>compose (γ j) g,fun b=>?_,fun j z b hb=>?_⟩
  · simpa only [compose_germ,AlgHom.comp_apply,hD,he] using hγ (g b)
  change (γ j).point z ((IsScalarTower.toAlgHom ℂ A C) (f.rangeRestrict b))=0
  rw [show f.rangeRestrict b=0 from Subtype.ext hb,map_zero,map_zero]

theorem affine {r n : ℕ} {u : Fin n→R} {Y : Fin n→Sq R r} (h : Test u Y) :
    Nearby.Regular (connection (BoundaryLattice.pull u Y f)) := by
  obtain ⟨_,γ,hγ,_⟩ := approximation f
  obtain ⟨k,hk⟩ := (Converges.test (Converges.pull u Y hγ)).exists
  exact hk.mpr (algebraic_regular h (γ k))

end d4image

/-!
## Regularity along arbitrary meromorphic curves through an affine chart
-/

section d4arbitrary

open Variation.SmoothBase RelativeBetti.DiscMonodromy
open scoped Classical CurveTest CurveTest.DiscGerm AffineRings Topology
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (Q : Equations R n)
  {u : Fin n → R} {d : Fin n → Derivation ℂ R R} (hc : Variation.Coordinates u d)
  (A : RelativeBetti.DiscMonodromy.Germ R)
variable {r : ℕ} {w : Fin r→R} {s : ℕ} {Y : Fin r→Sq R s}

def equation (u : Fin n→R) (Y : Fin n→Sq R s) (z : ℂ) : Sq ℂ s :=
  fun i j=>∑k,(z*deriv (fun x=>A.point x (u k)) z)*A.point z (Y k i j)

theorem represents (u : Fin n→R) (Y : Fin n→Sq R s) :
    Matches (BoundaryLattice.pull u Y A.germ) (equation A u Y) := by
  intro i j
  simp only [RingHom.id_apply,BoundaryLattice.pull,equation]
  refine Rep.sum Finset.univ fun a _ => ?_
  exact (A.germ_rep (u a)).logarithmic.mul (A.germ_rep (Y a i j))

theorem solutions (u : Fin n→R) (Y : Fin n→Sq R s) :
    ∀ᶠ c in atBot, Nonempty (Disc.LogSolution (equation A u Y) c) :=
  (CurveTest.small (represents A u Y).analytic).mono fun _ h=>Disc.solution_on h

theorem logarithmic [Algebra.FiniteType ℂ R] (h : Test w Y) {c : ℝ} (F : Disc.LogSolution (equation A w Y) c) :
    BoundaryDisc.Controlled F ∧ Exponential.QuasiUnipotent F.M :=
  controlled F (represents A w Y) (affine A.germ h)

theorem unramified [Algebra.FiniteType ℂ R] (h : Test w Y) {c : ℝ} (F : Disc.LogSolution (equation A w Y) c)
    {S : Set ℚ} (hs : Representatives S) : Nonempty (BoundaryLattice.Chart F S) :=
  (exists_iff hs).mpr (logarithmic A h F)

theorem unipotent [Algebra.FiniteType ℂ R] (h : Test w Y) {c : ℝ} (F : Disc.LogSolution (equation A w Y) c)
    {k : ℕ} (hk : 0<k) (hm : IsNilpotent (F.M^k-1)) : Nonempty (BoundaryLattice.Chart (BoundaryDisc.ramify F hk) {0}) :=
  zero_chart ((logarithmic A h F).1.ramify hk) hm

end d4arbitrary

/-!
## Disc regularity from algebraic curve tests by a finite jet calculation
-/

section d4cert

open SharpPeriods.Lattice
open scoped Classical CurveTest CurveTest.DiscGerm
abbrev Point (R : Type) [CommRing R] [Algebra ℂ R] := RelativeBetti.DiscMonodromy.Germ R

structure Claims : Prop where
  hull : ∀{r} (A:Sq K r), Nearby.Regular (connection A) → ∃q : List ℚ, q.length=r ∧
    (connection A).Tame (BoundaryRegular.hull A) q ∧ BoundaryRegular.hull A=initial A q
  jets : ∀{m r} (A B:Sq K r),Bound m A → Contact (m*r+1) A B →
    (Nearby.Regular (connection A) ↔ Nearby.Regular (connection B)) ∧
    (Nearby.Regular (connection A) → BoundaryRegular.hull A=BoundaryRegular.hull B ∧
      ∀x∈BoundaryRegular.hull A,(connection B).op x-(connection A).op x ∈ lower (BoundaryRegular.hull A) X)
  residual : ∀{r} (A:Sq K r) (B:ℕ→Sq K r) (P:Submodule O (Row K r)) (S:Set ℚ),
    (∀i j,Converges (fun k=>B k i j) (A i j)) → Normal (connection A) S P →
    ∀ᶠ k in atTop,Normal (connection (B k)) S P ∧ ∀x∈P,(connection (B k)).op x-(connection A).op x∈lower P X
  approximation : ∀{R:Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (f:R →ₐ[ℂ] K),
    ∃ (c : ℕ→ℝ) (γ : ∀j,Arc R (c j)),(∀ b,Converges (fun j=>(γ j).germ b) (f b)) ∧
      ∀j z b,f b=0 → (γ j).point z b=0
  field : ∀{R:Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] {m r}
    {w:Fin m→R} {Y:Fin m→Sq R r},Test w Y → ∀f:R →ₐ[ℂ] K, Nearby.Regular (connection (BoundaryLattice.pull w Y f))
  curves : ∀{R:Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] {m r}
    {w:Fin m→R} {Y:Fin m→Sq R r},Test w Y → ∀A:Point R,
    (∀ᶠ c in atBot,Nonempty (Disc.LogSolution (equation A w Y) c)) ∧
    ∀c (F:Disc.LogSolution (equation A w Y) c), Exponential.QuasiUnipotent F.M ∧
    (∀S,Representatives S → Nonempty (Chart F S)) ∧
    ∀k (hk:0<k),IsNilpotent (F.M^k-1) → Nonempty (Chart (BoundaryDisc.ramify F hk) {0})

theorem verified : Claims where
  hull _ := determined
  jets _ _ := finite_jet
  residual _ _ _ _ := Converges.normal
  approximation f := BoundaryRegular.approximation f
  field h f := affine f h
  curves h A := ⟨solutions A _ _,fun _ F=>⟨(logarithmic A h F).2,
    fun _=>unramified A h F,fun _=>unipotent A h F⟩⟩

end d4cert

end
end SharpPeriods.BoundaryRegular
