module

public import PeriodAlgebraicBundleClosed.Density

@[expose] public section

/-! # Density of the annihilator of a class with vanishing periods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClosed
open AlgebraicBundleCoherent AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
open scoped AffineRings
attribute [local instance] AlgebraicBundleOrdinary.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n k : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k)
attribute [local instance] AlgebraicBundleOrigin.smooth_away
variable (s : Piecewise P)

def ann (w : P.H k) : Ideal K where
  carrier := {a | a • w=0}
  zero_mem' := zero_smul _ _
  add_mem' ha hb := by rw [Set.mem_ofPred_eq,add_smul,ha,hb,add_zero]
  smul_mem' a b he := by rw [Set.mem_ofPred_eq,smul_eq_mul,mul_smul,he,smul_zero]
omit [Algebra.Smooth ℂ K] [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] in
theorem ann_scale (w : P.H k) (b : K) : ann P w ≤ ann P (b • w) := by
  intro a ha
  change a • b • w=0
  rw [smul_comm,show a • w=0 from ha,smul_zero]
omit [Algebra.Smooth ℂ K] [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] in
theorem ann_one (w : P.H k) (a : 1∈ann P w) : w=0 := (one_smul _ w).symm.trans a
variable (w : P.H k) (hw : map P h D V w=0)
include hw
theorem vanishes (a : K) : atOpen P D V a ((xmap (Away a) P h).induced k w)=0 := by
  rw [atOpen,change,hw];exact funext fun _ => map_zero _
include s
theorem ann_domain [IsDomain K] : ∃a∈ann P w,a≠0 := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  obtain ⟨a,ha,he⟩ := generic P h D V s
  have e := he.1 ((vanishes P h D V w hw a).trans (map_zero _).symm)
  obtain ⟨d,hd⟩ := kill (degree (Away a) P h a s k) w e
  exact ⟨_,hd,pow_ne_zero _ ha⟩
theorem ann_dense : DenseSupport (ann P w) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  intro a ha
  obtain ⟨b,hb,hu⟩ := AlgebraicBundleOrigin.principal_domain D ha
  have := hb
  let L := Away b
  let f := xmap L P h
  obtain ⟨c,hc,hc'⟩ := ann_domain (extend L P) (fun _=>rfl) (old D b) (pulled V L)
    (persists L P h s) _ (vanishes P h D V w hw b)
  obtain ⟨j,d,hd⟩ := IsLocalization.Away.surj b c
  have hn : localize b d ≠ 0 := by
    change algebraMap K L d ≠ 0
    rw [← hd]
    exact mul_ne_zero hc' (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S:=L) b).ne_zero)
  have he : f.induced k (d • w)=0 := by
    rw [map_smulₛₗ]
    change algebraMap K L d • f.induced k w=0
    rw [← hd,mul_comm,mul_smul,show c • f.induced k w=0 from hc,smul_zero]
  obtain ⟨l,hl⟩ := kill (degree L P h b s k) (d • w) he
  refine ⟨d*b^l,?_,?_⟩
  · change (d*b^l) • w=0
    rw [mul_comm,mul_smul];exact hl
  rw [← mul_assoc]
  exact Model.persists (by rw [map_mul];exact mul_ne_zero hu hn) l

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## A differential criterion for injectivity -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClosed
open AlgebraicBundleCoherent AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
open scoped AffineRings
attribute [local instance] AlgebraicBundleOrdinary.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n k : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k)
attribute [local instance] AlgebraicBundleOrigin.smooth_away
variable (s : Piecewise P)

include s in
theorem faithful (hc : ∀w:P.H k,map P h D V w=0 → ∀g∈ann P w,∀i,
    ∃m : ℕ,(D.component i g)^m∈ann P w) : Injective (map P h D V) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
  by_contra hn
  let T := fun I : Ideal K => ∃v:P.H k,v≠0 ∧ map P h D V v=0 ∧ I=ann P v
  obtain ⟨I,⟨v,hv,he,rfl⟩,hm⟩ := exists_maximal_of_wellFoundedGT T ⟨_,w,hn,hw,rfl⟩
  have mul (a b : K) (hb : b∉ann P v) (hab : a*b∈ann P v) : a∈ann P v := by
    have m : T (ann P (b • v)) := ⟨_,hb,by rw [map_smul,he,smul_zero],rfl⟩
    apply hm m (ann_scale P v b)
    exact (mul_smul a b v).symm.trans hab
  have hs : Stable D (ann P v) := by
    intro i g hg
    let a := D.component i g
    by_contra! hb
    obtain ⟨m,hg⟩ := hc v he g hg i
    have t : ∀j:ℕ,a^j∈ann P v → False := by
      intro j
      induction j with
      | zero => rw [pow_zero];exact fun e => hv (ann_one P v e)
      | succ j ih => rw [pow_succ];exact fun e => ih (mul _ _ hb e)
    exact t m hg
  exact hv (ann_one P v ((Ideal.eq_top_iff_one _).mp (simple D _ (ann_dense P h D V s v he) hs)))

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## Eliminating the kernel by specialization in lower degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClosed
open AlgebraicBundleCoherent AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
open scoped AffineRings
attribute [local instance] AlgebraicBundleOrdinary.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n k : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k)
attribute [local instance] AlgebraicBundleOrigin.smooth_away
variable (s : Piecewise P)

open AlgebraicBundleCut (cut)
open AlgebraicBundleFaithful (Models)
include D s in
theorem coho_onto (a : K) [Algebra.Smooth ℂ (cut a)] {q : ℕ}
    (B : Coframe.Coordinates ℂ (cut a) (Fin q))
    (e : Injective (map (extend (cut a) P) (fun _=>rfl) B (pulled V (cut a)))) :
    Surjective ((xmap (cut a) P h).induced k) := by
  intro x
  choose w hw using fun i => SpecializationEtale.project_surjective (k:=ℂ) a
    (map (extend (cut a) P) (fun _=>rfl) B (pulled V (cut a)) x i)
  obtain ⟨u,hu⟩ := surjective P h D V s w
  refine ⟨u,e ?_⟩
  rw [change,hu]
  exact funext hw

def Valid (k : ℕ) :=
  ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k), Piecewise P → Models (rings A) k → Injective (map P h D V)
variable (g : Models (rings A) k) (ih : ∀j,j<k → Valid j)
include s h g ih in
theorem unit (a : K) (i : Fin n) (hi : IsUnit (D.component i a)) (w : P.H k) (hw : a • w=0) : w=0 := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  obtain ⟨ha,hc,⟨B⟩⟩ := AlgebraicBundleFaithful.Face.good D i a hi
  have := hc
  apply (slice P h ha).torsion k _ w hw
  intro j hj
  obtain ⟨W⟩ := g j hj
  exact coho_onto P h D W s a B (ih j hj (extend (cut a) P) (fun _=>rfl) B (pulled W _)
    (persists _ P h s) (AlgebraicBundleFaithful.pull_models (rings A) _ (AlgebraicBundleFaithful.earlier _ g hj.le)))
include s g ih in
theorem step : Injective (map P h D V) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  apply faithful P h D V s
  intro w _ a ha i
  let b := D.component i a
  let L := Away b
  let T := extend L P
  let f := xmap L P h
  have u : IsUnit ((old D b).component i (localize b a)) := by
    rw [related D b i]
    exact IsLocalization.Away.algebraMap_isUnit b
  have hz : localize b a • f.induced k w = 0 :=
    ((map_smulₛₗ (f.induced k) a w).symm.trans (congrArg _ ha)).trans (map_zero _)
  have t := unit T (fun _=>rfl) (old D b) (persists L P h s) (AlgebraicBundleFaithful.pull_models (rings A) L g)
    ih _ _ u _ hz
  exact kill (degree L P h b s k) w t
theorem valid (k : ℕ) : Valid k := by
  induction k using Nat.strongRecOn with
  | ind k ih => exact fun P h D V s g => step P h D V s g ih
include s g in
theorem bijective : Bijective (map P h D V) := ⟨valid k P h D V s g,surjective P h D V s⟩

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## Isomorphism with any regular realization on an entire chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClosed
open AlgebraicBundleCoherent AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
open scoped AffineRings
attribute [local instance] AlgebraicBundleOrdinary.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n k : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k)
attribute [local instance] AlgebraicBundleOrigin.smooth_away
variable (s : Piecewise P)

open AlgebraicBundleFaithful (LocalModels)
include s in
theorem comparison (g : LocalModels (rings A) k) : Bijective (map P h D V) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun w hw => ?_),surjective P h D V s⟩
  by_contra hn
  have hi : ann P w≠⊤ := fun e => hn (ann_one P w ((Ideal.eq_top_iff_one _).mp e))
  obtain ⟨I,hI,he⟩ := (ann P w).exists_le_maximal hi
  obtain ⟨a,ha,hv⟩ := g I hI
  have hf := (bijective (extend (Away a) P) (fun _=>rfl) (old D a) (pulled V (Away a)) (persists _ P h s) hv).1
  obtain ⟨d,hd⟩ := kill (degree (Away a) P h a s k) w
    (hf ((vanishes P h D V w hw a).trans (map_zero _).symm))
  exact ha (hI.isPrime.mem_of_pow_mem d (he hd))

open AlgebraicBundleApproach
def Claims : Prop :=
  ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n k : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (_D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k), Piecewise P → LocalModels (rings A) k →
    ∃!e : P.H k ≃ₗ[K] (Fin V.size→K),
      (∀w,Represents (rings A) V.E V.H.row (read P h k w) (e w)) ∧
      ∀d w,V.flat.apply d (e w)=e ((FormalConnection.connection P k).apply d w)
theorem verified : Claims := by
  intro K _ _ _ m n k A _ _ P h D V s g
  let e := LinearEquiv.ofBijective (map P h D V) (comparison P h D V s g)
  refine ⟨e,⟨fun w => V.represents D _,fun d w => intertwines P h D V w d⟩,fun f hf => ?_⟩
  apply LinearEquiv.ext
  intro w;funext i
  apply RationalSections.coordinate_ext (AffineArithmetic.coordinates D)
  intro x
  exact ((criterion (rings A) V.E V.H.row _ _).mp (hf.1 w) x i).symm.trans (V.coord D _ x i).symm

end SharpPeriods.AlgebraicBundleClosed
