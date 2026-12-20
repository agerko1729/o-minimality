module

public import PeriodAlgebraicBundleRestrictionBasis
public import PeriodAlgebraicBundleCovariant

@[expose] public section

/-! # Evaluating intrinsic classes in a regular realization -/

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
abbrev projection : P.H k →ₗ[K] (rings A).H k :=
  (AlgebraicBundleOrdinary.map A h k).comp (P.π.induced k)
def evaluate : (rings A).H k →ₗ[K] (Fin V.size → K) where
  toFun := V.map D
  map_add' := (V.map D).map_add
  map_smul' := V.scale_apply D
def map : P.H k →ₗ[K] (Fin V.size → K) := (evaluate D V).comp (projection P h)
theorem value (w : P.H k) : map P h D V w=V.map D (read P h k w) := rfl
theorem derivative (w : P.H k) (i : Fin n) :
    V.flat.apply (D.component i) (map P h D V w) =
      map P h D V ((FormalConnection.connection P k).apply (D.component i) w) :=
  AlgebraicBundleHorizontal.derivative V D (AlgebraicBundleWitness.intrinsic D A h P w) i

variable (L : Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Algebra.Smooth ℂ L] {d : ℕ} (B : Coframe.Coordinates ℂ L (Fin d))
abbrev pulled : Model (rings (terms L A)) k := V.tensor L
theorem change (w : P.H k) :
    map (extend L P) (fun _=>rfl) B (pulled V L) ((xmap L P h).induced k w) =
      (algebraMap K L) ∘ map P h D V w := by
  rw [value,AlgebraicBundleEnvelope.agrees,value]
  exact V.change D L B _

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## Changing between the algebraic basis and the Betti rows -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClosed

open AlgebraicBundleCut
variable {K : Type} [CommRing K] {r q : ℕ}
def span (v : Fin r → Fin q → K) : (Fin r → K) →ₗ[K] Fin q → K where
  toFun b := ∑i,b i • v i
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul,Finset.smul_sum]
theorem at' (v : Fin r → Fin q → K) (b : Fin r→K) (i : Fin q) : span v b i = ∑j,b j*v j i := by
  change (∑j,b j • v j) i=_
  rw [Finset.sum_apply];rfl
theorem single (v : Fin r → Fin q → K) (j : Fin r) : span v (Pi.single j 1)=v j := by
  change ∑i,Pi.single j 1 i • v i = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ e; simp [e]
  simp
theorem equal (f : (Fin r → K) →ₗ[K] Fin q → K) : span (fun j => f (Pi.single j 1))=f := by
  apply (Pi.basisFun K (Fin r)).ext
  intro i
  rw [Pi.basisFun_apply,single]
theorem reach (v : Fin r → Fin q → ℂ) (h : Bijective (fun w : Fin q→ℂ => fun i => ∑j,v i j*w j)) :
    Bijective (span v) := by
  let z := dotProductEquiv ℂ (Fin r)
  let d := dotProductEquiv ℂ (Fin q)
  let f := (span v).dualMap
  have e : ⇑f ∘ ⇑d = ⇑z ∘ (fun w : Fin q→ℂ => fun i => ∑j,v i j*w j) := by
    funext x
    apply (Pi.basisFun ℂ (Fin r)).ext
    intro i
    rw [Pi.basisFun_apply]
    change dotProduct x (span v (Pi.single i 1)) = dotProduct _ (Pi.single i 1)
    rw [single,dotProduct_single,mul_one,dotProduct_comm];rfl
  apply LinearMap.dualMap_bijective_iff.mp
  have he : Bijective (f ∘ d) := e.symm ▸ z.bijective.comp h
  exact ⟨fun x y a => by
    obtain ⟨x,rfl⟩ := d.surjective x
    obtain ⟨y,rfl⟩ := d.surjective y
    exact congrArg d (he.1 a),fun y => by
    obtain ⟨x,hx⟩ := he.2 y;exact ⟨d x,hx⟩⟩

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## A frame evaluated in a regular flat algebraic model -/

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
theorem intertwines (w : P.H k) (d : Derivation ℂ K K) :
    V.flat.apply d (map P h D V w) = map P h D V ((FormalConnection.connection P k).apply d w) := by
  rw [AlgebraicBundleCovariant.expand D _ d,AlgebraicBundleCovariant.expand D _ d,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,derivative]
theorem split : AlgebraicBundleCovariant.Stable.Split (map P h D V) := by
  refine AlgebraicBundleCovariant.Stable.split V.flat D _ fun d x hx => ?_
  obtain ⟨w,rfl⟩ := hx
  exact ⟨_,(intertwines P h D V w d).symm⟩
variable {r : ℕ} (v : Fin r → P.H k)
def matrix := (map P h D V) ∘ v
theorem build (b : Fin r → K) :
    map P h D V (∑j,b j • v j)=span (matrix P h D V v) b := by rw [map_sum];simp only [map_smul];rfl
open AlgebraicBundleCompleted (Free Basis)
theorem frames (s : Piecewise P) (w : Free P.ambient) (e : Basis P.ambient k v) (x : Pt K) :
    Bijective (span (fun j => x ∘ matrix P h D V v j)) := by
  obtain ⟨t⟩ := AlgebraicBundleRestrictionBasis.restrict_ P h x k v s D w e
  let q := AlgebraicBundleRestrictionBasis.row P h x k v V.E
  let b := V.H.row x
  apply reach
  have he : (fun y : Fin V.size→ℂ => fun j => ∑i,(x ∘ matrix P h D V v j) i*y i)=q ∘ b.symm := by
    funext y j
    obtain ⟨z,rfl⟩ := b.surjective y
    rw [Function.comp_apply,b.symm_apply_apply]
    exact V.represents D (read P h k (v j)) x z
  rw [he]
  exact (t.bijective V.E).comp b.symm.bijective

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## Full comparison wherever the completed cohomology is free -/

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
attribute [local instance] AlgebraicBundleBase.baseModule
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n k : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (D : Coframe.Coordinates ℂ K (Fin n))
    (V : Model (rings A) k)
open AlgebraicBundleCompleted (Free Basis)
variable {r q : ℕ} (v : Fin r → P.H k)
omit [Algebra.Smooth ℂ K] in
theorem base_eq (M : Fin r→Fin q→K) (x : Pt K) (b : Fin r→K) :
    x ∘ span M b=span (fun j => x ∘ M j) (x ∘ b) := by
  funext i
  simp only [Function.comp_apply,at',map_sum,map_mul]
theorem free (s : Piecewise P) (w : Free P.ambient) (e : Basis P.ambient k v) :
    Bijective (map P h D V) := by
  let M := matrix P h D V v
  have hc := AffineArithmetic.coordinates D
  have hx (x : Pt K) := frames P h D V v s w e x
  constructor
  · intro a b he
    obtain ⟨u,rfl⟩ := e.2 a
    obtain ⟨z,rfl⟩ := e.2 b
    change map P h D V (∑i,u i • v i)=map P h D V (∑i,z i • v i) at he
    rw [build,build] at he
    have t : u=z := by
      funext i
      apply RationalSections.coordinate_ext hc
      intro x
      have h' := congrArg (fun a : Fin V.size→K => x ∘ a) he
      rw [base_eq,base_eq] at h'
      exact congrFun ((hx x).1 h') i
    rw [t]
  obtain ⟨_,_,_,G,hG,_⟩ := split P h D V
  let N := (map P h D V).comp G
  let p := fun i => N (Pi.single i 1)
  have hn : span p=N := equal N
  have hr (a : Fin r→K) : N (span M a)=span M a := by rw [← build];exact hG _
  intro b
  refine ⟨G b,?_⟩
  change N b = b
  funext i
  apply RationalSections.coordinate_ext hc
  intro x
  obtain ⟨a,ha⟩ := (hx x).2 (x ∘ b)
  let c := algebraMap ℂ K ∘ a
  have h' : x ∘ span M c=x ∘ b := by
    rw [base_eq,show x ∘ c=a from funext fun j => x.commutes (a j)];exact ha
  have e' : x ∘ N (span M c) = x ∘ N b := by
    rw [← hn,base_eq p,base_eq p,h']
  rw [hr,h'] at e'
  exact congrFun e'.symm i

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## Clearing denominators in a homogeneous class -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClosed

open AlgebraicBundleCompleted AlgebraicBundleEnvelope AlgebraicPairs
attribute [local instance] AlgebraicBundleCompleted.scalars
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {m : ℕ} {A : Covering m K} {B : Covering m L}
    {a : K} {u : RelativeBase.Arrow (AlgebraicBundleCut.Open.base L) A B} {k : ℕ}
    (e : Localized L a u k)
include e
theorem kill (w : H A k) (he : u.induced k w=0) : ∃ j,a^j • w=0 := e.kill w he
theorem lift (w : H B k) : ∃ j v,u.induced k v=algebraMap K L (a^j) • w := e.lift w

end SharpPeriods.AlgebraicBundleClosed


end

/-! ## Clearing denominators in the realized image -/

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

abbrev atOpen (a : K) :=
  map (extend (Away a) P) (fun _=>rfl) (old D a) (pulled V (Away a))
include s h in
theorem generic [IsDomain K] : ∃a : K,a≠0 ∧ Bijective (atOpen P D V a) := by
  obtain ⟨a,r,v,ha,hv⟩ := AlgebraicBundleRestrictionBasis.generic P h k D s
  obtain ⟨hw,hb⟩ := hv _ dvd_rfl
  exact ⟨a,ha,free _ _ _ _ _ (persists (Away a) P h s) hw hb⟩
include s in
theorem power (a : K) (ha : Surjective (atOpen P D V a)) (u : Fin V.size→K) :
    ∃d : ℕ,a^d • u ∈ (map P h D V).range := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  let W := atOpen P D V a
  let f := xmap (Away a) P h
  let p := localize a
  obtain ⟨w,hw⟩ := ha (p ∘ u)
  obtain ⟨l,v,hv⟩ := lift (degree (Away a) P h a s k) w
  change f.induced k v=p (a^l) • w at hv
  have hc : p ∘ map P h D V v = p ∘ (a^l • u) := by
    have he : W (f.induced k v)= p ∘ map P h D V v := change P h D V (Away a) (old D a) v
    rw [← he,hv,map_smul,show W w=p ∘ u from hw]
    exact funext fun i => (map_mul p _ _).symm
  obtain ⟨j,hj⟩ := Model.clear a _ _ hc
  exact ⟨j+l,by rw [pow_add,mul_smul,← hj];exact (map P h D V).range.smul_mem _ ⟨v,rfl⟩⟩

include s in
theorem surjects (t : ∀a:K,a≠0 → ∃b:K,localize b a≠0 ∧ Surjective (atOpen P D V b)) :
    Surjective (map P h D V) := by
  obtain ⟨_,_,_,G,hG,_⟩ := split P h D V
  let N := (map P h D V).comp G
  intro v
  refine ⟨G v,funext fun i => ?_⟩
  change N v i=v i
  by_contra! ha
  let a := N v i-v i
  obtain ⟨b,hb,he⟩ := t a (sub_ne_zero.mpr ha)
  obtain ⟨j,w,hw⟩ := power P h D V s b he v
  have eq : b^j • N v = b^j • v := by rw [← map_smul,← hw];exact hG w
  apply Model.persists hb j
  rw [mul_comm,show a=N v i-v i from rfl,mul_sub,sub_eq_zero]
  exact congrFun eq i
include s in
theorem domain [IsDomain K] : Surjective (map P h D V) := by
  obtain ⟨b,hb,he⟩ := generic P h D V s
  exact surjects P h D V s fun a ha => ⟨b,fun e=>ha (Model.embeds hb (e.trans (map_zero _).symm)),he.2⟩
include s in
theorem surjective : Surjective (map P h D V) := by
  apply surjects P h D V s
  intro a ha
  obtain ⟨b,hb,he⟩ := AlgebraicBundleOrigin.principal_domain D ha
  have := hb
  exact ⟨b,he,domain _ _ _ _ (persists (Away b) P h s)⟩

end SharpPeriods.AlgebraicBundleClosed
