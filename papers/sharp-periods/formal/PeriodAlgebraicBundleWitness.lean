module

public import PeriodAlgebraicBundleWitness.Kernel

@[expose] public section

/-! # Naturality of completed de Rham witnesses under restriction of the ambient algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open FormalConnection
variable (A : AlgebraicPairs.Covering m K)
namespace Absolute
open RelativeBase
variable {A} {B : AlgebraicPairs.Covering m K} (f : Embeddings.Hom A B)
abbrev restrict := scalarRestrict (ground K) f
theorem project (y : (FormalConnection.absolute A).cochains.Cochain) :
    (quotient B).total ((restrict f).total y)=f.total ((quotient A).total y) := by
  rw [← Arrow.fixed_total y (restrict f),← Arrow.compose_total,← Arrow.fixed_total _ f,← Arrow.compose_total]
  exact Arrow.congr_total _ _ (fun _ => rfl) y
theorem insert_map {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (p : R →ₐ[ℂ] S) {I : Ideal R} {J : Ideal S} (h : I ≤ J.comap p) (a : R) (j : ℕ) (v : Completed ℂ I j) :
    transfer p h (j+1) (insertD ℂ I a j v)=insertD ℂ J (p a) j (transfer p h j v) := by
  apply Adic.ext
  intro l
  let q := Adic.lifts I l v
  refine ⟨_,pull_lift p h (insert_reads a q),?_⟩
  rw [AlgebraicBundleRelative.wedge_natural]
  exact insert_reads _ (pull_lift p h q)
theorem prepend_map (b : K) (y : (FormalConnection.absolute A).cochains.Cochain) :
    (restrict f).total (prepend A b y)=prepend B b ((restrict f).total y) := by
  funext j i
  cases j with
  | zero => rw [Embeddings.Hom.total_apply,prepend,map_zero];rfl
  | succ j =>
    rw [Embeddings.Hom.total_apply,prepend,prepend,map_smul,Embeddings.Hom.total_apply]
    have e := insert_map ((restrict f).map i) ((restrict f).along i) (coefficient A b i) j (y j i)
    rw [show (restrict f).map i (coefficient A b i)=coefficient B b i from (f.map i).commutes b] at e
    exact congrArg (Hartshorne.Algebras.twist ℂ i • ·) e
variable {k : ℕ}
theorem reads {y x} (h : Reads A k y x) : Reads B k ((restrict f).total y) (f.induced k x) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨f.cycles k v,by rw [project,hv];rfl,(f.induced_class k v).symm⟩
theorem along {x : A.cochains.Cohomology k} {z} (h : Witness D A x z) :
    Witness D B (f.induced k x) (fun i => f.induced k (z i)) := by
  obtain ⟨y,w,he,hx,hz⟩ := h
  refine ⟨(restrict f).total y,fun i => (restrict f).total (w i),?_,reads f hx,fun i => reads f (hz i)⟩
  rw [← (restrict f).total_D,he,map_sum]
  exact Finset.sum_congr rfl fun i _ => prepend_map f _ _
end Absolute
end SharpPeriods.AlgebraicBundleWitness


end

/-! ## Relative Kähler witnesses without a smoothness hypothesis -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleRelative
open AlgebraicBundleTruncation.Diagram (reduction)
variable {G : Diagram.Shape} (S : Rings K G) {k : ℕ}
def exterior (i : Fin n) (v : S.absolute.E) : S.absolute.E :=
  fun j => G.sign j • ω (S.R j) D i (v j)
def Reads (y : S.absolute.E) (z : S.H k) :=
  ∃x:S.rel.Z,(reduction S).f y=x.val ∧ S.rel.cls x=z.val
def Witness (x : S.H k) (z : Fin n → S.H k) :=
  ∃ (y : S.absolute.E) (w : Fin n → S.absolute.E),
    S.absolute.d y=∑j,exterior D S j (w j) ∧ Reads S y x ∧ ∀i,Reads S (w i) (z i)
variable (h : S.Sub D) {x : S.H k} {z : Fin n → S.H k}
theorem derivative (e : Witness D S x z) (i : Fin n) : ((S.respects D h).operators k).d i x=z i := by
  let F := S.family D h
  let B := F.O
  obtain ⟨y,w,hy,⟨v,hv,hx⟩,hz⟩ := e
  obtain ⟨u,hu,he⟩ := hz i
  have c : B.Witness y w := by unfold Sequence.Witness;rw [B.sum_eq];exact hy
  have q : B.cls c=x.val := (congrArg S.rel.cls (Subtype.ext hv)).trans hx
  have p : B.next c i=(z i).val := (congrArg S.rel.cls (Subtype.ext hu)).trans he
  apply Subtype.ext
  change B.op i x.val=(z i).val
  rw [← q,B.apply,p]
end SharpPeriods.AlgebraicBundleWitness


end

/-! ## Passing the absolute witnesses to the ordinary rings of the intersections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open FormalConnection
variable (A : AlgebraicPairs.Covering m K)
namespace Absolute
attribute [local instance] algebra tower
open AlgebraicBundleTruncation.Diagram (reduction node)
open AlgebraicBundleRelative (forget)
variable (ha : Plain A) {k : ℕ}
abbrev abs := FormalConnection.absolute A
abbrev alg (i : Cech.Index m) : Algebra ℂ ((abs A).ring i) := (abs A).alg i
theorem scalars (i : Cech.Index m) : IsScalarTower ℂ ℂ ((abs A).ring i) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] alg scalars
def realize (v : (abs A).cochains.Cochain) : (rings A).absolute.E := ordinary (abs A) v
include ha in
theorem differential (v : (abs A).cochains.Cochain) :
    realize A ((abs A).cochains.D v)=(rings A).absolute.d (realize A v) := by
  rw [Hartshorne.Algebras.D_eq]
  exact chain (abs A) ha v
include ha in
theorem projects (v : (abs A).cochains.Cochain) :
    (reduction (rings A)).f (realize A v)=ordinary A ((quotient A).total v) := by
  funext i j
  rw [node]
  change forget K (A.ring i) j _=_
  have e := ((quotient A).atNode i).lifts ((quotient A).along i) (first (abs A) v j i)
  exact (pull A j i _).symm.trans (unique_lift (ha i) e (first A _ j i))
include ha in
theorem inserts (i : Fin n) (v : (abs A).cochains.Cochain) :
    realize A (prepend A (D.x i) v)=exterior D (rings A) i (realize A v) := by
  funext l j
  cases j with
  | zero =>
    change ordinary (abs A) _ l 0=(Cech.shape m).sign l • (0 : Omega ℂ (A.ring l) 0)
    rw [smul_zero]
    exact AlgebraicBundleCech.zero (abs A) ha _ 0 l rfl
  | succ j =>
    have u := (insert_reads (coefficient A (D.x i) l) (first (abs A) v j l)).smul
      (algebraMap ℂ ((abs A).ring l) ((Cech.shape m).sign l))
    rw [algebraMap_smul,algebraMap_smul] at u
    exact unique_lift (N:=Omega ℂ (A.ring l) (j+1)) (ha l) (first (abs A) _ (j+1) l) u
include ha in
theorem sum (w : Fin n→(abs A).cochains.Cochain) : realize A (∑i,w i)=∑i,realize A (w i) := by
  funext i j
  rw [Finset.sum_apply,Finset.sum_apply]
  have e := first (abs A) (∑l,w l) j i
  rw [Finset.sum_apply,Finset.sum_apply] at e
  exact unique_lift (N:=Omega ℂ (A.ring i) j) (ha i) e (Adic.Lifts.sum (fun l _ => first (abs A) (w l) j i))
theorem real {y x} (h : Reads A k y x) : AlgebraicBundleWitness.Reads (rings A) (realize A y) (relative A ha x) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨cocycle A ha u,by rw [projects A ha,hu];rfl,congrArg Subtype.val (class_eq A ha u).symm⟩
theorem actual {x : A.cochains.Cohomology k} {z} (h : Witness D A x z) :
    AlgebraicBundleWitness.Witness D (rings A) (relative A ha x) (fun i => relative A ha (z i)) := by
  obtain ⟨y,w,he,hx,hz⟩ := h
  refine ⟨realize A y,fun i => realize A (w i),?_,real A ha hx,fun i => real A ha (hz i)⟩
  rw [← differential A ha,he,sum A ha]
  exact Finset.sum_congr rfl fun i _ => inserts D A ha i _
end Absolute
end SharpPeriods.AlgebraicBundleWitness


end

/-! ## A witness for the Gauss–Manin derivative of any intrinsic class -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open FormalConnection
variable (A : AlgebraicPairs.Covering m K)
variable [alg : ∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (ha : Plain A) {k : ℕ}
theorem descend {x : A.cochains.Cohomology k} {z} (h : Absolute.Witness D A x z) :
    Witness D (rings A) (relative A ha x) (fun i => relative A ha (z i)) := by
  have he : alg = Absolute.algebra A := funext fun i =>
    Algebra.algebra_ext _ _ fun c => IsScalarTower.algebraMap_apply ℂ K (A.ring i) c
  subst alg
  exact Absolute.actual D A ha h
variable [Algebra.Smooth ℂ K] (P : Embeddings.Generators A)
abbrev restrict (v : P.H k) := relative A ha (P.π.induced k v)
theorem intrinsic (v : P.H k) :
    Witness D (rings A) (restrict A ha P v) (fun i => restrict A ha P ((connection P k).apply (D.component i) v)) :=
  descend D A ha (Absolute.along D P.π (Absolute.formal D A P v))
def Claims : Prop :=
  ∀(K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] (n : ℕ) (D : Coframe.Coordinates ℂ K (Fin n))
    (m : ℕ) (A : AlgebraicPairs.Covering m K) [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (h : Plain A) (P : Embeddings.Generators A) (k : ℕ) (v : P.H k),
    Witness D (rings A) (restrict A h P v) (fun i => restrict A h P ((connection P k).apply (D.component i) v))
theorem verified : Claims := fun _ _ _ _ _ D _ A _ _ h P _ v => intrinsic D A h P v
end SharpPeriods.AlgebraicBundleWitness
