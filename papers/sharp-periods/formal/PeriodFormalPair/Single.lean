module

public import PeriodFormalComparison.Pair
public import PeriodFormalPair.Intrinsic
public import PeriodLogComparison.Theorem

@[expose] public section

/-!
# Independent absolute presentations of an arbitrary pair
-/

namespace SharpPeriods.FormalPair

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## An algebraic presentation of the ordinary part of a pair
-/

section Single

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

open FormalComparison.Pair

namespace Single

variable {K : Type} [Field K] {R : Face m → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (S : Spread.Family K (Koszul.index (Fin m)) R)

def slot (a : Face m) := node ⟨0,a⟩

theorem lower {a b : Face m} (g : a ≤ b) : Le (slot a) (slot b) := (order _ _).mpr ⟨le_rfl,g⟩

theorem ordinary (a : Face m) : ¬Relative (slot a) := by
  rw [Relative,slot,slots_node,mem_zero]
  exact zero_ne_one

structure Presentation (A : Covering m K) where
  map : ∀ a, A.ring (slot a) →ₐ[K] R a
  onto : ∀ a, Function.Surjective (map a)
  kernel : ∀ a, A.ideal (slot a) = RingHom.ker (map a)
  natural : ∀ a b (g : a ≤ b), (S.map (i := a) (j := b) g).comp (map a) =
    (map b).comp (A.restrict _ _ (lower g))

abbrev Null (K : Type) [Field K] := K ⧸ (⊤ : Ideal K)

def collapse (A : Type) [CommRing A] [Algebra K A] : A →ₐ[K] Null K where
  toFun _ := 0
  map_zero' := rfl
  map_one' := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  commutes' _ := Subsingleton.elim _ _

def pointChart : Spread.Smooth K (Null K) where
  patch :=
    { m := 1
      poly := (collapse (K := K) _).toRingHom
      chart _ := 1
      unit := (show ∀ x : Null K, IsUnit x from fun x => (Subsingleton.elim 1 x) ▸ isUnit_one) _
      generates T _ _ := eq_top_iff.mpr fun x _ => (Subsingleton.elim 0 x) ▸ T.zero_mem }
  scalar _ := Subsingleton.elim _ _
  onto _ := ⟨0,Subsingleton.elim _ _⟩
  slots := Set.univ
  equations :=
    { onto := fun _ => ⟨0,Subsingleton.elim _ _⟩
      kernel := by
        refine le_antisymm ?_ (fun _ _ => Subsingleton.elim _ _)
        have h : (1 : MvPolynomial (Fin 1) K) ∈ Ideal.span ((fun _ : Fin 1 => 1) '' Set.univ) :=
          Ideal.subset_span ⟨0,Set.mem_univ _,rfl⟩
        exact le_top.trans_eq (Ideal.eq_top_of_isUnit_mem _ h isUnit_one).symm }
  logarithmic := ∅

end Single

end Single

/-!
## Extending an ordinary chart family by the empty closed part
-/

section Augment

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

open FormalComparison.Pair

namespace Single

variable {K : Type} [Field K] {R : Face m → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (S : Spread.Family K (Koszul.index (Fin m)) R)

structure Chart (K : Type) [Field K] where
  ring : Type
  [comm : CommRing ring]
  [alg : Algebra K ring]
  patch : Spread.Smooth K ring

attribute [instance] Chart.comm Chart.alg

def chart (a : Face m) : ℕ → Chart K
  | 0 => ⟨R a,S.patch a⟩
  | _+1 => ⟨Null K,pointChart⟩

abbrev rings (x : FormalComparison.Pair.Vertex m) := (chart S x.2 x.1.val).ring

def change {x y : FormalComparison.Pair.Vertex m} (g : (Filtered.relative (Fin m)).below x y) :
    rings S x →ₐ[K] rings S y := by
  obtain ⟨⟨i,hi⟩,a⟩ := x
  obtain ⟨⟨j,hj⟩,b⟩ := y
  cases j with
  | succ j => exact collapse _
  | zero =>
    cases i with
    | succ i => exact False.elim (by have h : i+1 ≤ 0 := g.1; omega)
    | zero => exact S.map (i := a) (j := b) g.2

variable (u : Coframe.Ordinary S)

include u in
theorem plain (x : FormalComparison.Pair.Vertex m) : (chart S x.2 x.1.val).patch.logarithmic = ∅ := by
  obtain ⟨i,a⟩ := x
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact u a
  · rfl

def family : Spread.Family K (Filtered.relative (Fin m)) (rings S) where
  patch x := (chart S x.2 x.1.val).patch
  map := change S
  comp {x y z} f g := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    obtain ⟨k,c⟩ := z
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · have hx : i ≤ j := f.1
      have hy : j ≤ 0 := g.1
      have he : i = 0 := by omega
      have hf : j = 0 := by omega
      subst i; subst j
      exact S.comp f.2 g.2
    · let : Subsingleton (rings S ⟨1,c⟩) := inferInstanceAs (Subsingleton (Null K))
      exact AlgHom.ext fun _ => Subsingleton.elim _ _
  preserves {i j} _ := by simp [Spread.Smooth.Preserves,plain S u i]

end Single

end Augment

/-!
## The connection on an extended family
-/

section OriginSingle

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

open FormalComparison.Pair

namespace Single

variable {K : Type} [Field K] {R : Face m → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (S : Spread.Family K (Koszul.index (Fin m)) R)

variable (u : Coframe.Ordinary S)

theorem ordinary_family : Coframe.Ordinary (family S u) := plain S u

variable {n : ℕ} {D : SharpPeriods.Lattice.Calculus K (Fin n)} (h : Spread.Commuting D)

theorem augmented (hg : Mixed.Origin (S.connection h)) : Mixed.Origin ((family S u).connection h) := by
  let p := Filtered.relative_ordered (ι := Fin m)
  refine p.family_origin (family S u) h fun i => ?_
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact hg
  let U := p.family (family S u) 1
  let G := (U.absolute h).groups
  have hz (x : G.Cohomology) : x = 0 := by
    obtain ⟨z,_,rfl⟩ := G.rep_exists x
    have he : z = 0 := by funext a t; exact @Subsingleton.elim (Null K) _ _ _
    rw [he,map_zero]
  let : Subsingleton G.Cohomology := subsingleton_of_forall_eq 0 hz
  exact Filtered.trivial (U.connection h)

variable {A : Covering m K} (P : Presentation S A)

def row (x : FormalComparison.Pair.Vertex m) : A.ring (node x) →ₐ[K] rings S x := by
  obtain ⟨⟨i,hi⟩,a⟩ := x
  cases i with
  | zero => exact P.map a
  | succ _ => exact collapse _

theorem onto (x : FormalComparison.Pair.Vertex m) : Function.Surjective (row S P x) := by
  obtain ⟨i,a⟩ := x
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact P.onto a
  · exact fun b => ⟨0,@Subsingleton.elim (Null K) _ _ b⟩

theorem kernel (x : FormalComparison.Pair.Vertex m) : (absolute A).ideal (node x) = RingHom.ker (row S P x) := by
  obtain ⟨i,a⟩ := x
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact (ite_eq_right (ordinary a)).trans (P.kernel a)
  have hr : Relative (node ⟨1,a⟩) := by simp [Relative,mem_zero]
  refine (ite_eq_left hr).trans (eq_top_iff.mpr fun t _ => ?_).symm
  exact @Subsingleton.elim (Null K) _ _ _

theorem natural {x y : FormalComparison.Pair.Vertex m} (g : (Filtered.relative (Fin m)).below x y) :
    ((family S u).map g).comp (row S P x) = (row S P y).comp (A.restrict _ _ ((order _ _).mpr g)) := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · have hi : i ≤ 0 := g.1
    have he : i = 0 := by omega
    subst i
    exact P.natural _ _ g.2
  exact AlgHom.ext fun _ => @Subsingleton.elim (Null K) _ _ _

include P in
theorem units : FormalComparison.Pair.Units (family S u) := by
  intro x g
  apply AlgHom.ext
  intro y
  obtain ⟨t,rfl⟩ := onto S P x y
  change (((family S u).map g).comp (row S P x)) t = _
  rw [natural,A.id,AlgHom.comp_id]
  rfl

end Single

end OriginSingle

/-!
## A presentation of the whole absolute diagram
-/

section Real

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

open FormalComparison.Pair

namespace Single

variable {K : Type} [Field K] {R : Face m → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (S : Spread.Family K (Koszul.index (Fin m)) R)

variable (u : Coframe.Ordinary S) {A : Covering m K} (P : Presentation S A)

abbrev target := realization (family S u) (units S u P)

theorem equivalent (L : Covering m K) (i j : Index m) (f : Le i j) (e : i=j) :
    Function.Surjective (L.restrict i j f) ∧ ∀ a, a ∈ L.ideal i ↔ L.restrict i j f a ∈ L.ideal j := by
  subst j
  rw [L.id]
  exact ⟨Function.surjective_id,fun _ => Iff.rfl⟩

theorem same (i : Index m) : Le i (node (point i)) := by rw [node_point]

def affine (i : Index m) : (absolute A).ring i →ₐ[K] (target S u P).ring i :=
  (row S P (point i)).comp (A.restrict _ _ (same i))

theorem closed (i : Index m) : Function.Surjective (affine S u P i) ∧
    (absolute A).ideal i = ((target S u P).ideal i).comap (affine S u P i) := by
  have he := equivalent (absolute A) _ _ (same i) (node_point i).symm
  refine ⟨(onto S P (point i)).comp he.1,?_⟩
  ext a
  rw [he.2 a,kernel S P]
  rfl

def quotient : Hom (absolute A) (target S u P) where
  map := affine S u P
  comm i j h := by
    change ((family S u).map (above h)).comp ((row S P (point i)).comp (A.restrict _ _ (same i))) =
      ((row S P (point j)).comp (A.restrict _ _ (same j))).comp (A.restrict i j h)
    rw [← AlgHom.comp_assoc,natural,AlgHom.comp_assoc,AlgHom.comp_assoc,A.comp,A.comp]
  along i := (closed S u P i).2.le

theorem presentation : (quotient S u P).Closed := closed S u P

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] {n : ℕ}

include u in
theorem origin (Q : Coframe.Coordinates ℂ K (Fin n)) (V : Presentation S A) (h : Mixed.Origin (S.connection Q.commuting))
    (k : ℕ) : Mixed.Origin (system Q (absolute A) k) := by
  let T := family S u
  let U := units S u V
  let B := reference T U (ordinary_family S u)
  exact (FormalComparison.quotient Q (quotient S u V) k (presentation S u V)).mpr
    (B.automatic Q (invertible T U (ordinary_family S u)) k (augmented S u Q.commuting h))

end Single

end Real

/-!
## Independent absolute presentations of an arbitrary pair
-/

section Both

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

open FormalComparison.Pair

namespace Single

variable {K : Type} [Field K] {R : Face m → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (S : Spread.Family K (Koszul.index (Fin m)) R)

variable [Algebra ℂ K] {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))
  {V : Face m → Type} [∀ i, CommRing (V i)] [∀ i, Algebra K (V i)]
  (T : Spread.Family K (Koszul.index (Fin m)) V)
  {A : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

theorem independent (u : Coframe.Ordinary S) (v : Coframe.Ordinary T)
    (P : Presentation S A) (F : Presentation T (repeatPart A))
    (h : Mixed.Origin (S.connection Q.commuting)) (g : Mixed.Origin (T.connection Q.commuting)) :
    Mixed.Origin (system Q A k) :=
  FormalPair.origin Q A k (origin S u Q P h k) (origin T v Q F g (k-1))

theorem projective (u : Coframe.Ordinary S) (v : Coframe.Ordinary T)
    (P : Presentation S A) (F : Presentation T (repeatPart A)) (X : Proper.Atlas S) (Y : Proper.Atlas T) :
    Mixed.Origin (system Q A k) :=
  independent S Q T k u v P F (.proper (X.full Q.commuting)) (.proper (Y.full Q.commuting))

theorem complementary (P : Presentation (LogComparison.openFamily S) A)
    (F : Presentation (LogComparison.openFamily T) (repeatPart A)) (X : Proper.Atlas S) (Y : Proper.Atlas T) :
    Mixed.Origin (system Q A k) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact independent _ Q _ k (LogComparison.ordinary S) (LogComparison.ordinary T) P F
    (LogComparison.proper X Q.commuting) (LogComparison.proper Y Q.commuting)

end Single

end Both

end
end SharpPeriods.FormalPair
