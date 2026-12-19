module

public import PeriodAffineRings.Equations
public import PeriodCech.Realization
public import PeriodAlgebraicPairs.Points

@[expose] public section

/-!
# Algebras of the intersections of a finite open cover

Restriction maps compose for nested sets of vertices.
This determines all the signs and implies cancellation
on completed forms and on complex points.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cech
open scoped Classical

namespace SharpPeriods.AlgebraicPairs

abbrev Le {m : ℕ} (i j : Index m) := setAt i ⊆ setAt j

structure Covering (m : ℕ) (K : Type) [CommRing K] where
  ring : Index m → Type
  [comm : ∀ i, CommRing (ring i)]
  [alg : ∀ i, Algebra K (ring i)]
  ideal : ∀ i, Ideal (ring i)
  restrict : ∀ i j, Le i j → ring i →ₐ[K] ring j
  id : ∀ i, restrict i i le_rfl = AlgHom.id K (ring i)
  comp : ∀ i j l h k, (restrict j l k).comp (restrict i j h) = restrict i l (le_trans h k)
  along : ∀ i j h, ideal i ≤ (ideal j).comap (restrict i j h)

attribute [instance] Covering.comm Covering.alg

namespace Covering

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering m K)

abbrev cochains : Hartshorne.Algebras (shape m) K where
  ring := A.ring
  ideal := A.ideal
  map i j e := A.restrict i j (adj e).subset
  along i j e := A.along i j (adj e).subset
  weight i j e := algebraMap ℂ K ((shape m).weight i j e)

theorem constant : AffineRings.Constant A.cochains := fun _ _ _ => rfl

theorem coeff (i j l : Index m) :
    (∑ e, ∑ f, A.cochains.weight j l e * A.cochains.weight i j f) =
      algebraMap ℂ K (coefficient i j * coefficient j l) := by
  rw [← Finset.sum_mul_sum,mul_comm]
  change (∑ e, algebraMap ℂ K ((shape m).weight i j e)) * (∑ e, algebraMap ℂ K ((shape m).weight j l e)) = _
  rw [← map_sum,← map_sum,weight_sum,weight_sum,map_mul]

theorem cancel : A.cochains.Cancel := by
  intro i j
  change Index m at i j
  by_cases h : Le i j
  · let u := A.restrict i j h
    have he (t : Index m) (e : (shape m).Edge t j) (f : (shape m).Edge i t) :
        (A.cochains.map t j e).comp (A.cochains.map i t f) = u := A.comp i t j (adj f).subset (adj e).subset
    let L := Finsupp.lsingle (R := K) (M := K) u
    have hh : ∑ t : Index m, ∑ e, ∑ f, A.cochains.weight t j e * A.cochains.weight i t f = 0 := by
      simp only [A.coeff,← map_sum,coefficient_sq,map_zero]
    have hs := congrArg L hh
    simp only [map_sum,map_zero] at hs
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    exact congrArg (fun v => Finsupp.single v (A.cochains.weight t j e * A.cochains.weight i t f)) (he t e f)
  exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun f _ => (h (le_trans (adj f).subset (adj e).subset)).elim

end Covering
end SharpPeriods.AlgebraicPairs

end

/-!
## Realizing an intersection diagram in a global pair

Restriction along an algebra homomorphism is
precomposition on complex points. Euclidean
coordinates are only used for integration.
-/

noncomputable section

set_option autoImplicit false

open Set Topology SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings
open scoped Classical

namespace SharpPeriods.AlgebraicPairs.Covering

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]

abbrev points (i : Index m) := ↥(V (A.ideal i))

def basePoint (i : Index m) (x : A.points i) : Point K :=
  x.val.comp (IsScalarTower.toAlgHom ℂ K (A.ring i))

def arrow (i j : Index m) (h : Le i j) : C(A.points j,A.points i) :=
  AffineRings.restrict ((A.restrict i j h).restrictScalars ℂ) (A.along i j h)

theorem base_arrow {i j : Index m} (h : Le i j) (x : A.points j) :
    A.basePoint i (A.arrow i j h x) = A.basePoint j x :=
  AlgHom.ext (fun b => congrArg x.val ((A.restrict i j h).commutes b))

theorem arrow_arrow {i j l : Index m} (h : Le i j) (k : Le j l) (x : A.points l) :
    A.arrow i j h (A.arrow j l k x) = A.arrow i l (le_trans h k) x := by
  refine Subtype.ext (AlgHom.ext fun b => ?_)
  exact congrArg x.val (DFunLike.congr_fun (A.comp i j l h k) b)

theorem arrow_id (i : Index m) (x : A.points i) : A.arrow i i le_rfl x = x := by
  refine Subtype.ext (AlgHom.ext fun b => ?_)
  exact congrArg x.val (DFunLike.congr_fun (A.id i) b)

variable (E : Layout A.cochains) {X : Type} [TopologicalSpace X]
    {B : Transport.Bundle E.base.Ambient X} {U : Set E.base.Ambient} (F : Family B U m)

structure Atlas where
  chart : ∀ i, A.points i → X
  embedding : ∀ i, IsEmbedding (chart i)
  image : ∀ t ∈ U, ∀ i, chart i '' {p | E.base.store (A.basePoint i p) = t} = F.locus i t
  comm : ∀ i j h x, chart i (A.arrow i j h x) = chart j x

def readPoint (i : Index m) (t : E.base.Ambient) (x : (E.bundle.fiber t).X i) : A.points i :=
  ((E.space i).homeo _).symm ⟨x.val,x.2.1⟩

theorem read_eq (i : Index m) (t : E.base.Ambient) (x : (E.bundle.fiber t).X i) :
    (E.space i).store (A.readPoint E i t x).val = x.val := (E.space i).store_point x.2.1

theorem read_base (i : Index m) (t : E.base.Ambient) (x : (E.bundle.fiber t).X i) :
    E.base.store (A.basePoint i (A.readPoint E i t x)) = t := by
  unfold basePoint
  rw [← E.base.pre_store (E.space i),A.read_eq]
  exact x.2.2

theorem read_arrow (i j : Index m) (e : (shape m).Edge i j) (t : E.base.Ambient) (x : (E.bundle.fiber t).X j) :
    A.readPoint E i t (E.bundle.map i j e t x) = A.arrow i j (adj e).subset (A.readPoint E j t x) := by
  apply Subtype.ext
  apply (E.space i).injective
  refine (A.read_eq E i t _).trans ?_
  exact ((congrArg (E.pre i j (A.restrict i j (adj e).subset)) (A.read_eq E j t x)).symm).trans
    ((E.space i).pre_store (E.space j) _ _)

namespace Atlas

variable {A E F} (P : A.Atlas E F)

def realize : F.Realization E.bundle where
  coord t _ i x := P.chart i (A.readPoint E i t x)
  embedding i := by
    let g : (E.bundle.node i).total U → E.base.Ambient × (E.space i).locus (A.ideal i) :=
      fun z => (z.val.1,⟨z.val.2,z.2.2.1⟩)
    have hg : IsEmbedding g := by
      have he : IsEmbedding (Prod.map (_root_.id : E.base.Ambient → _) (Subtype.val : (E.space i).locus (A.ideal i) → _)) :=
        IsEmbedding.id.prodMap IsEmbedding.subtypeVal
      exact he.of_comp_iff.mp IsEmbedding.subtypeVal
    exact (IsEmbedding.id.prodMap ((P.embedding i).comp ((E.space i).homeo _).symm.isEmbedding)).comp hg
  image t ht i := by
    rw [← P.image t ht i]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,A.read_base E i t y,rfl⟩
    rintro ⟨y,hy,rfl⟩
    let z : (E.bundle.fiber t).X i :=
      ⟨(E.space i).store y.val,(E.space i).store_mem y.2,(E.base.pre_store _ _ _).trans hy⟩
    exact ⟨z,congrArg _ (Subtype.ext ((E.space i).injective (A.read_eq E i t z)))⟩
  comm t _ i j e x := (congrArg (P.chart i) (A.read_arrow E i j e t x)).trans (P.comm _ _ _ _)

end Atlas
end SharpPeriods.AlgebraicPairs.Covering