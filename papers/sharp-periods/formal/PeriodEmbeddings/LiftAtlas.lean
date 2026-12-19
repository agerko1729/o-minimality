module

public import PeriodAlgebraicPairs.Charts

@[expose] public section

/-!
# Maps of the affine intersections

A map of ambient coordinate rings is compatible
with every restriction and respects the ideals
of the possibly singular loci.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs
open scoped Classical

namespace SharpPeriods.Embeddings

variable {m : ℕ} {K : Type} [CommRing K]

structure Hom (A B : Covering m K) where
  map : ∀ i, A.ring i →ₐ[K] B.ring i
  comm : ∀ i j h, (B.restrict i j h).comp (map i) = (map j).comp (A.restrict i j h)
  along : ∀ i, A.ideal i ≤ (B.ideal i).comap (map i)

namespace Hom

variable {A B C : Covering m K}

def id (A : Covering m K) : Hom A A :=
  ⟨fun i => AlgHom.id K (A.ring i),fun _ _ _ => rfl,fun _ => le_rfl⟩

def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  map i := (g.map i).comp (f.map i)
  comm i j h := by rw [← AlgHom.comp_assoc,g.comm,AlgHom.comp_assoc,f.comm,← AlgHom.comp_assoc]
  along i _ hx := g.along i (f.along i hx)

variable (f : Hom A B)

def Closed : Prop := ∀ i, Function.Surjective (f.map i) ∧ A.ideal i = (B.ideal i).comap (f.map i)

def Agrees (g : Hom A B) : Prop := ∀ i x, f.map i x - g.map i x ∈ B.ideal i

variable [Algebra ℂ K]
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]

def point (i : Index m) : C(B.points i,A.points i) :=
  AffineRings.restrict ((f.map i).restrictScalars ℂ) (f.along i)

theorem base (i : Index m) (x : B.points i) : A.basePoint i (f.point i x) = B.basePoint i x :=
  AlgHom.ext (fun b => congrArg x.val ((f.map i).commutes b))

theorem arrow {i j : Index m} (h : Le i j) (x : B.points j) :
    f.point i (B.arrow i j h x) = A.arrow i j h (f.point j x) :=
  Subtype.ext (AlgHom.ext fun a => congrArg x.val (DFunLike.congr_fun (f.comm i j h) a))

theorem point_eq {g : Hom A B} (h : f.Agrees g) (i : Index m) : f.point i = g.point i := by
  refine ContinuousMap.ext fun x => Subtype.ext (AlgHom.ext fun a => ?_)
  have he : x.val (f.map i a - g.map i a) = 0 := x.2 (h i a)
  rw [map_sub,sub_eq_zero] at he
  exact he

def Identical : Prop := ∀ i, ∃ u : B.points i ≃ₜ A.points i, ∀ x, u x = f.point i x

theorem identical (h : f.Closed) : f.Identical := by
  intro i
  let L := (f.map i).restrictScalars ℂ
  have he : V ((B.ideal i).comap L) = V (A.ideal i) := congrArg V (h i).2.symm
  exact ⟨(onLocus L (h i).1 (B.ideal i)).trans (Homeomorph.setCongr he),fun _ => rfl⟩

end Hom
end SharpPeriods.Embeddings

end

/-!
## Transfer of a geometric atlas

Only the ambient spaces change. The ordinary
pair, its parameters and its open cover stay
the same.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs SharpPeriods.Cycles
open scoped Classical

namespace SharpPeriods.Embeddings

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering m K) [∀ i, Algebra ℂ (A.ring i)]

abbrev Frames := ∀ i, Affine (A.ring i)

def frames [∀ i, Algebra.FiniteType ℂ (A.ring i)] : Frames A := fun i => affine (A.ring i)

abbrev layout (S : Affine K) (R : Frames A) : Layout A.cochains := ⟨S,R⟩

namespace Hom

variable {A} [∀ i, IsScalarTower ℂ K (A.ring i)]
    {B : Covering m K} [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    {f : Hom A B} (hf : f.Identical)

def Identical.equiv (i : Index m) : B.points i ≃ₜ A.points i := (hf i).choose

theorem Identical.forward (i : Index m) (x : B.points i) : hf.equiv i x = f.point i x := (hf i).choose_spec x

theorem Identical.backward (i : Index m) (x : A.points i) : f.point i ((hf.equiv i).symm x) = x :=
  (hf.forward i _).symm.trans ((hf.equiv i).apply_symm_apply _)

theorem Identical.inverse (i : Index m) (x : B.points i) : (hf.equiv i).symm (f.point i x) = x := by
  rw [← hf.forward,(hf.equiv i).symm_apply_apply]

theorem Identical.base (i : Index m) (x : A.points i) : B.basePoint i ((hf.equiv i).symm x) = A.basePoint i x := by
  rw [← f.base,hf.backward]

theorem Identical.arrow {i j : Index m} (h : Le i j) (x : A.points j) :
    (hf.equiv i).symm (A.arrow i j h x) = B.arrow i j h ((hf.equiv j).symm x) := by
  apply (hf.equiv i).injective
  rw [(hf.equiv i).apply_symm_apply,hf.forward,f.arrow,hf.backward]

variable {E : Layout B.cochains} {X : Type} [TopologicalSpace X] {D : Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family D U m} (P : B.Atlas E F) (R : Frames A)

def Identical.atlas : A.Atlas (layout A E.base R) F where
  chart i := P.chart i ∘ (hf.equiv i).symm
  embedding i := (P.embedding i).comp (hf.equiv i).symm.isEmbedding
  image t ht i := by
    change (P.chart i ∘ (hf.equiv i).symm) '' {x | E.base.store (A.basePoint i x) = t} = _
    rw [← P.image t ht i]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(hf.equiv i).symm y, (congrArg E.base.store (hf.base i y)).trans hy,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨f.point i y,(congrArg E.base.store (f.base i y)).trans hy,congrArg _ (hf.inverse i y)⟩
  comm i j h x := by simp only [Function.comp_apply,hf.arrow,P.comm]

theorem Identical.matches (i : Index m) (x : B.points i) :
    (hf.atlas P R).chart i (f.point i x) = P.chart i x := congrArg _ (hf.inverse i x)

end Hom
end SharpPeriods.Embeddings