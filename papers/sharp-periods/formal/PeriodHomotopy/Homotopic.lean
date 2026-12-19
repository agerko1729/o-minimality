module

public import PeriodHomotopy.NaturalRate
public import PeriodEmbeddings.CohomologyMap

@[expose] public section

/-!
# Horizontal cancellation for the total homotopy

Multiplying the contraction by the sign of
its column makes it anticommute with the
Čech differential.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne SharpPeriods.Hartshorne.Algebras
open scoped Classical

namespace SharpPeriods.Homotopy

variable {m : ℕ} {K : Type} [CommRing K] (A B : Covering m K) [∀ i, Algebra ℂ (B.ring i)]

structure Flow where
  point : ℝ → Hom A B
  varies : ∀ i x, ∃ y, Curve (fun t => (point t).map i x) y

namespace Flow

variable {A B} (F : Flow A B) (n : ℕ) (i j : (shape m).Node)

def motion : Motion K (A.ring i) (B.ring i) := ⟨fun t => (F.point t).map i,F.varies i⟩

theorem along : (F.motion i).Along (A.ideal i) (B.ideal i) := fun t => (F.point t).along i

theorem square (h : Le (m := m) i j) :
    Square (F.motion i) (F.motion j) (A.restrict i j h) (B.restrict i j h) :=
  fun t => (F.point t).comm i j h

variable [Algebra ℂ K] [∀ i, IsScalarTower ℂ K (B.ring i)]

def cell : A.cochains.Space (n+1) i →ₗ[K] B.cochains.Space n i := (F.motion i).linear (F.along i) n

theorem commute_act (e : (shape m).Edge i j) (z : A.cochains.Space (n+1) i) :
    F.cell n j (A.cochains.act (n+1) i j e z) = B.cochains.act n i j e (F.cell n i z) :=
  ((F.square i j (adj e).subset).completion (F.along i) (F.along j) (A.along i j _) (B.along i j _) z).symm

theorem commute_edge (z : A.cochains.Space (n+1) i) :
    F.cell n j (A.cochains.edge (n+1) i j z) = B.cochains.edge n i j (F.cell n i z) := by
  simp only [edge_apply,map_sum,map_smul,commute_act]

def total : A.cochains.Cochain →ₗ[K] B.cochains.Cochain where
  toFun u n i := twist K i • F.cell n i (u (n+1) i)
  map_add' x y := by funext n i; simp only [Pi.add_apply,map_add,smul_add]
  map_smul' b x := by
    funext n i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm ..

theorem total_apply (u : A.cochains.Cochain) : F.total u n i = twist K i • F.cell n i (u (n+1) i) := rfl

theorem horizontal (u : A.cochains.Cochain) : B.cochains.H (F.total u) = -F.total (A.cochains.H u) := by
  funext n i
  simp only [Pi.neg_apply,H_apply,total_apply,map_sum,Algebras.flip,commute_edge,Finset.smul_sum,Finset.sum_neg_distrib]

theorem graded {k : ℕ} {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade (k+1)) :
    F.total x ∈ B.cochains.grade k :=
  fun n i hn => by rw [total_apply,h (n+1) i (by omega),map_zero,smul_zero]

theorem degree_zero {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade 0) : F.total x = 0 := by
  funext n i
  rw [total_apply,h (n+1) i (by omega),map_zero,smul_zero]
  rfl

end Flow
end SharpPeriods.Homotopy

end

/-!
## Homotopic substitutions act equally on completed cohomology

The contraction lowers the total degree by one.
This also proves the degree-zero case, where
the group of coboundaries is trivial.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne SharpPeriods.Hartshorne.Algebras
open scoped Classical

namespace SharpPeriods.Homotopy.Flow

variable {m : ℕ} {K : Type} [CommRing K]

theorem twist_sq (i : (shape m).Node) : twist K i * twist K i = 1 := by
  unfold twist
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

variable [Algebra ℂ K] {A B : Covering m K} [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (F : Flow A B) (u : A.cochains.Cochain)

theorem vertical :
    (F.point 1).total u - (F.point 0).total u = B.cochains.V (F.total u) + F.total (A.cochains.V u) := by
  funext n i
  have h := (F.motion i).homotopy (F.along i) (u n i)
  cases n with
  | zero =>
    simp only [Pi.sub_apply,Pi.add_apply,Hom.total_apply,V_zero,total_apply,V_succ,map_smul,smul_smul,twist_sq,one_smul]
    exact h
  | succ n =>
    simp only [Pi.sub_apply,Pi.add_apply,Hom.total_apply,total_apply,V_succ,map_smul,smul_smul,twist_sq,one_smul]
    exact h

theorem homotopy :
    (F.point 1).total u - (F.point 0).total u = B.cochains.D (F.total u) + F.total (A.cochains.D u) := by
  rw [vertical,Algebras.D,Algebras.D,LinearMap.add_apply,LinearMap.add_apply,map_add,horizontal,add_add_add_comm,neg_add_cancel,add_zero]

theorem induced (k : ℕ) : (F.point 1).induced k = (F.point 0).induced k := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := A.cochains.surj k x
  rw [Hom.induced_class,Hom.induced_class,B.cochains.same]
  change (F.point 1).total y.val - (F.point 0).total y.val ∈ B.cochains.boundaries k
  rw [homotopy,show A.cochains.D y.val = 0 from y.2.2,map_zero,add_zero]
  cases k with
  | zero => rw [F.degree_zero y.2.1,map_zero]; exact Submodule.zero_mem _
  | succ k => exact ⟨_,F.graded y.2.1,rfl⟩

end SharpPeriods.Homotopy.Flow