module

public import PeriodGeometricStrata.Periods
public import PeriodAffineSphere.Language

@[expose] public section

/-!
# The parameter domain of the sphere integral on the algebraic base
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricSphere

open scoped Schemes
open AlgebraicBundle GeometricStrata SharpLN.LN
open Sphere AlgSphere
variable {a n q : ℕ} (P : Sphere.System a n q)

abbrev base (a : ℕ) := Schemes.affine (K a)

def locus : Locus.Domain (base a) (a+a) :=
  {z | z.1 ∈ P.branch ∧ z.2 = basePoint z.1}

theorem domain : Locus.domain (locus P) = P.branch := by
  ext t
  constructor
  · rintro ⟨⟨u,x⟩,h,rfl⟩; exact h.1
  · exact fun h => ⟨(t,basePoint t),⟨h,rfl⟩,rfl⟩

abbrev test : Test (base a) (a+a) where
  O := ⊤
  compact := isCompact_univ
  j := a
  u i := FreeConnection.fromRing (FreeConnection.full _) (MvPolynomial.X i)
  cut := P.diagonal
  semi := by
    open Volumes Stokes.Description in
    let h := Tuple.copy (Copy.left (a+a) (a+a))
    let h' := Tuple.copy (Copy.right (a+a) (a+a))
    exact (P.branch_test.pull h).both (h'.eqv h)

theorem slot (x : Schemes.Point (base a)) :
    Grid.split ((test P).slot x) = Schemes.atSlot x (baseFrame a) := by
  apply congrArg (Grid.split (n := a))
  funext i
  let W := FreeConnection.full (K a)
  let u := FreeConnection.fromRing W (MvPolynomial.X i)
  have he : Stalk.cutRing (le_refl W.val) u = u := by simp [Stalk.cutRing]
  change AlgebraicBundle.value u x = FreeConnection.read x (MvPolynomial.X i)
  rw [← value_res W (le_refl W.val) u (FreeConnection.at_full x),he]
  exact FreeConnection.evaluate _ (FreeConnection.at_full x) _

theorem semialgebraic : Locus.Semialgebraic (locus P) := by
  refine ⟨{test P},?_⟩
  simp only [Finset.set_biUnion_singleton]
  ext ⟨t,x⟩
  change (_ ∧ x = basePoint t) ↔ _ ∧ Fin.append t (Grid.split ((test P).slot x)) ∈ P.diagonal
  rw [System.diagonal,Cycles.mem_mapGraph,slot]
  refine ⟨fun h => ⟨trivial,h.1,?_⟩,fun h => ⟨h.2.1,?_⟩⟩
  · exact (congrArg (fun p => Schemes.atSlot p (baseFrame a)) h.2).trans (slot_base t)
  · exact (Schemes.coordinates_embedding (baseFrame a)).injective (h.2.2.trans (slot_base t).symm)

end SharpPeriods.GeometricSphere
