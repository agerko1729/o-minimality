module

public import PeriodIntrinsicFibers.Natural

@[expose] public section

/-!
# Invariance under algebraic changes of a finite marked pair
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}


def self [Pure X] (t : A.Finite) : Chart A := ⟨X,Iso.refl X,A,t,fun x => by
    change x∈A ↔ x ≫ 𝟙 X∈A;rw [Category.comp_id]⟩

theorem ordinary [Pure X] (t : A.Finite) (k : ℕ) : Canonical (mixed t k) := by
  let J := self t
  refine ⟨J,J.reflects k ?_⟩
  have a : MapsTo (along (𝟙 X)) A A := fun _ h => (J.real _).mp h
  have b : J.iso.hom=arrow (𝟙 X) a := pair_ext rfl
  exact b.symm ▸ DeligneMarked.natural t t _ a k

variable (e : X ≅ Y) (s : ∀x,x∈A ↔ along e.hom x∈B)
def shift (Q : Chart B) : Chart A where
  Y := Q.Y
  e := e.trans Q.e
  U := Q.U
  finite := Q.finite
  real x := by
    rw [s,Q.real]
    change (x ≫ e.hom) ≫ Q.e.hom ∈ Q.U ↔ x ≫ e.hom ≫ Q.e.hom ∈ Q.U
    rw [Category.assoc]

def iso := ofHomeomorph (Schemes.pointHomeo e) s

theorem rebase {N : Coh A k} {M : Coh B k} (m : Canonical M)
    (h : M.Maps N (pull k (iso e s).hom)) : Canonical N := by
  obtain ⟨Q,rfl⟩ := m
  refine ⟨shift e s Q,(shift e s Q).reflects k ?_⟩
  have v : (shift e s Q).iso.hom=(iso e s).hom ≫ Q.iso.hom := by
    apply pair_ext
    ext y
    exact (Category.assoc y e.hom Q.e.hom).symm
  rw [v];exact compose (Q.outgoing k) h

theorem identifies {N : Coh A k} {M : Coh B k} (n : Canonical N) (m : Canonical M) :
    M.Maps N (pull k (iso e s).hom) := by
  have u : MapsTo (along e.hom) A B := fun _ t => (s _).mp t
  rw [show (iso e s).hom=arrow e.hom u from pair_ext rfl]
  exact natural n m _ u

end SharpPeriods.IntrinsicFibers
