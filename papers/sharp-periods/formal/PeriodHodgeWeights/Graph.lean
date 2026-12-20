module

public import PeriodRationalMorphism.Definable

@[expose] public section

/-!
# A graph test for products of period minors
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open SharpLN.LN AffineRings Boxes Volumes
open RationalSections (D)
open Converse (Def)
variable {k r n : ℕ} (f g : Fin r → Fin n)

def dets (v : Fin r → Space n) : ℂ :=
  (Matrix.of fun i j => v i (f j)).det * (Matrix.of fun i j => v i (g j)).det

theorem prod_poly {ι : Type} {u : ι → RealSpace k → ℂ}
    (h : ∀ i, CPoly (u i)) (s : Finset ι) : CPoly (fun z => ∏ i ∈ s, u i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using CPoly.const (m := k) 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem det_poly {u : RealSpace k → Fin r → Space n}
    (h : ∀ i j, CPoly (fun z => u z i j)) : CPoly (fun z => dets f g (u z)) := by
  have he (s : Fin r → Fin n) : CPoly (fun z => (Matrix.of fun i j => u z i (s j)).det) := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact RationalSections.csummand (fun σ : Equiv.Perm (Fin r) => (CPoly.const _).mul
      (prod_poly (fun i => h (σ i) (s i)) Finset.univ)) Finset.univ
  exact (he f).mul (he g)

def unpack (v : Space (r*n)) (i : Fin r) (j : Fin n) := v (finProdFinEquiv (i,j))

theorem test {A : Set (RealSpace k)} {v : Fin r → RealSpace k → Space n}
    (hs : Stokes.Description.Described (· ∈ A))
    (h : ∀ i,Def Leaves (Cycles.mapGraph A (Grid.split ∘ v i)))
    {c : RealSpace k → ℂ} (hc : CPoly c) :
    D (fun x => x ∈ A ∧ dets f g (fun i => v i x) = c x) := by
  let P (x : RealSpace k) (u : Space (r*n)) :=
    dets f g (unpack u) = c x ∧ ∀ i, x ∈ A ∧ ∀ j, unpack u i j = v i x j
  have he : D (fun x => ∃ u,P x u) := by
    apply D.complex
    let l := Copy.left k (r*n+r*n)
    let t := Copy.right k (r*n+r*n)
    have ha (i j) : CPoly (fun z : RealSpace (k+(r*n+r*n)) => unpack (decode (suffix z)) i j) :=
      (CPoly.coord (finProdFinEquiv (i,j))).copy t
    refine (D.signs ((det_poly f g ha).eqv (hc.copy l))).both (Def.all fun i => ?_)
    apply RationalMorphism.bind l (h i) (L := fun z w => ∀ j,unpack (decode (suffix z)) i j = w j)
    exact Def.all fun j => D.signs (((ha i j).copy (Copy.left ..)).eqv ((CPoly.coord j).copy (Copy.right ..)))
  refine ((D.signs hs).both he).iff' fun x => and_congr_right fun hx => ?_
  constructor
  · rintro ⟨u,hu,hv⟩
    rwa [show unpack u = _ from funext fun i => funext (hv i).2] at hu
  intro hv
  let u := fun z => v (finProdFinEquiv.symm z).1 x (finProdFinEquiv.symm z).2
  have hu : unpack u = fun i => v i x := by ext; simp only [unpack,u,Equiv.symm_apply_apply]
  exact ⟨u,by rw [hu,hv],fun i => ⟨hx,fun j => by rw [hu]⟩⟩

end SharpPeriods.HodgeWeights
