module

public import PeriodGeometricIntegrals.Layout

@[expose] public section

/-!
# Passing ordinary diagram cocycles to completed relative forms at the zero ideal
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)

open DeRham

def completion (i : G.Node) (n : ℕ) := AdicCompletion.of ((algebras B).ideal i) (Omega K (B.R i) n)

def forms (w : B.rel.E) : (algebras B).Cochain := fun n i => completion B i n (w i n)

theorem vert (i : G.Node) (n : ℕ) (w : B.rel.E) :
    (algebras B).vertical i (forms B w) n =
      completion B i n (AlgebraicBundleRelative.differential K (B.R i) (w i) n) := by
  cases n with
  | zero => exact (map_zero (completion B i 0)).symm
  | succ n => exact Adic.Respects.on_finite (Adic.differential _ n) (w i n)

theorem transfer (i j : G.Node) (e : G.Edge i j) (n : ℕ) (w : B.rel.E) :
    (algebras B).forward n i j e (forms B w n i) =
      completion B j n (DeRham.pull (B.map i j e) n (w i n)) :=
  Adic.Respects.on_finite (Adic.morphism ((algebras B).along i j e) n) (w i n)

theorem mult (i : G.Node) (n : ℕ) (b : ℂ) (x : Omega K (B.R i) n) :
    completion B i n (b • x) = algebraMap ℂ (B.R i) b • completion B i n x := by
  rw [← IsScalarTower.algebraMap_smul (B.R i) b,map_smul]

theorem hor (j : G.Node) (n : ℕ) (w : B.rel.E) :
    (algebras B).horizontal n j (forms B w) = forms B (B.block.h w) n j := by
  let p : AlgebraicBundleRelative.Forms K (B.R j) →ₗ[ℂ] Omega K (B.R j) n := LinearMap.proj n
  have he : B.block.h w j n = ∑ i, ∑ e, G.weight i j e • DeRham.pull (B.map i j e) n (w i n) := by
    change p (∑ i, ∑ e, G.weight i j e • (AlgebraicBundleRelative.morph (B.map i j e)).f (w i)) = _
    simp only [map_sum,map_smul]
    rfl
  change _ = completion B j n (B.block.h w j n)
  rw [he]
  simp only [Hartshorne.Algebras.horizontal,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [transfer B i j e n w,mult,IsScalarTower.algebraMap_apply ℂ K (B.R j)]
  rfl

theorem diff (j : G.Node) (n : ℕ) (w : B.rel.E) :
    (algebras B).diff (forms B w) n j = forms B (B.rel.d w) n j := by
  rw [Hartshorne.Algebras.diff,hor,vert]
  change _ = completion B j n (G.sign j • AlgebraicBundleRelative.differential K (B.R j) (w j) n + B.block.h w j n)
  rw [map_add,mult,Diagram.Shape.sign,map_pow,map_neg,map_one]
  rfl

theorem closed (k : ℕ) (w : B.rel.Z) : (algebras B).Closed k (forms B w.val) := by
  intro n i _
  rw [diff,show B.rel.d w.val = 0 from w.prop]
  exact map_zero _

end SharpPeriods.GeometricIntegrals
