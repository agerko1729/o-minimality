module

public import PeriodFormalUnion.Theorem

@[expose] public section

/-!
# Mayer–Vietoris for intrinsic completed Gauss–Manin cohomology
-/

namespace SharpPeriods.FormalUnion

set_option autoImplicit false

noncomputable section

/-!
## Naturality of the connecting homomorphism
-/

section Natural

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

variable {A' B' C' D' : Covering m K} (T : Square A' B' C' D')

structure Morphism where
  first : Hom A A'
  left : Hom B B'
  right : Hom C C'
  last : Hom D D'
  a : T.a.comp first = left.comp S.a
  b : T.b.comp first = right.comp S.b
  c : T.c.comp left = last.comp S.c
  d : T.d.comp right = last.comp S.d

variable {S T}

theorem Morphism.natural (f : S.Morphism T) (k : ℕ) (z : D.cochains.Cohomology k) :
    T.delta k (f.last.induced k z) = f.first.induced (k+1) (S.delta k z) := by
  obtain ⟨x,y,b,c,h,g,p,q,r⟩ := (S.delta_iff k (S.delta k z) z).mp rfl
  apply (T.delta_iff k _ _).mpr
  refine ⟨f.first.cycles _ x,f.last.cycles _ y,⟨_,f.left.graded k b.2⟩,⟨_,f.right.graded k c.2⟩,?_,?_,?_,?_,?_⟩
  · change T.a.total (f.first.total x.val) = B'.cochains.D (f.left.total b.val)
    rw [← Hom.total_comp,f.a,Hom.total_comp,h,Hom.total_D]
  · change T.b.total (f.first.total x.val) = C'.cochains.D (f.right.total c.val)
    rw [← Hom.total_comp,f.b,Hom.total_comp,g,Hom.total_D]
  · change f.last.total y.val = T.c.total (f.left.total b.val) - T.d.total (f.right.total c.val)
    rw [← Hom.total_comp,← Hom.total_comp,f.c,f.d,Hom.total_comp,Hom.total_comp,p,map_sub]
  · exact (f.first.induced_class _ _).symm.trans (congrArg _ q)
  · exact (f.last.induced_class _ _).symm.trans (congrArg _ r)

end Square

end Natural

/-!
## The other two positions of the Mayer–Vietoris sequence
-/

section Rotate

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)]

namespace Support

variable {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) (U V : Support A) (k : ℕ)

def difference : Mixed.Hom (Mixed.sum (system Q U k) (system Q V k)) (system Q (U.inter V) k) where
  map := U.overlap V k
  rule i x := by
    let f := arrow Q k (U.front V)
    let g := arrow Q k (U.back V)
    change f.map ((system Q U k).op i x.1) - g.map ((system Q V k).op i x.2) =
      (system Q (U.inter V) k).op i (f.map x.1 - g.map x.2)
    rw [f.rule,g.rule,map_sub]

def middle : Mixed.Sequence (system Q (U.union V) k) (Mixed.sum (system Q U k) (system Q V k))
    (system Q (U.inter V) k) where
  left := inclusion Q U V k
  right := difference Q U V k
  le := (U.mayer_vietoris V k).1.le

def last : Mixed.Sequence (Mixed.sum (system Q U k) (system Q V k)) (system Q (U.inter V) k)
    (system Q (U.union V) (k+1)) where
  left := difference Q U V k
  right := connecting Q U V k
  le := (U.mayer_vietoris V k).2.1.le

theorem origin_parts (h : Mixed.Origin (system Q (U.union V) k)) (g : Mixed.Origin (system Q (U.inter V) k)) :
    Mixed.Origin (system Q U k) ∧ Mixed.Origin (system Q V k) := by
  have hu := Mixed.Origin.sequence (middle Q U V k) h g
  let T := Mixed.split (system Q U k) (system Q V k)
  exact ⟨T.left.subspace (fun _ _ he => congrArg Prod.fst he) hu,T.right.image (fun x => ⟨(0,x),rfl⟩) hu⟩

theorem origin_inter (h : Mixed.Origin (system Q U k)) (g : Mixed.Origin (system Q V k))
    (f : Mixed.Origin (system Q (U.union V) (k+1))) : Mixed.Origin (system Q (U.inter V) k) :=
  .sequence (last Q U V k) (Mixed.sum_origin _ _ h g) f

end Support

end Rotate

/-!
## Mayer–Vietoris for intrinsic completed Gauss–Manin cohomology
-/

section Claims

open AlgebraicPairs
open scoped Classical

structure Claims : Prop where
  completion : ∀ (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] [IsNoetherianRing A] [Module.Finite A M]
    (I J : Ideal A), Exact (Completion.project (M := M) (show I⊓J ≤ I from inf_le_left))
      (Completion.project inf_le_right) (Completion.project (show I ≤ I⊔J from le_sup_left)) (Completion.project le_sup_right)
  sequence : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (U V : Support A) (k : ℕ), Function.Injective (U.into V 0) ∧
    (U.overlap V k).ker = (U.into V k).range ∧ (U.delta V k).ker = (U.overlap V k).range ∧
    (U.into V (k+1)).ker = (U.delta V k).range
  connecting : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (U V : Support A) (τ : Derivation ℂ K K) (k : ℕ) (z : (U.inter V).H k),
    U.delta V k ((FormalConnection.gauss (U.inter V).variety k).apply τ z) =
      (FormalConnection.gauss (U.union V).variety (k+1)).apply τ (U.delta V k z)
  mixed : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (n : ℕ) (Q : Coframe.Coordinates ℂ K (Fin n)) (U V : Support A) (k : ℕ),
    Mixed.Origin (Support.system Q U k) → Mixed.Origin (Support.system Q V k) →
    Mixed.Origin (Support.system Q (U.inter V) (k-1)) → Mixed.Origin (Support.system Q (U.union V) k)

theorem verified : Claims where
  completion _ _ _ _ _ _ _ _ _ := Completion.square rfl rfl _ _ _ _
  sequence _ _ _ _ _ _ U V k := ⟨U.injective V,U.mayer_vietoris V k⟩
  connecting _ _ _ _ _ _ U V := U.horizontal V
  mixed _ _ _ _ _ _ _ Q U V k := Support.origin Q U V k

end Claims

end
end SharpPeriods.FormalUnion
