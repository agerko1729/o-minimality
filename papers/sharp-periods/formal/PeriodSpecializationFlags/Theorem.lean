module

public import PeriodSpecializationFlags.Compatible

@[expose] public section

/-!
# Good filtered graph action and weight compatibility
-/

namespace SharpPeriods.SpecializationFlags

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Uniform bounds on the Hodge indices
-/

section f4ends

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {D : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)
include t

theorem left : ∃ p,∀ U,hodge B U p = ⊤ := by
  obtain ⟨p,hp⟩ := (finite_range B.shift).bddBelow
  refine ⟨p,fun U => ?_⟩
  have h (i : Fin (l+1)) : weights B U i ≤ hodge B U p := by
    induction i using Fin.induction with
    | zero => rw [first B t];exact bot_le
    | succ i ih =>
      change (B.W i.succ).sections U ≤ _
      rw [← MixedStrictness.equal_sections D _ _ (fun x => MixedStrictness.initial D B t x i) U,
        B.induced i 0 (Nat.zero_le _) U,Nat.cast_zero,add_zero]
      exact sup_le ih (le_trans inf_le_right (down B U (hp (mem_range_self i))))
  exact top_unique ((last B t U).ge.trans (h (Fin.last l)))

theorem right : ∃ p,∀ U,hodge B U p = ⊥ := by
  obtain ⟨p,hp⟩ := (finite_range (fun i => B.shift i + (depth i+1:ℕ))).bddAbove
  refine ⟨p,fun U => ?_⟩
  have h (i : Fin (l+1)) : hodge B U p ≤ weights B U i := by
    induction i using Fin.reverseInduction with
    | last => rw [last B t];exact le_top
    | cast i ih =>
      change _ ≤ (B.W i.castSucc).sections U
      rw [← MixedStrictness.equal_sections D _ _ (fun x => MixedStrictness.final_step D B t x i) U,
        B.induced i _ le_rfl U]
      exact le_trans (le_inf ih (down B U (hp (mem_range_self i)))) le_sup_right
  exact bot_unique ((h 0).trans (first B t U).le)

variable (U : Op X)

theorem exhaustive (v : Jet (Op.sections U D.M)) : ∃ p, v ∈ order B U p := by
  obtain ⟨a,ha⟩ := left B t
  obtain ⟨k,hk⟩ := extent v
  refine ⟨a-k,fun j => ?_⟩
  by_cases he : k ≤ j
  · rw [hk j he];exact Submodule.zero_mem _
  apply down B U (show a-k+(j:ℤ)+1 ≤ a by omega)
  change v j ∈ hodge B U a
  rw [ha]
  exact Submodule.mem_top

theorem ends : ∃ p,order B U p = ⊥ := by
  obtain ⟨a,ha⟩ := right B t
  refine ⟨a,bot_unique (fun v hv => Finsupp.ext (fun j => ?_))⟩
  have h : v j ∈ hodge B U a := down B U (show a ≤ a+j+1 by omega) (hv j)
  rw [ha] at h
  exact h

end f4ends

/-!
## Goodness of the graph Hodge filtration
-/

section f4good

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {D : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)
    (U : Op X)
include t

theorem finite (p : ℤ) (L : Submodule (Op.ring U) (Jet (Op.sections U D.M))) (h : L ≤ order B U p) : L.FG := by
  have _ := SpecializationSheaf.finite D.M U
  have _ := Algebra.FiniteType.isNoetherianRing ℂ (Op.ring U)
  obtain ⟨a,ha⟩ := right B t
  let n := (a - p).toNat
  let f : L →ₗ[Op.ring U] (Fin n → Op.sections U D.M) :=
    LinearMap.pi fun i => (Finsupp.lapply i.val).comp L.subtype
  refine Module.Finite.iff_fg.mp (Module.Finite.of_injective f (fun v w he => Subtype.ext (Finsupp.ext fun j => ?_)))
  by_cases ht : j < n
  · exact congrFun he ⟨j,ht⟩
  have eq (v : L) : v.val j = 0 := by
    have hb : v.val j ∈ hodge B U a := down B U (show a ≤ p+j+1 by unfold n at ht;omega) (h v.prop j)
    rw [ha] at hb
    exact hb
  rw [eq,eq]

theorem good : ∃ b : ℤ, ∀ p ≤ b,∀ i,both B U i (p-1) =
    both B U i p ⊔ (both B U i p).map (up (Op.ring U) (Op.sections U D.M)) := by
  obtain ⟨a,ha⟩ := left B t
  refine ⟨a-1,fun p hp i => le_antisymm (fun v hv => ?_) (sup_le
    (inf_le_inf_left _ (falling B U (by omega))) (Submodule.map_le_iff_le_comap.mpr (raises B U i p)))⟩
  let y := Finsupp.single 0 (v 0)
  let z : Jet (Op.sections U D.M) := Finsupp.comapDomain Nat.succ v Nat.succ_injective.injOn
  have hz (j : ℕ) : z j = v (j+1) := rfl
  rw [together] at hv
  have hy : y ∈ both B U i p := by
    rw [together]
    intro j
    cases j with
    | succ j => rw [show y (j+1) = 0 by simp [y]];exact Submodule.zero_mem _
    | zero =>
      rw [show y 0 = v 0 by simp [y]]
      refine ⟨(hv 0).1,down B U (show p+0+1 ≤ a by omega) ?_⟩
      change _ ∈ hodge B U a
      rw [ha];exact Submodule.mem_top
  have ht : z ∈ both B U i p := by
    rw [together]
    intro j
    rw [hz]
    have h := hv (j+1)
    dsimp only at h
    rwa [show p-1+(↑(j+1):ℤ)+1=p+j+1 by omega] at h
  refine Submodule.mem_sup.mpr ⟨y,hy,_,⟨z,ht,rfl⟩,Finsupp.ext fun j => ?_⟩
  cases j with
  | zero => simp [y,up_zero]
  | succ j => simp [y,up_next,hz]

end f4good

/-!
## Good filtered graph action and weight compatibility
-/

section f4Claims

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {D : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (U : Op X) (g : Op.ring U)
    (A : KM (D.F.affine U) g)

structure Good : Prop where
  first : weight B U 0 = ⊥
  last : weight B U (Fin.last l) = ⊤
  splits : ∀ i,∃ p,Splits B U i p
  exhaustive : ∀ v,∃ p,v ∈ order B U p
  ends : ∃ p,order B U p = ⊥
  coherent : ∀ p L,L ≤ order B U p → L.FG
  generates : ∃ b : ℤ,∀ p ≤ b,∀ i,both B U i (p-1) =
    both B U i p ⊔ (both B U i p).map (up (Op.ring U) (Op.sections U D.M))
  shift : ∀ i p, MapsTo (up (Op.ring U) (Op.sections U D.M)) (both B U i p) (both B U i (p-1))
  base : ∀ i p d, MapsTo (along (D.F.affine U) g d) (both B U i p) (both B U i (p-1))
  multiply : ∀ i p,MapsTo (target (Op.sections U D.M) g) (both B U i p) (both B U i p)
  positive : ∀ i p a, 0 < a → BijOn (target (Op.sections U D.M) g)
    (↑(A.V a ⊓ both B U i p)) (↑(A.V (a+1) ⊓ both B U i p))
  compatible : ∀ i p a,Compatible (weight B U i) (order B U p) (A.V a) ∧
    Compatible (weight B U i) (order B U p) (above A a)

theorem filtered (t : Hodge.Decomposition.Graded D.identify B) : Good B U g A :=
  ⟨weight_bot B t U,weight_top B t U,split B t U,exhaustive B t U,ends B t U,finite B t U,good B t U,
    raises B U,griffiths B U g,target_maps B U g,fun i p _ ha => divide B U g i p A ha,
    fun i p => compatible B t U i p g A⟩

structure Claims : Prop where
  bundle : SpecializationSheaf.Claims
  mixed : ∀ {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {D : Image P} {l : ℕ}
    {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (_ : Hodge.Decomposition.Graded D.identify B)
    (U : Op X) (g : Op.ring U) (A : KM (D.F.affine U) g), Good B U g A

theorem verified : Claims := ⟨SpecializationSheaf.verified,fun B t U g A => filtered B U g A t⟩

end f4Claims

end
end SharpPeriods.SpecializationFlags
