module

public import PeriodMixedFlags.Matrix

@[expose] public section

/-!
# Extending a basis at one fiber over a principal neighborhood
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}
variable (C : Chart D.M) {r : ℕ}

structure Columns (W : Flag P) (C : Chart D.M) where
  size : ℕ
  gen : Fin size → C.sections
  pivot : Fin size → Fin C.r
  allowed : ∀ i,gen i ∈ sections D W C.U.val

namespace Columns
variable {D W C} (B : Columns D W C)

abbrev A := matrix D C B.gen B.pivot
abbrev O := Op.basic C.U B.A.det
abbrev k : B.O ≤ C.U := Op.basic_le ..
abbrev vec (i : Fin B.size) := Stalk.cut D.M B.k (B.gen i)
abbrev v (x : Schemes.Point S) (h : Schemes.origin x ∈ B.O.val) := read D x h ∘ B.vec

theorem good (hx : Schemes.origin x ∈ B.O.val) : LinearIndependent ℂ (B.v x hx) := by
  have h : x ∈ Op.locus C.U := B.k hx
  have he := (MixedStalks.basic x h B.A.det).mp hx
  rw [A,evaluated] at he
  have eq : B.v x hx = read D x (B.k hx) ∘ B.gen := funext fun i => cut D B.k hx _
  rw [eq]
  exact independent _ _ _ he

theorem lower (hx : Schemes.origin x ∈ B.O.val) : B.size ≤ rank W x := by
  have := finite P x
  have he : HodgeFlags.span (B.v x hx) ≤ W x := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem D W).mp (restrict D W B.k (B.allowed i)) _ hx)
  simpa [HodgeFlags.span,finrank_span_eq_card (B.good hx)] using Submodule.finrank_mono he

end Columns

theorem choose (hx : Schemes.origin x ∈ C.U.val) (Q : Submodule C.ring C.sections)
    (h : Q ≤ sections D W C.U.val) (hg : ∀ v ∈ W x,∃ s ∈ Q,read D x hx s = v) :
    ∃ B : Columns D W C,B.size = rank W x ∧ Schemes.origin x ∈ B.O.val ∧ ∀ i,B.gen i ∈ Q := by
  have := finite P x
  let E := Module.finBasis ℂ (W x)
  choose w hw he using fun i => hg _ (E i).prop
  have hi : LinearIndependent ℂ (read D x hx ∘ w) := by
    have eq : read D x hx ∘ w = (W x).subtype ∘ E := funext he
    rw [eq]
    exact E.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (W x).subtype_injective)
  obtain ⟨f,hf⟩ := HodgeFlags.pivot (basis D C hx) _ hi
  refine ⟨⟨_,w,f,fun i => h (hw i)⟩,rfl,?_,hw⟩
  apply (MixedStalks.basic x hx (matrix D C w f).det).mpr
  rwa [evaluated D C w f hx]

end SharpPeriods.MixedFlags
