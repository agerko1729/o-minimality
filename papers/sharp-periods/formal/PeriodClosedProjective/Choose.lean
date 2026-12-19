module

public import PeriodClosedProjective.Pullback
public import PeriodProjectivePair.Products
public import PeriodSmoothProjective.Scheme

@[expose] public section

/-!
# Choosing projective coordinates compatible with abstract closed immersions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory

variable {J ι K R : Type} [Field K] [LinearOrder ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} (h : Proj.Standard K p 𝒜)

variable {Y : J → Scheme} (f : ∀ j, Y j ⟶ AlgebraicGeometry.Proj 𝒜)
  [∀ j, IsClosedImmersion (f j)]

def old (j : J) (i : ι) := chart (f j) (toAffine 𝒜 p h i)

def Adapted (C : Cover K p) :=
  ∀ j a, Pair.Good K ((old h f j (C.owner a)).proj (K := K) (value p (C.owner a) (C.form a)))

variable [AlgebraicGeometry.Smooth (structureMap 𝒜)]
  [∀ j, AlgebraicGeometry.Smooth (f j ≫ structureMap 𝒜)] [Fintype J]

/-- On each original affine chart the good functions on all the
closed subschemes and the ambient scheme jointly generate the unit
ideal. The empty inverse image is allowed. -/
theorem patches (i : ι) :
    ∃ s : Finset (Ring K p i), Ideal.span (s : Set (Ring K p i)) = ⊤ ∧
      ∀ x ∈ s, Pair.Good K x ∧ ∀ j, Pair.Good K ((old h f j i).proj (K := K) x) := by
  classical
  let S := Ring K p i
  let u (j : J) := (old h f j i).proj (K := K)
  have : Algebra.Smooth K S := scheme_smooth 𝒜 p h i
  have hs (j : J) : Algebra.Smooth K (old h f j i).ring :=
    (old h f j i).smooth (structureMap 𝒜) (toAffine_base 𝒜 p h i)
  obtain ⟨v,hv,hw⟩ := Pair.common_opens u (fun _ => Ideal.Quotient.mk_surjective) hs
  let P := {x : S | Pair.Good K x ∧ ∀ j, Pair.Good K (u j x)}
  have hp : Ideal.span P = ⊤ := by
    apply Pair.joint (Pair.good_preimage (AlgHom.id K S) Function.surjective_id) hv
    intro a ha b hb
    refine ⟨Pair.Good.product ha b,fun j => ?_⟩
    rw [map_mul,mul_comm]
    exact (hw b hb j).product _
  obtain ⟨w,h₁,h₂⟩ := (Ideal.span_eq_top_iff_finite P).mp hp
  exact ⟨w,h₂,fun _ hx => h₁ hx⟩

theorem adapted_exists [Fintype ι] : ∃ C : Cover K p, Adapted h f C := by
  classical
  choose s hs hf using patches h f
  let B := Σ i, ↥(s i)
  choose n hn using fun b : B => pad p b.1 b.2.val
  let d := Finset.univ.sup n + 1
  have hd (b : B) : n b < d := Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ b))
  choose q hq hu hv using fun b : B => hn b d (hd b)
  have hc (i : ι) : Ideal.span {x : Ring K p i | ∃ b : B, b.1 = i ∧ value p i (q b) = x} = ⊤ := by
    apply top_unique
    rw [← hs i]
    exact Ideal.span_mono (fun x hx => ⟨⟨i,⟨x,hx⟩⟩,rfl,hv ⟨i,⟨x,hx⟩⟩⟩)
  have hg (b : B) : Pair.Good K (value p b.1 (q b)) := by
    rw [hv]
    exact (hf b.1 _ b.2.prop).1
  refine ⟨⟨B,inferInstance,Sigma.fst,d,q,hq,hu,hc,hg⟩,?_⟩
  change ∀ j (b : B), Pair.Good K ((old h f j b.1).proj (K := K) (value p b.1 (q b)))
  intro j b
  rw [hv]
  exact (hf b.1 _ b.2.prop).2 j

end SharpPeriods.SmoothProj.Closed
