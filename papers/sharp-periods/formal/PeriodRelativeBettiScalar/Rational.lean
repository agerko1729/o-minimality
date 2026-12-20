module

public import PeriodRelativeBettiScalar.Post
public import PeriodRelativeBetti.Integral

@[expose] public section

/-!
# Rational cohomology inside complex cohomology contains the integral lattice
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Module Set

abbrev castQ : ℚ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom

theorem exists_projection : ∃ t : ℂ →ₗ[ℚ] ℚ, Function.LeftInverse t castQ := by
  let f := castQ.toRatLinearMap
  have he : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr Rat.cast_injective
  obtain ⟨t,ht⟩ := f.exists_leftInverse_of_injective he
  exact ⟨t,fun y => LinearMap.congr_fun ht y⟩

def projectQ := exists_projection.choose

theorem projectQ_cast (x : ℚ) : projectQ (x : ℂ) = x := exists_projection.choose_spec x

variable (P : TopPair.{0}) (k : ℕ)

abbrev rational := V ℚ P k

def embedding : rational P k →ₗ[ℚ] Cohomology P k := (post P k castQ).toRatLinearMap
def retraction : Cohomology P k →ₗ[ℚ] rational P k := (post P k projectQ.toAddMonoidHom).toRatLinearMap

theorem injective : Function.Injective (embedding P k) := post_injective P k castQ Rat.cast_injective

theorem left : Function.LeftInverse (retraction P k) (embedding P k) :=
  post_left P k castQ projectQ.toAddMonoidHom projectQ_cast

theorem eval (u : rational P k) (x : HZ P k) :
    embedding P k u (RelativeBetti.inc P k x) = (u (inc ℚ P k x) : ℂ) := post_apply P k castQ u x

theorem project_eval (z : Cohomology P k) (x : HZ P k) :
    retraction P k z (inc ℚ P k x) = projectQ (z (RelativeBetti.inc P k x)) :=
  post_apply P k projectQ.toAddMonoidHom z x

theorem fixed (z : Cohomology P k)
    (h : ∀ x : HZ P k, ∃ q : ℚ, (q : ℂ) = z (RelativeBetti.inc P k x)) :
    embedding P k (retraction P k z) = z := by
  refine RelativeBetti.ext P k C fun x => ?_
  obtain ⟨q,hq⟩ := h x
  rw [eval,project_eval,← hq,projectQ_cast]

theorem mem (z : Cohomology P k) : z ∈ (embedding P k).range ↔
    ∀ x : HZ P k, ∃ q : ℚ, (q : ℂ) = z (RelativeBetti.inc P k x) :=
  ⟨fun ⟨v,hv⟩ x => ⟨_,(eval P k v x).symm.trans (congrArg (· (RelativeBetti.inc P k x)) hv)⟩,
    fun h => ⟨_,fixed P k z h⟩⟩

theorem contains : lattice P k ⊆ (embedding P k).range := by
  intro z hz
  refine (mem P k z).mpr fun x => ?_
  obtain ⟨n,hn⟩ := hz x
  exact ⟨n,(Rat.cast_intCast _).trans hn⟩

theorem embedding_natural {Q : TopPair.{0}} (f : P ⟶ Q) (z : rational Q k) :
    embedding P k (pull ℚ k f z) = RelativeBetti.pull k f (embedding Q k z) :=
  post_natural P k castQ f z

def fromIntegral : cohom ℤ P k →+ rational P k :=
  (retraction P k).toAddMonoidHom.comp (includeClass P k)

theorem factors (v : cohom ℤ P k) : embedding P k (fromIntegral P k v) = includeClass P k v :=
  fixed P k _ ((mem P k _).mp (contains P k ((image_lattice P k) ▸ mem_range_self v)))

theorem torsion [Module.Finite ℤ (HZ P (k-1))] (v : cohom ℤ P k) :
    fromIntegral P k v = 0 ↔ v ∈ Submodule.torsion ℤ (cohom ℤ P k) := by
  rw [← (injective P k).eq_iff,factors,map_zero,kernel]

end SharpPeriods.RelativeBetti.Scalar
