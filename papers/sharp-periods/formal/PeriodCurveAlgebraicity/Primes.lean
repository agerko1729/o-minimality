module

public import PeriodCurveAlgebraicity.Coordinates

@[expose] public section

/-!
# Every prime over a tame path has transcendence degree at most one
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false
open scoped AffineRings

variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem lifts (g:A →ₐ[ℂ] B) (I:Ideal A) [I.IsPrime] (h:RingHom.ker g≤I) :
    ∃J:Ideal B,J.IsPrime ∧ RingHom.ker ((Ideal.Quotient.mkₐ ℂ J).comp g)≤I := by
  let S := I.primeCompl.map g.toMonoidHom
  have d : Disjoint ((⊥:Ideal B):Set B) (S:Set B) := by
    apply Set.disjoint_left.mpr
    rintro _ z ⟨a,p,rfl⟩
    exact p (h z)
  obtain ⟨J,p,_,q⟩ := Ideal.exists_le_prime_disjoint (⊥:Ideal B) S d
  refine ⟨J,p,fun x z => ?_⟩
  by_contra b
  exact Set.disjoint_left.mp q (Ideal.Quotient.eq_zero_iff_mem.mp z) ⟨x,b,rfl⟩

theorem smaller (g : A →ₐ[ℂ] B) (I:Ideal A) (h:RingHom.ker g≤I) (W:Subalgebra ℂ B) (a:g.range≤W) :
    Algebra.trdeg ℂ (A ⧸ I)≤Algebra.trdeg ℂ W := by
  let f := Ideal.Quotient.factorₐ ℂ h
  let t := (Subalgebra.inclusion a).comp (Ideal.quotientKerEquivRange g).toAlgHom
  exact (trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective h)).trans
    (trdeg_le_of_injective t ((Subalgebra.inclusion_injective a).comp (Ideal.quotientKerEquivRange g).injective))

theorem path (E:Emb A) {σ:Simp (Pt A) 1} (s:σ∈tame (frame E).map 1)
    (I:Ideal A) [I.IsPrime] (h:RingHom.ker (functions σ)≤I) : Algebra.trdeg ℂ (A ⧸ I)≤1 := by
  obtain ⟨J,p,v⟩ := lifts (functions σ) I h
  have := p
  let f := Ideal.Quotient.mkₐ ℂ J
  exact (smaller _ I v _ (all_functions E s f)).trans (size _)


end SharpPeriods.CurveAlgebraicity
