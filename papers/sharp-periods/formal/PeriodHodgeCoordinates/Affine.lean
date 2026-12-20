module

public import PeriodHodgeCoordinates.Sheets

@[expose] public section

/-!
# Clearing the denominators of a definable field of analytic ratios
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}

theorem clear {ι : Type} [Fintype ι] (v : ι → V n → ℂ) (h : ∀ i,Fraction (v i)) :
    ∃ (q : Poly n) (A : ι → Poly n),q ≠ 0 ∧ ∀ᶠ z in generic n,
      ∀ i,MvPolynomial.eval z q * v i z = MvPolynomial.eval z (A i) := by
  choose a b hb he using h
  let q := ∏ i,b i
  have hd (i) : b i ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using hd
  refine ⟨q,fun i => c i * a i,Finset.prod_ne_zero_iff.mpr fun i _ => hb i,?_⟩
  filter_upwards [eventually_all.mpr he] with y hy i
  rw [hc i,map_mul,map_mul,← hy i]
  ring

theorem numerators (ht : (read t).toRingHom.Etale) {E : AffineRings.Affine R}
    {ι : Type} [Fintype ι] (g : ι → Pt R → ℂ)
    (hd : ∀ i,RationalSections.Defined E (g i)) (ha : ∀ i,Ratio t (g i)) :
    ∃ (q : Poly n) (b : ι → R),q ≠ 0 ∧ ∀ᶠ z in generic n,∀ (x : Pt R),coords t x = z →
      ∀ i,x (read t q) * g i x = x (b i) := by
  obtain ⟨T⟩ := table t ht
  let v := fun (p : ι × Fin T.m) y => T.coeff (g p.1) y p.2
  have hv (p) : Fraction (v p) := fractions T.ne ((hd p.1).coeff T p.2) (coeff T (ha p.1) p.2)
  obtain ⟨q,A,hq,hv⟩ := clear v hv
  refine ⟨q,fun i => ∑ j,read t (A (i,j)) * T.b j,hq,?_⟩
  filter_upwards [hv,principal_eval _ _ T.ne] with z hz hy x hx i
  rw [← T.represents (g i) hy x hx,Table.expansion,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,map_mul,RationalEtale.value,RationalEtale.value,hx]
  exact congrArg (· * x (T.b j)) (hz (i,j))

theorem determine {a b : V n → ℂ} {z : V n} (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    {P : V n → Prop} (h : ∀ᶠ y in generic n,P y) (he : ∀ᶠ y in 𝓝 z,P y → a y = b y) : a z = b z := by
  by_contra hn
  have hu := (ha.sub hb).eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨x,hx,hy,hz⟩ := ((mem_closure_iff_frequently.mp (thick n _ h z)).and_eventually (he.and hu)).exists
  exact hz (sub_eq_zero.mpr (hy hx))

end SharpPeriods.HodgeCoordinates
