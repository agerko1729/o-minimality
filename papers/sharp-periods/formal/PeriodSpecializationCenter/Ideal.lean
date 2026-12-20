module

public import PeriodSpecializationCenter.Polynomial

@[expose] public section

/-!
# The ideal of Frobenius relations
-/

namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth Function

set_option autoImplicit false

noncomputable section

/-!
## Relations depend only on the polynomial
-/

section cVanish

open scoped Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M}
  {s t : Expr K (Symbol n)}

theorem Vanishes.congr (h : Vanishes P s) (he : s.poly = t.poly) : Vanishes P t := by
  intro v
  obtain ⟨L,hl⟩ := h v
  obtain ⟨J,hc,hv,hj⟩ := collect P (s.coeffs ∪ t.coeffs) {v} {L}
  have hs : s.defined J.R := fun a ha => hc a (Finset.mem_union_left _ ha)
  have ht : t.defined J.R := fun a ha => hc a (Finset.mem_union_right _ ha)
  let x : J.L := ⟨v,hv _ (Finset.mem_singleton_self _)⟩
  refine ⟨J,hl.mono fun p h' hp => (Reduction.vanishes J.stable p ht x).mp ?_⟩
  rw [← Reduction.equal J.stable p hp hs ht he]
  obtain ⟨w,hw,ew⟩ := h' hp
  exact (Reduction.vanishes J.stable p hs x).mpr ⟨w,(hj L (by simp)).2 hw,ew⟩

theorem Vanishes.add (h : Vanishes P s) (g : Vanishes P t) : Vanishes P (s.add t) := by
  intro v
  obtain ⟨L,hl⟩ := h v
  obtain ⟨J,hj⟩ := g v
  obtain ⟨Q,_,_,hq⟩ := collect P ∅ ∅ {L,J}
  refine ⟨Q,(hl.and hj).mono fun p hp hpr => ?_⟩
  obtain ⟨w,hw,he⟩ := hp.1 hpr
  obtain ⟨u,hu,hf⟩ := hp.2 hpr
  refine ⟨w+u,Q.L.add_mem ((hq L (by simp)).2 hw) ((hq J (by simp)).2 hu),?_⟩
  rw [Expr.op,LinearMap.add_apply,he,hf,nsmul_add]

theorem Vanishes.left (s : Expr K (Symbol n)) (h : Vanishes P t) : Vanishes P (s.mul t) := by
  intro v
  obtain ⟨L,hl⟩ := h v
  obtain ⟨J,hc,_,hj⟩ := collect P s.coeffs ∅ {L}
  refine ⟨J,hl.mono fun p hp hpr => ?_⟩
  obtain ⟨w,hw,he⟩ := hp hpr
  exact ⟨s.op P.action p w,J.op hc p ((hj L (by simp)).2 hw),by rw [Expr.op,Module.End.mul_apply,he,map_nsmul]⟩

theorem Vanishes.zero : Vanishes P (.C 0) := by
  obtain ⟨J,_⟩ := collect P ∅ ∅ ∅
  exact fun _ => ⟨J,Filter.Eventually.of_forall fun p hp => ⟨0,J.L.zero_mem,by simp [Expr.op,hp.ne_zero]⟩⟩

end cVanish

/-!
## The ideal of Frobenius relations
-/

section cIdeal

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)

def ideal : Ideal (MvPolynomial (Symbol n) K) where
  carrier := {f | ∃ s, Vanishes P s ∧ s.poly = f}
  zero_mem' := ⟨.C 0,Vanishes.zero,by simp [Expr.poly]⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s.add t,hs.add ht,rfl⟩
  smul_mem' := by
    rintro a _ ⟨t,ht,rfl⟩
    obtain ⟨s,rfl⟩ := Expr.surjective a
    exact ⟨s.mul t,ht.left s,rfl⟩

theorem mem_ideal (s : Expr K (Symbol n)) : s.poly ∈ ideal P ↔ Vanishes P s :=
  ⟨fun ⟨_,h,he⟩ => h.congr he,fun h => ⟨s,h,rfl⟩⟩

theorem criterion_iff : Criterion P ↔ ∀ e : Fin (n+1) → Symbol n,
    ∃ (f : MvPolynomial (Fin (n+1)) K) (k : ℕ), f ≠ 0 ∧
      MvPolynomial.IsWeightedHomogeneous (weight ∘ e) f k ∧ MvPolynomial.rename e f ∈ ideal P := by
  unfold Criterion
  constructor
  · intro h e
    obtain ⟨s,k,hs,hk,he⟩ := h e
    exact ⟨s.poly,k,hs,hk,by rwa [← Expr.poly_rename,mem_ideal]⟩
  · intro h e
    obtain ⟨f,k,hf,hk,he⟩ := h e
    obtain ⟨s,rfl⟩ := Expr.surjective f
    exact ⟨s,k,hf,hk,by rwa [← mem_ideal,Expr.poly_rename]⟩

end cIdeal

end
end SharpPeriods.SpecializationCenter
