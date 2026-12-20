module

public import PeriodPureTransfer

@[expose] public section

/-! # The zero-sum plane and its integral dot product -/

noncomputable section
open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureTate
open FiniteHodge RationalHodge
variable (ι:Type) [Fintype ι]

def total:(ι→ℂ) →ₗ[ℂ] ℂ where
  toFun u:=∑i,u i
  map_add' u v:=Finset.sum_add_distrib
  map_smul' z u:=by simp [Finset.mul_sum]

abbrev Plane:=(total ι).ker

theorem dimension:Module.finrank ℂ (Plane ι)= Fintype.card ι-1:=by
  have k:= (total ι).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at k
  cases isEmpty_or_nonempty ι with
  | inl e=>rw [Fintype.card_eq_zero] at k ⊢;change Module.finrank ℂ (total ι).ker=_;omega
  | inr e=>
    have d:(total ι).range=⊤:=LinearMap.range_eq_top.mpr (fun z=>⟨Pi.single e.some z,by simp [total]⟩)
    rw [d,finrank_top,Module.finrank_self] at k
    change Module.finrank ℂ (total ι).ker=_
    omega

end SharpPeriods.PureTate
end

noncomputable section
open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureTate
open FiniteHodge RationalHodge
variable (ι:Type) [Fintype ι]


variable {ι} {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} (h:Hodge.Full L) (f:V→ₗ[ℂ](ι→ℂ))

def form : Bil V := pull (dotProductBilin ℂ ℂ) f

theorem value (u v:V):form f u v=∑i,f u i*f v i:=rfl

theorem positive (inj:Injective f)(k:∀u∈L,∀i,∃n:ℤ,(n:ℂ)=f u i)
    (r:∀u i,f (conjugate h u) i=star (f u i)):Positive h (form f) where
  symmetric u v:=dotProduct_comm (f u) (f v)
  integral u x v y:=by
    rw [value]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨a,ha⟩:=k u x i
    obtain ⟨b,hb⟩:=k v y i
    exact ⟨a*b,(Int.cast_mul _ _).trans (congrArg₂ (·*·) ha hb)⟩
  positive u x:=by
    rw [value]
    have l (i):f u i*f (conjugate h u) i=↑(Complex.normSq (f u i)):=by
      rw [r];exact Complex.mul_conj _
    simp only [l,←Complex.ofReal_sum,Complex.zero_lt_real]
    apply Finset.sum_pos' (fun i _=>Complex.normSq_nonneg _)
    obtain ⟨i,hi⟩:=Function.ne_iff.mp (show f u≠0 from fun a=>x (inj (a.trans (map_zero f).symm)))
    exact ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

end SharpPeriods.PureTate
