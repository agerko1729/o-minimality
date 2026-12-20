module

public import PeriodPureResidues.Balance

@[expose] public section

/-! # The sum of all meridian periods on a compact curve -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

variable [CompactSpace X] [T2Space X]
theorem real_sum (h:ClosedIn (W M) f):∑i∈M,(coeff S f i).re=0:=by
  let a:=re ∘ coeff S f
  have p:∀i∉M,a i=0:=fun _ v=>by simp [a,coeff,v]
  obtain ⟨t,k⟩:=potential S h
  obtain ⟨J,⟨w⟩⟩:=partition S
  obtain ⟨q,e,v⟩:=smooth S p k w
  obtain ⟨r,d,l⟩:=uniform S J
  exact balance S p e v d l w

theorem sum (h:ClosedIn (W M) f):∑i∈M,coeff S f i=0:=by
  have p:ClosedIn (W M) (I • f):=by
    intro σ k
    have e:=h σ k
    rw [three] at e ⊢
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination I*e
  have v (i):coeff S (I • f) i=I*coeff S f i:=by
    by_cases b:i∈M <;>simp [coeff,Disk.coeff,b,mul_div_assoc]
  have t:=real_sum S p
  simp only [v,I_mul_re,Finset.sum_neg_distrib,neg_eq_zero] at t
  apply Complex.ext
  · simpa using real_sum S h
  simpa using t

theorem total (u:PureMarks.H M):∑i,S.periods u i=0:=by
  let f:=Disk.representative u
  have h:=Disk.represents u
  have e (j:M):S.periods u j=coeff S f j*Disk.unitPeriod:=by
    rw [S.eval h,coeff,ite_eq_left j.prop,Disk.coeff,div_mul_cancel₀ _ Disk.unitPeriod_ne_zero]
  simp only [e,←Finset.sum_mul,Finset.sum_coe_sort]
  rw [sum S (closed_iff.mpr h.closed),zero_mul]

structure Claims :Prop where
  total : ∀ {X:TopCat.{0}}[CompactSpace X][T2Space X]{A:Atlas X}{M:Finset X}
    (S:PureMarks.System A M)(u:PureMarks.H M),∑i,S.periods u i=0
  residue : ∀ {X:TopCat.{0}}[CompactSpace X][T2Space X]{A:Atlas X}{M:Finset X}
    (S:PureMarks.System A M)(f:Raw X 1),ClosedIn (W M) f →∑i∈M,coeff S f i=0

theorem verified :Claims where
  total S u:=total S u
  residue S _ h:=sum S h

end SharpPeriods.PureResidues
