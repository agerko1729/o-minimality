module

public import PeriodPureBirkhoff.Change

@[expose] public section

/-! # Birkhoff–Grothendieck factorization for complex Laurent polynomial matrices -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureBirkhoff
open Matrix PureCurve LaurentPolynomial
variable {r:Type} [Fintype r] [DecidableEq r]

theorem factor (A:M r L) (h:IsUnit A) :
    ∃(W E:M r P)(d:r→ℤ), IsUnit W ∧ IsUnit E ∧ A*e E=w W*D d:=by
  let P n:=∃V:Stage A,V.W.det.natDegree=n
  have H:∃n,P n:=⟨_,(start A).some,rfl⟩
  obtain ⟨V,v⟩:=Nat.find_spec H
  have t:IsUnit V.W:=by
    by_contra a
    let p:=(V.pivot h a).some
    have e:P p.next.det.natDegree:=⟨p.stage,rfl⟩
    have k:=Nat.find_min' H e
    have l:=p.degree h
    omega
  exact ⟨_,_,_,t,V.right,V.eq⟩

structure Claims:Prop where
  split : ∀{r:Type} [Fintype r] [DecidableEq r] (A:M r L),IsUnit A →
    ∃(W E:M r P)(d:r→ℤ), IsUnit W ∧ IsUnit E ∧ A*e E=w W*D d

theorem verified : Claims:=⟨@factor⟩

end SharpPeriods.PureBirkhoff
