module

public import PeriodKashiwaraNumbers.Conjugate
public import PeriodDeligneEffective

@[expose] public section

/-! # Hodge symmetry on each effective weight grade -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimension
open DeligneGeometry DeligneEffective KashiwaraNumbers
variable {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V}
    (M:Mixed L) (e:Effective M)

theorem balance (n:ℤ) : Balanced M.F (M.W (n-1)) (M.W n) n := by
  have := RationalHodge.finite M.full
  exact KashiwaraNumbers.balance M.full _ (M.rational n) (M.rational _) (opposed M.up n (M.opposed n))

include e in
theorem vanishes (n:ℕ) {p:ℤ} (h:n<p) : M.F p ⊓ M.W n=⊥ := by
  induction n with
  | zero => exact e.neutral M false h
  | succ n ih =>
    apply bot_unique
    intro x hx
    have q : -x∈M.flags.flag true (↑(n+1:ℕ)+1-p) ⊓ M.W ↑(n+1:ℕ) := by
      rw [e.flag M _ (by omega),top_inf_eq]
      exact (M.W _).neg_mem hx.2
    have v := (M.opposed (↑(n+1:ℕ))).disjoint false p x hx (-x) q
      (by rw [add_neg_cancel];exact Submodule.zero_mem _)
    rw [show (↑(n+1:ℕ):ℤ)-1=n by omega] at v
    exact (ih (by omega)).le ⟨hx.1,v⟩

abbrev amount (n:ℕ) (j:Fin n) : ℤ := jump (M.W ((n:ℤ)-1)) (M.W n) (M.F (j.val+1))

theorem double (n:ℕ) : 2*∑j,amount M n j=(n:ℤ)*(dim (M.W n)-dim (M.W ((n:ℤ)-1))) := by
  have h (j:Fin n) : amount M n j + amount M n j.rev = dim (M.W n)-dim (M.W ((n:ℤ)-1)) := by
    have x : (j.rev.val:ℤ)+1=(n:ℤ)+1-(j.val+1) := by
      change (↑(n-(j.val+1)):ℤ)+1=_
      omega
    unfold amount
    rw [x]
    exact balance M _ _
  have a : ∑j:Fin n,amount M n j.rev=∑j,amount M n j := Equiv.sum_comp Fin.revPerm _
  have b : ∑j:Fin n,(amount M n j+amount M n j.rev)=∑_:Fin n,(dim (M.W n)-dim (M.W ((n:ℤ)-1))) :=
    Finset.sum_congr rfl (fun j _ => h j)
  simpa only [Finset.sum_add_distrib,a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul] using b

end SharpPeriods.DeligneDimension


end

/-! ## A dimension formula recovering the ranks of both filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimension
open DeligneGeometry DeligneEffective KashiwaraNumbers
variable {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V}
    (M:Mixed L) (e:Effective M)

def joint (n m:ℕ) : ℤ := ∑i:Fin n,dim (M.F (i.val+1) ⊓ M.W m)
def lower (n:ℕ) : ℤ := ∑i:Fin n,dim (M.W i.val)
include e in
theorem rises (n:ℕ) : 2*(joint M (n+1) (n+1)-joint M n n)=
    (n+1:ℤ)*(dim (M.W (n+1))-dim (M.W n)) := by
  have a := double M (n+1)
  unfold amount jump at a
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Finset.sum_sub_distrib] at a
  have g : joint M (n+1) n=joint M n n := by
    unfold joint
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc]
    rw [vanishes M e n (by omega : (n:ℤ)<n+1),show dim (⊥:Submodule ℂ V)=0 by simp [dim],add_zero]
  rw [←g,joint,joint,Nat.cast_add,Nat.cast_one]
  exact a

include e in
theorem cumulative (n:ℕ) : 2*joint M n n+lower M n=n*dim (M.W n) := by
  induction n with
  | zero => simp [joint,lower]
  | succ n ih =>
    have h := rises M e n
    have a : lower M (n+1)=lower M n+dim (M.W n) := Fin.sum_univ_castSucc _
    rw [a,Nat.cast_add,Nat.cast_one]
    linear_combination h+ih

def upper (n:ℕ) : ℤ := ∑i:Fin n,dim (M.F (i.val+1))
include e in
theorem dimension (n:ℕ) (h:M.W n=⊤) : 2*upper M n+lower M n=n*Module.finrank ℂ V := by
  have t := cumulative M e n
  unfold joint at t
  rw [h] at t
  simp only [inf_top_eq,show dim (⊤:Submodule ℂ V)=Module.finrank ℂ V by simp [dim]] at t
  exact t

end SharpPeriods.DeligneDimension


end

/-! ## One-sided bounds on Hodge and weight ranks force equality -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimension
open DeligneGeometry DeligneEffective KashiwaraNumbers
variable {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V}
    (M:Mixed L) (e:Effective M)

variable {U:Type} [AddCommGroup U] [Module ℂ U] {P:Set U}
    (N:Mixed P) (g:Effective N) (k:ℕ) (a:M.W k=⊤) (b:N.W k=⊤)
    (r:Module.finrank ℂ V=Module.finrank ℂ U)

theorem equal {n:ℕ} {f h:Fin n→ℤ} (e:∀i,f i≤h i) (s:∑i,f i=∑i,h i) : ∀i,f i=h i := by
  intro i
  apply le_antisymm (e i)
  by_contra! t
  exact (Finset.sum_lt_sum (fun j _ => e j) ⟨i,Finset.mem_univ _,t⟩).ne s

include e a in
theorem hodge {p:ℤ} (h:k<p) : M.F p=⊥ := by
  simpa only [a,inf_top_eq] using vanishes M e k h

theorem topdim (s:Module.finrank ℂ V=Module.finrank ℂ U) :
    dim (⊤:Submodule ℂ V)=dim (⊤:Submodule ℂ U) := by simp [dim,s]

include e g a b r in
theorem recover (u:∀i:Fin k,dim (M.F (i.val+1))≤dim (N.F (i.val+1)))
    (v:∀i:Fin k,dim (M.W i.val)≤dim (N.W i.val)) :
    (∀p,dim (M.F p)=dim (N.F p)) ∧ (∀p,dim (M.W p)=dim (N.W p)) := by
  have m := dimension M e k a
  have n := dimension N g k b
  rw [r] at m
  have f : upper M k≤upper N k := Finset.sum_le_sum (fun j _ => u j)
  have w : lower M k≤lower N k := Finset.sum_le_sum (fun j _ => v j)
  have z := equal u (show upper M k=upper N k by omega)
  have t := equal v (show lower M k=lower N k by omega)
  constructor
  · intro p
    by_cases h:p≤0
    · rw [show M.F p=⊤ from e.flag M false h,show N.F p=⊤ from g.flag N false h,topdim r]
    by_cases q:k<p
    · rw [hodge M e k a q,hodge N g k b q];simp [dim]
    let i:Fin k := ⟨(p-1).toNat,by omega⟩
    rw [←show (i.val:ℤ)+1=p by change (↑(p-1).toNat:ℤ)+1=p;omega]
    exact z i
  intro p
  by_cases h:p<0
  · rw [e.low M h,g.low N h];simp [dim]
  by_cases q:k≤p
  · rw [top_unique (a.ge.trans (M.up q)),top_unique (b.ge.trans (N.up q)),topdim r]
  let i:Fin k := ⟨p.toNat,by omega⟩
  rw [←show (i.val:ℤ)=p by change (↑p.toNat:ℤ)=p;omega]
  exact t i

include e g in
theorem intersections (w:∀p,dim (M.W p)=dim (N.W p)) (m:ℕ)
    (h:∀i:Fin m,dim (M.F (i.val+1) ⊓ M.W m)≤dim (N.F (i.val+1) ⊓ N.W m)) :
    ∀p,dim (M.F p ⊓ M.W m)=dim (N.F p ⊓ N.W m) := by
  have x := cumulative M e m
  have y := cumulative N g m
  rw [w,show lower M m=lower N m from Finset.sum_congr rfl fun _ _ => w _] at x
  have t := equal h (show joint M m m=joint N m m by omega)
  intro p
  by_cases a:p≤0
  · rw [show M.F p=⊤ from e.flag M false a,show N.F p=⊤ from g.flag N false a,top_inf_eq,top_inf_eq,w]
  by_cases b:m<p
  · rw [vanishes M e m b,vanishes N g m b];simp [dim]
  let i:Fin m := ⟨(p-1).toNat,by omega⟩
  rw [←show (i.val:ℤ)+1=p by change (↑(p-1).toNat:ℤ)+1=p;omega]
  exact t i

end SharpPeriods.DeligneDimension


end

/-! ## Ranks of effective mixed Hodge structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimension
open DeligneGeometry DeligneEffective KashiwaraNumbers
variable {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V}
    (M:Mixed L) (e:Effective M)

structure Claims : Prop where
  symmetry : ∀{V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} (M:Mixed L),Effective M →
    (∀n:ℕ,2*joint M n n+lower M n=n*dim (M.W n)) ∧
    ∀k:ℕ,M.W k=⊤ → 2*upper M k+lower M k=k*Module.finrank ℂ V
  detects : ∀{V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} (M:Mixed L) (N:Mixed P) (k:ℕ),Effective M → Effective N →
    M.W k=⊤ → N.W k=⊤ → Module.finrank ℂ V=Module.finrank ℂ U →
    (∀i:Fin k,dim (M.F (i.val+1))≤dim (N.F (i.val+1))) →
    (∀i:Fin k,dim (M.W i.val)≤dim (N.W i.val)) →
    (∀p,dim (M.F p)=dim (N.F p)) ∧ (∀p,dim (M.W p)=dim (N.W p))
theorem verified : Claims :=
  ⟨fun M e => ⟨cumulative M e,dimension M e⟩,fun M N k e f => recover M e N f k⟩

end SharpPeriods.DeligneDimension
