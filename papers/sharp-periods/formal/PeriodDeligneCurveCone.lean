module

public import PeriodDeligneCurveCoordinates

@[expose] public section

/-! # Homogeneous relations along the rational parameter -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCone
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates
open PureCone
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ} (q:Fin m→L)
  (I:Ideal (PureCone.Ring q)) [I.IsPrime]
variable {n:ℕ}
theorem pow (a:Fin m) (k:ℕ) : point q a^k∈grading q k := by
  simpa using SetLike.pow_mem_graded k (homogeneous q a)

theorem edge (a b j:Fin m) (ha:q a=1) (hb:q b=z^n) (k:ℕ) (t:k≤n) (u:q j=z^k) :
    point q j^n=point q a^(n-k)*point q b^k := by
  have w := SetLike.mul_mem_graded (pow q a (n-k)) (pow q b k)
  rw [Nat.sub_add_cancel t] at w
  apply PureCone.ext q (pow q j n) w
  rw [map_mul,map_pow,map_pow,map_pow,evaluate,evaluate,evaluate,u,ha,hb,one_pow,one_mul,
    ←pow_mul,←pow_mul,Nat.mul_comm]

theorem between (a b j:Fin m) (ha:q a=1) (hb:q b=z^n) (k:ℕ) (t:k≤n) (u:q j=z^k)
    (hn:0<n) (s:point q a∈I) (r:point q b∈I) : point q j∈I := by
  apply Ideal.IsPrime.mem_of_pow_mem (inferInstance:I.IsPrime) n
  rw [edge q a b j ha hb k t u]
  cases k with
  | zero => simpa using I.pow_mem_of_mem s n hn
  | succ k => exact I.mul_mem_left _ (I.pow_mem_of_mem r (k+1) (Nat.succ_pos _))

def Sources (z:L) (n:ℕ) (v:L) := ∀k≤n,∃i,q i=v*z^k ∧ point q i∈I
omit [I.IsPrime] in
theorem coeff {v:L} (s:Sources q I z n v) {c:L} (u:c∈powers z n) :
    ∃y:PureCone.Ring q,y∈grading q 1 ∧ y∈I ∧ ev q y=v*c := by
  induction u using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k,t,rfl⟩ := h
    obtain ⟨i,a,b⟩ := s k t
    exact ⟨_,homogeneous q i,b,(evaluate q i).trans a⟩
  | zero => exact ⟨0,Submodule.zero_mem _,I.zero_mem,by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨x,m,v,h⟩ := a
    obtain ⟨y,n,w,t⟩ := b
    exact ⟨x+y,Submodule.add_mem _ m n,I.add_mem v w,by rw [map_add,h,t,mul_add]⟩
  | smul k x _ a =>
    obtain ⟨y,n,w,t⟩ := a
    exact ⟨k • y,Submodule.smul_mem _ _ n,(I.restrictScalars ℂ).smul_mem _ w,
      by rw [map_smul,t,mul_smul_comm]⟩
end SharpPeriods.DeligneCurveCone


end

/-! ## Lifting each monic equation to a homogeneous equation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCone
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates
open PureCone
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ} (q:Fin m→L)
  (I:Ideal (PureCone.Ring q)) [I.IsPrime]
variable {n:ℕ}
theorem monic (a j:Fin m) (ha:q a≠0) (s:Sources q I z n (q a))
    (u:Bounded z n (q j/q a)) : point q j∈I := by
  obtain ⟨k,_,c,d,t⟩ := u
  choose g hg hi e using fun i => coeff q I s (d i)
  let H : Fin k→PureCone.Ring q := fun i => g i*point q a^(k-(i.val+1))*point q j^i.val
  have r (i) : H i∈grading q k := by
    have t := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hg i) (pow q a (k-(i.val+1)))) (pow q j i.val)
    rw [show 1+(k-(i.val+1))+i.val=k by have := i.isLt;omega] at t
    exact t
  have E : point q j^k=∑i,H i := by
    apply PureCone.ext q (pow q j k) (Submodule.sum_mem _ fun i _ => r i)
    rw [map_pow,evaluate,map_sum,show q j^k=(q j/q a)^k*q a^k by rw [←mul_pow,div_mul_cancel₀ _ ha],t,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have p : q a^k=q a^(k-(i.val+1)) * (q a^i.val * q a) := by
      rw [←pow_succ,←pow_add,Nat.sub_add_cancel i.isLt]
    simp only [H,map_mul,map_pow,evaluate,e,p,div_pow]
    field_simp
  apply Ideal.IsPrime.mem_of_pow_mem (inferInstance:I.IsPrime) k
  rw [E]
  exact I.sum_mem (fun i _ => I.mul_mem_right _ (I.mul_mem_right _ (hi i)))
end SharpPeriods.DeligneCurveCone


end

/-! ## The two affine patches cover the entire projective scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCone
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates
open PureCone
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ} (q:Fin m→L)
  (I:Ideal (PureCone.Ring q)) [I.IsPrime]
variable (S:System z)
abbrev left := (S.all 0 (Nat.zero_le _)).choose
abbrev right := (S.all S.N le_rfl).choose
theorem first : S.q (left S)=1 := (S.all 0 (Nat.zero_le _)).choose_spec.trans (pow_zero _)
theorem last : S.q (right S)=z^S.N := (S.all S.N le_rfl).choose_spec

theorem irrelevant (e:z≠0) (J:Ideal (PureCone.Ring S.q)) [J.IsPrime]
    (u:point S.q (left S)∈J) (v:point S.q (right S)∈J) (i:Fin S.m) : point S.q i∈J := by
  have h (k) (w:k≤S.N) : ∃j,S.q j=z^k ∧ point S.q j∈J := by
    obtain ⟨j,r⟩ := S.all k w
    exact ⟨j,r,between _ _ _ _ _ (first S) (last S) k w r S.positive u v⟩
  rcases S.equation i with t|t
  · apply monic S.q J (left S) i (by rw [first];exact one_ne_zero)
      (z:=z) (n:=S.N)
    · rw [first]
      exact fun k w => by simpa using h k w
    rwa [first,div_one]
  apply monic S.q J (right S) i (by rw [last];exact pow_ne_zero _ e)
    (z:=z⁻¹) (n:=S.N)
  · intro k w
    rw [last,inv_pow,←pow_sub₀ z e w]
    exact h _ (Nat.sub_le ..)
  rwa [last]

abbrev scheme := PureProj.space (grading S.q)
abbrev openAt (j:Fin S.m) := AlgebraicGeometry.Proj.basicOpen (grading S.q) (point S.q j)
theorem cover (e:z≠0) (x:(scheme S).left) : x∈openAt S (left S) ∨ x∈openAt S (right S) := by
  have p : x∈⨆i,openAt S i := by
    unfold openAt;rw [SmoothProj.original_cover _ _ (homogeneous S.q) (onto S.q)];trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp p
  change point S.q j∉x.asHomogeneousIdeal.toIdeal at hj
  change point S.q (left S)∉x.asHomogeneousIdeal.toIdeal ∨ point S.q (right S)∉x.asHomogeneousIdeal.toIdeal
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  by_contra! h
  exact hj (irrelevant S e x.asHomogeneousIdeal.toIdeal h.1 h.2 j)

structure Claims : Prop where
  covering : ∀(L:Type) [Field L] [Algebra ℂ L] (z:L) (S:System z),z≠0 →
    ∀x:(scheme S).left,x∈openAt S (left S) ∨ x∈openAt S (right S)
theorem verified : Claims := ⟨@cover⟩
end SharpPeriods.DeligneCurveCone
