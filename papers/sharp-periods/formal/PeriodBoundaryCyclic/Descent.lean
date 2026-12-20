module

public import PeriodBoundaryCyclic.Characters
public import PeriodNearby.Translates

@[expose] public section

/-!
# Both half-open conventions for the logarithmic extension
-/

namespace SharpPeriods.BoundaryCyclic

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## The successive lattices on the original disc
-/

section d12layers

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
variable (j:ℤ) (P:Submodule O (Row K r))
theorem scaling (n:ℕ) (x:Row K r) : up e j (X^n • x)=X^(e*n) • up e j x := by
  rw [(up e j).map_smulₛₗ,map_pow]
  have he : (cover e).ring X=X^e := (IsFractionRing.injective O K) (by
    rw [(cover e).square,BoundaryPull.power_parameter,map_pow])
  rw [he,pow_mul]
theorem shift (n:ℕ) (x:Row K r) : X^n • up e (j+n) x=up e j x := by
  ext b
  change X^n • (t^(-(j+(n:ℤ)))*(cover e).field (x b)) = t^(-j)*(cover e).field (x b)
  rw [Algebra.smul_def,map_pow,←mul_assoc,←zpow_natCast,←zpow_add₀ nz,show (n:ℤ)+ -(j+n)= -j by omega]

theorem deeper (n:ℕ) : down e (j+n) P=(lower P (X^n)).comap (up e j) := by
  ext x
  change up e (j+n) x∈P ↔ up e j x∈lower P (X^n)
  rw [←shift e j n]
  constructor
  · exact lower_mem _ _
  rintro ⟨y,hy,he⟩
  change X^n • y = X^n • up e (j+n) x at he
  exact (Nearby.punctured (pow_ne_zero n prime.ne_zero)).1 he ▸ hy
theorem next : down e (j+1) P=(lower P X).comap (up e j) := by
  simpa only [Nat.cast_one,pow_one] using deeper e j P 1
theorem down_le (n:ℕ) : down e (j+n) P≤down e j P := by
  rw [deeper]
  exact Submodule.comap_mono (lower_le _ _)
theorem drop (x:Row K r) : up e (j+e) (X • x)=up e j x := by
  have he := scaling e (j+e) 1 x
  rw [pow_one,mul_one,shift] at he
  exact he

theorem cycle : down e (j+e) P=lower (down e j P) X := by
  ext x
  obtain ⟨y,rfl⟩ := (Nearby.punctured (K:=K) (r:=r) prime.ne_zero).2 x
  change up e (j+e) (X • y)∈P ↔ X • y∈lower (down e j P) X
  rw [drop]
  constructor
  · exact lower_mem (down e j P) X
  rintro ⟨z,hz,he⟩
  change X • z = X • y at he
  exact (Nearby.punctured prime.ne_zero).1 he ▸ hz

theorem down_full (h:Nearby.Full X P) : Nearby.Full X (down e j P) := by
  intro x
  obtain ⟨n,hn⟩ := h (up e j x)
  refine ⟨n,?_⟩
  change up e j (X^n • x)∈P
  rw [scaling,←Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (NeZero.pos e)),pow_add,mul_smul]
  exact P.smul_mem _ hn

theorem clear (i:ℕ) : ∃n k:ℕ,∀x:Row K r,
    move (cover e) (X^n • x)=X^k • X^i • up e j x := by
  let n := i+j.natAbs
  have he := Nat.le_mul_of_pos_left n (NeZero.pos e)
  have hn : 0 ≤ (↑(e*n):ℤ)+j-i := by dsimp only [n] at *;omega
  let k := ((↑(e*n):ℤ)+j-i).toNat
  refine ⟨n,k,fun x=>?_⟩
  have hj : (↑(k+i):ℤ)+ -j=↑(e*n) := by dsimp [k];omega
  rw [←mul_smul,←pow_add]
  ext b
  change (cover e).field (X^n • x b)= X^(k+i) • (t^(-j)*(cover e).field (x b))
  rw [Algebra.smul_def,Algebra.smul_def,map_pow,map_pow,map_mul,map_pow,
    BoundaryPull.power_parameter,←pow_mul,←mul_assoc,←zpow_natCast _ (k+i),←zpow_add₀ nz,hj,zpow_natCast]

theorem down_finite (h:P.FG) : (down e j P).FG := by
  obtain ⟨i,hi⟩ := Nearby.uniform h (fun x _=>full _ x)
  obtain ⟨n,k,hk⟩ := clear (r:=r) e j i
  have he : lower (down e j P) (X^n) ≤ standard r := by
    rintro _ ⟨x,hx,rfl⟩
    apply reflects_standard e
    change move (cover e) (X^n • x)∈standard r
    rw [hk]
    exact (standard r).smul_mem _ (hi (lower_mem _ _ hx))
  exact Submodule.fg_of_fg_map _ (LinearMap.ker_eq_bot.mpr (Nearby.punctured (pow_ne_zero n prime.ne_zero)).1)
    ((finite r).of_le he)

end d12layers

/-!
## The connection on each eigenspace of the deck action
-/

section d12calc

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
theorem euler_zpow (j:ℤ) : euler.op (t^j)=(j:K)*t^j := by
  cases j with
  | ofNat n => simpa using BoundaryPull.euler_pow n
  | negSucc n =>
    let m := n+1
    change euler.op (t^m)⁻¹ = ((Int.negSucc n:ℤ):K)*(t^m)⁻¹
    have he := euler.product (t^m)⁻¹ (t^m)
    have h0 : euler.op (1:K)=0 := by simpa only [map_one] using euler_const 1
    rw [inv_mul_cancel₀ (pow_ne_zero m nz),h0,BoundaryPull.euler_pow] at he
    rw [show ((Int.negSucc n:ℤ):K)= -(m:K) by simp [Int.negSucc_eq,m]]
    apply mul_right_cancel₀ (pow_ne_zero m nz)
    linear_combination -he

theorem move_op (p:Change) (A:Sq K r) (x:Row K r) :
    operator (p.apply A) (move p x)=p.speed • move p (operator A x) := by
  ext b
  change euler.op (p.field (x b)) + ∑i,p.field (x i)*(p.speed*p.field (A i b)) =
    p.speed*p.field (euler.op (x b) + ∑i,x i*A i b)
  rw [p.chain,map_add,mul_add,map_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,mul_left_comm]

theorem up_op (j:ℤ) (A:Sq K r) (x:Row K r) :
    operator ((cover e).apply A) (up e j x)=(e:K) • up e j (operator A x) - (j:K) • up e j x := by
  change operator _ (t^(-j) • move (cover e) x)=(e:K) • t^(-j) • move (cover e) (operator A x) -
    (j:K) • t^(-j) • move (cover e) x
  rw [BoundaryLattice.product,euler_zpow,move_op,BoundaryPull.power_speed,Int.cast_neg,
    mul_smul,neg_smul,smul_comm (t^(-j)) (e:K),sub_eq_add_neg,add_comm]

end d12calc

/-!
## Residue exponents under weighted descent
-/

section d12run

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
variable (j:ℤ) (A:Sq K r)
local notation "D" => connection (Change.apply (cover e) A)
local notation "E" => connection A
abbrev label (b:ℚ) : ℚ := (b+j)/e

theorem up_step (b:ℚ) (x:Row K r) :
    up e j ((E).step (label e j b) x) = (D).constants (e:ℚ)⁻¹ • (D).step b (up e j x) := by
  have he (a:ℚ) : (cover e).ring ((E).constants a)=(D).constants a :=
    DFunLike.congr_fun (Subsingleton.elim ((cover e).ring.comp (E).constants) (D).constants) a
  have hj : (D).op (up e j x)=(D).constants e • up e j ((E).op x) - (D).constants j • up e j x := by
    rw [←IsScalarTower.algebraMap_smul K,←IsScalarTower.algebraMap_smul K ((D).constants j),
      map_natCast,map_natCast,map_intCast,map_intCast]
    exact up_op e j A x
  rw [EulerOp.apply_step,EulerOp.apply_step,map_sub,(up e j).map_smulₛₗ,he,hj,sub_sub,
    ←add_smul,←map_add,smul_sub,smul_smul,smul_smul,←map_mul,←map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne e)),map_one,one_smul,label,div_eq_inv_mul,add_comm b]

theorem up_run (q:List ℚ) (x:Row K r) :
    up e j ((E).run (q.map (label e j)) x) = (D).constants ((e:ℚ)⁻¹ ^ q.length) • (D).run q (up e j x) := by
  induction q generalizing x with
  | nil => simp [EulerOp.run]
  | cons b q ih =>
    rw [List.map_cons,EulerOp.run,AddMonoidHom.comp_apply,ih,up_step,Nearby.run_constant,smul_smul,
      ←map_mul,←pow_succ,EulerOp.run,AddMonoidHom.comp_apply,List.length_cons]

theorem claimed (q:List ℚ) (h:∀x∈q,x=0) (m:ℕ) {y:ℚ} (hy:y∈Nearby.translates q m) :
    ∃i<m,(i:ℚ)=y := by
  induction m with
  | zero=>simp [Nearby.translates] at hy
  | succ m ih=>
    rcases List.mem_append.mp hy with hh|hh
    · obtain ⟨i,hi,he⟩ := ih hh
      exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hh
    exact ⟨m,Nat.lt_succ_self _,by rw [←he,h b hb,zero_add]⟩

theorem normal {P:Submodule O (Row K r)} (h:BoundaryPull.Nil ((cover e).apply A) P) (S:Set ℚ)
    (hs:∀i:ℕ,i<e→label e j i∈S) : Normal E S (down e j P) := by
  obtain ⟨q,hq,ht⟩ := h.tame
  refine ⟨down_finite e j P h.finite,down_full e j P h.full,
    (Nearby.translates q e).map (label e j),?_,?_,?_⟩
  · intro b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,rfl⟩ := claimed q hq e hy
    exact hs i hi
  · intro x hx
    have hv : (E).step (label e j 0) x ∈ down e j P := by
      change up e j _∈P
      rw [up_step]
      exact P.smul_mem _ ((D).step_mem ht.stable 0 hx)
    rw [EulerOp.apply_step] at hv
    exact ((down e j P).sub_mem_iff_left ((down e j P).smul_mem _ hx)).mp hv
  intro x hx
  change (E).run _ x ∈lower (down e j P) X
  rw [←cycle,deeper]
  change up e j _∈lower P (X^e)
  rw [up_run]
  exact (lower P (X^e)).smul_mem _ (Nearby.translated ht e hx)

end d12run

/-!
## Both half-open conventions for the logarithmic extension
-/

section d12interval

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
abbrev start (a:ℚ) : ℤ := ⌈a*e⌉
abbrev following (a:ℚ) : ℤ := ⌊a*e⌋+1
theorem ico (a:ℚ) (i:ℕ) (hi:i<e) : label e (start e a) i ∈ Ico a (a+1) := by
  have he : (0:ℚ)<e := by exact_mod_cast NeZero.pos e
  have hu : (i:ℚ)+1≤e := by exact_mod_cast hi
  have hv : (0:ℚ) ≤ i := Nat.cast_nonneg _
  change a≤((i:ℚ)+⌈a*e⌉)/e ∧ ((i:ℚ)+⌈a*e⌉)/e<a+1
  rw [le_div_iff₀ he,div_lt_iff₀ he]
  constructor
  · linarith [Int.le_ceil (a*e)]
  linarith [Int.ceil_lt_add_one (a*e)]
theorem ioc (a:ℚ) (i:ℕ) (hi:i<e) : label e (following e a) i ∈ Ioc a (a+1) := by
  have he : (0:ℚ)<e := by exact_mod_cast NeZero.pos e
  have hu : (i:ℚ)+1≤e := by exact_mod_cast hi
  have hv : (0:ℚ) ≤ i := Nat.cast_nonneg _
  unfold label following
  rw [mem_Ioc,lt_div_iff₀ he,div_le_iff₀ he,Int.cast_add,Int.cast_one]
  constructor
  · linarith [Int.lt_floor_add_one (a*e)]
  linarith [Int.floor_le (a*e)]

theorem indexed (j:ℤ) : start e ((j:ℚ)/e)=j := by
  rw [start,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne e)),Int.ceil_intCast]

theorem closed_open {A:Sq K r} {P:Submodule O (Row K r)} (h:BoundaryPull.Nil ((cover e).apply A) P) (a:ℚ) :
    Normal (connection A) (Ico a (a+1)) (down e (start e a) P) := normal e _ A h _ (ico e a)
theorem open_closed {A:Sq K r} {P:Submodule O (Row K r)} (h:BoundaryPull.Nil ((cover e).apply A) P) (a:ℚ) :
    Normal (connection A) (Ioc a (a+1)) (down e (following e a) P) := normal e _ A h _ (ioc e a)

end d12interval

end
end SharpPeriods.BoundaryCyclic
