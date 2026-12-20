module

public import PeriodBoundaryCyclic.Theorem

@[expose] public section

/-!
# Canonicity and the precise existence criterion
-/

namespace SharpPeriods.BoundaryV

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Discrete specialization of an analytic meromorphic connection
-/

section d15grid

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
/-- The integer step j corresponds to a left-module index of 1+j/e. -/
structure Grid (A:Sq K r) (e:ℕ) where
  term : ℤ → Submodule O (Row K r)
  finite : ∀j,(term j).FG
  full : ∀j,Nearby.Full X (term j)
  decreasing : Antitone term
  cycle : ∀j,term (j+e) = lower (term j) X
  stable : ∀j,(connection A).Stable (term j)
  nil : ∀j:ℤ,∃b:ℕ,MapsTo ((connection A).run (List.replicate b ((j:ℚ)/e))) (term j) (term (j+1))

theorem one_step (h:Nil ((cover e).apply A) P) :
    ∃n:ℕ,∀j:ℤ,MapsTo ((connection A).run (List.replicate n ((j:ℚ)/e))) (down e j P) (down e (j+1) P) := by
  obtain ⟨q,hq,ht⟩ := h.tame
  refine ⟨q.length,fun j x hx=>?_⟩
  have he : q.map (label e j)=List.replicate q.length ((j:ℚ)/e) := by
    have hh : q.map (label e j)=q.map (fun _=>((j:ℚ)/e)) := by
      apply List.map_congr_left
      intro a ha
      rw [show a=0 from hq a ha,label,zero_add]
    simpa using hh
  rw [BoundaryCyclic.next,←he]
  change up e j _∈lower P X
  rw [BoundaryCyclic.up_run]
  exact (lower P X).smul_mem _ (ht.factors hx)

def descend (h:Nil ((cover e).apply A) P) : Grid A e where
  term j := down e j P
  finite j := BoundaryCyclic.down_finite e j P h.finite
  full j := BoundaryCyclic.down_full e j P h.full
  decreasing := antitone_int_of_succ_le fun j=>by
    simpa only [Nat.cast_one] using BoundaryCyclic.down_le e j P 1
  cycle j := BoundaryCyclic.cycle e j P
  stable j := (BoundaryCyclic.normal e j A h univ (fun _ _=>mem_univ _)).tame.stable
  nil j := ⟨(one_step h).choose,(one_step h).choose_spec j⟩

namespace Grid
omit [NeZero e]
variable (G:Grid A e)
theorem steps (j:ℤ) (m:ℕ) : ∃q:List ℚ,(∀b∈q,∃i:ℕ,i<m ∧ b=label e j i) ∧
    MapsTo ((connection A).run q) (G.term j) (G.term (j+m)) := by
  induction m with
  | zero=>exact ⟨[],by simp,by rw [Nat.cast_zero,add_zero];exact fun _ hx=>hx⟩
  | succ m ih=>
    obtain ⟨q,hq,ht⟩ := ih
    obtain ⟨b,hb⟩ := G.nil (j+m)
    refine ⟨q++List.replicate b (((j+m:ℤ):ℚ)/e),?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨i,hi,rfl⟩ := hq a ha
        exact ⟨i,Nat.lt_succ_of_lt hi,rfl⟩
      refine ⟨m,Nat.lt_succ_self _,?_⟩
      rw [List.eq_of_mem_replicate ha,label,Int.cast_add,Int.cast_natCast,add_comm]
    intro x hx
    rw [EulerOp.run_append,Nat.cast_succ,←add_assoc]
    exact hb (ht hx)

theorem normal (j:ℤ) (I:Set ℚ) (hi:∀i:ℕ,i<e→label e j i∈I) :
    Normal (connection A) I (G.term j) := by
  obtain ⟨q,hq,h⟩ := G.steps j e
  rw [G.cycle] at h
  refine ⟨G.finite j,G.full j,q,?_,G.stable j,h⟩
  intro a ha
  obtain ⟨i,hj,rfl⟩ := hq _ ha
  exact hi i hj
end Grid

end d15grid

/-!
## Rational specialization steps of the left module
-/

section d15rational

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
abbrev index (e:ℕ) (j:ℤ) : ℚ := 1 + (j:ℚ)/e
theorem start_eq (j:ℤ) : start e (index e j-1)=j := by
  rw [index,add_sub_cancel_left,BoundaryCyclic.indexed]
theorem following_eq (j:ℤ) : following e (index e j-1)=j+1 := by
  rw [index,add_sub_cancel_left,following,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne e)),Int.floor_intCast]
theorem positive : (0:ℚ)<e := Nat.cast_pos.mpr (NeZero.pos e)
theorem below (a:ℚ) (j:ℤ) : a≤ index e j ↔ start e (a-1)≤j := by
  rw [index,add_comm,←sub_le_iff_le_add,le_div_iff₀ positive,start,Int.ceil_le]
theorem above (a:ℚ) (j:ℤ) : a< index e j ↔ following e (a-1)≤j := by
  rw [index,add_comm,←sub_lt_iff_lt_add,lt_div_iff₀ positive,following,←Int.floor_lt]
  omega

theorem gap (a:ℚ) : a=index e (start e (a-1)) ∨ following e (a-1)=start e (a-1) := by
  rcases ((below (e:=e) a _).mpr le_rfl).eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr (le_antisymm ((above (e:=e) a _).mp h) ((below (e:=e) a _).mp ((above (e:=e) a _).mpr le_rfl).le))

namespace Grid
variable (G:Grid A e)
def V (a:ℚ) := G.term (start e (a-1))
def higher (a:ℚ) := G.term (following e (a-1))
theorem normV (a:ℚ) : Normal (connection A) (Ico (a-1) a) (G.V a) := by
  simpa only [sub_add_cancel,V,higher] using G.normal _ _ (BoundaryCyclic.ico e (a-1))
theorem normHigher (a:ℚ) : Normal (connection A) (Ioc (a-1) a) (G.higher a) := by
  simpa only [sub_add_cancel,V,higher] using G.normal _ _ (BoundaryCyclic.ioc e (a-1))
theorem at_index (j:ℤ) : G.V (index e j)=G.term j := by rw [V,start_eq]
theorem after_index (j:ℤ) : G.higher (index e j)=G.term (j+1) := by rw [higher,following_eq]
theorem antitone : Antitone G.V := fun _ b h=>G.decreasing
  ((below (e:=e) _ _).mp (h.trans ((below (e:=e) b _).mpr le_rfl)))
theorem higher_le (a:ℚ) : G.higher a ≤ G.V a :=
  G.decreasing ((below (e:=e) a _).mp ((above (e:=e) a _).mpr le_rfl).le)
theorem mem_higher (a:ℚ) (v:Row K r) : v∈G.higher a ↔ ∃b:ℚ,a<b ∧ v∈G.V b := by
  constructor
  · intro hv
    exact ⟨_,(above (e:=e) a _).mpr le_rfl,by rwa [at_index]⟩
  rintro ⟨b,hb,hv⟩
  exact G.decreasing ((above (e:=e) a _).mp (hb.trans_le ((below (e:=e) b _).mpr le_rfl))) hv

theorem nilpotent (a:ℚ) : ∃b:ℕ,MapsTo ((connection A).run (List.replicate b (a-1))) (G.V a) (G.higher a) := by
  rcases gap (e:=e) a with h|h
  · generalize start e (a-1)=j at h
    subst a
    rw [at_index,after_index,index,add_sub_cancel_left]
    exact G.nil j
  rw [V,higher,h]
  exact ⟨0,fun _ hx=>hx⟩
end Grid

end d15rational

/-!
## The normal coordinate and differentiation on specialization steps
-/

section d15shift

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
def diff (A:Sq K r) (v:Row K r) := t⁻¹ • operator A v
theorem scale (v:Row K r) : X • diff A v=operator A v := by
  rw [diff,←IsScalarTower.algebraMap_smul K,smul_smul,mul_inv_cancel₀ nz,one_smul]
theorem left (v:Row K r) : diff A (X • v)=v+operator A v := by
  apply (Nearby.punctured prime.ne_zero).1
  change X • diff A (X • v)=X • (v+operator A v)
  rw [scale,smul_add]
  exact (connection A).shift v

namespace Grid
variable (G:Grid A e)
omit [NeZero e] in
theorem shift (a:ℚ) : G.V (a+1)=lower (G.V a) X := by
  rw [V,V,←G.cycle]
  congr 1
  rw [start,start,show (a+1-1)*e=(a-1)*e+(e:ℕ) by ring,Int.ceil_add_natCast]
omit [NeZero e] in
theorem period (a:ℚ) (m:ℕ) : G.V (a+m)=lower (G.V a) (X^m) := by
  induction m with
  | zero=>simp [lower]
  | succ m ih=>rw [Nat.cast_succ,←add_assoc,shift,ih,←Nearby.lower_pow, pow_one]

omit [NeZero e] in
theorem shift_higher (a:ℚ) : G.higher (a+1)=lower (G.higher a) X := by
  rw [higher,higher,←G.cycle]
  congr 1
  rw [following,following,show (a+1-1)*e=(a-1)*e+(e:ℕ) by ring,Int.floor_add_natCast]
  omega

omit [NeZero e] in
theorem shift_iff (a:ℚ) (v:Row K r) : X • v∈G.V (a+1) ↔ v∈G.V a := by
  rw [shift]
  refine ⟨?_,lower_mem _ _⟩
  rintro ⟨x,hx,he⟩
  change X • x=X • v at he
  exact (Nearby.punctured prime.ne_zero).1 he ▸ hx

omit [NeZero e] in
theorem derivative (a:ℚ) : MapsTo (diff A) (G.V a) (G.V (a-1)) := by
  intro v hv
  apply (G.shift_iff (a-1) _).mp
  rw [sub_add_cancel,scale]
  exact G.stable _ hv

omit [NeZero e] in
theorem exhaustive (v:Row K r) : ∃a:ℚ,v∈G.V a := by
  obtain ⟨n,hn⟩ := G.full (start e (0-1)) v
  change X^n • v∈G.V 0 at hn
  rw [←neg_add_cancel (n:ℚ),G.period] at hn
  obtain ⟨x,hx,he⟩ := hn
  change X^n • x=X^n • v at he
  exact ⟨-n,(Nearby.punctured (pow_ne_zero n prime.ne_zero)).1 he ▸ hx⟩

omit [NeZero e] in
theorem separated {v:Row K r} (h:∀a,v∈G.V a) : v=0 := by
  let U := G.V 0
  let _ : Module.Finite O U := Module.Finite.of_fg (G.finite _)
  let I := Ideal.span {X}
  have hi : X∈I := Ideal.subset_span (mem_singleton _)
  have he := I.iInf_pow_smul_eq_bot_of_isLocalRing (M:=U) (Ideal.span_singleton_ne_top prime.not_isUnit)
  let w : U := ⟨v,h 0⟩
  have hz : w∈(⨅ n:ℕ, I^n • (⊤:Submodule O U)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    have hv := h (0+n)
    rw [G.period] at hv
    obtain ⟨x,hx,hx'⟩ := hv
    have hh : w=X^n • (⟨x,hx⟩:U) := Subtype.ext hx'.symm
    rw [hh]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hi _) Submodule.mem_top
  rw [he] at hz
  exact congrArg Subtype.val hz
end Grid

end d15shift

/-!
## Canonicity and the precise existence criterion
-/

section d15canonical

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
theorem ico (a:ℚ) : Separate (Ico (a-1) a) := by simpa only [sub_add_cancel] using left_closed (a-1)
theorem ioc (a:ℚ) : Separate (Ioc (a-1) a) := by simpa only [sub_add_cancel] using right_closed (a-1)

theorem Grid.same (G:Grid A e) (H:Grid A u) : G.V=H.V ∧ G.higher=H.higher :=
  ⟨funext fun a=>(G.normV a).unique (H.normV a) (ico a) (Nearby.punctured prime.ne_zero).1,
   funext fun a=>(G.normHigher a).unique (H.normHigher a) (ioc a) (Nearby.punctured prime.ne_zero).1⟩

def Specializable (A:Sq K r) := ∃d:ℕ,0<d ∧ Nonempty (Grid A d)

theorem exists_iff : Specializable A ↔ Nearby.Regular (connection A) := by
  constructor
  · rintro ⟨d,hd,⟨G⟩⟩
    let _ : NeZero d := ⟨hd.ne'⟩
    have h := G.normV 1
    exact ⟨_,_,h.finite,h.full,h.tame.choose_spec.2⟩
  intro h
  obtain ⟨d,hd,P,hp⟩ := BoundaryPull.accessible h
  let _ : NeZero d := ⟨hd.ne'⟩
  exact ⟨d,hd,⟨descend hp⟩⟩

def V (A:Sq K r) (a:ℚ) : Submodule O (Row K r) :=
  if h:Specializable A then h.choose_spec.2.some.V a else ⊥
def higher (A:Sq K r) (a:ℚ) : Submodule O (Row K r) :=
  if h:Specializable A then h.choose_spec.2.some.higher a else ⊥

theorem canonical (G:Grid A e) : V A=G.V ∧ higher A=G.higher := by
  have h:Specializable A := ⟨e,NeZero.pos e,⟨G⟩⟩
  let _ : NeZero h.choose := ⟨h.choose_spec.1.ne'⟩
  obtain ⟨hf,hg⟩ := h.choose_spec.2.some.same G
  exact ⟨funext fun a=>by rw [V,dite_eq_left h,hf],funext fun a=>by rw [higher,dite_eq_left h,hg]⟩

end d15canonical

end
end SharpPeriods.BoundaryV
