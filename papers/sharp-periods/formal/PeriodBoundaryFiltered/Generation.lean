module

public import PeriodBoundaryConnection.Griffiths
public import PeriodBoundaryMinimal.Theorem

@[expose] public section

/-!
# Meromorphic and logarithmic Hodge flags
-/

namespace SharpPeriods.BoundaryFiltered

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal

set_option autoImplicit false

noncomputable section

/-!
## Finite generation of the Hodge steps using normal derivatives
-/

section d20good

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

theorem bounded (L:Seed r) (A:Sq K r) {b:ℤ} (hb:L.term b=⊥) {p:ℤ} (hp:b≤p) :
    (L.generated A).term p=⊥ := by
  apply bot_unique
  apply iSup_le
  intro n
  induction n generalizing p with
  | zero => exact (L.anti hp).trans hb.le
  | succ n ih =>
    apply plus_le ((L.level A n).smaller p) (ih hp)
    intro y hy
    have hy' : y=0 := ih (by omega) hy
    simp [hy']

theorem enough (L:Seed r) (A:Sq K r) {b:ℤ} (hb:L.term b=⊥) (n:ℕ) (p:ℤ) (hp:b≤p+n+1) :
    (L.generated A).term p=(L.level A n).term p := by
  refine le_antisymm ?_ (le_iSup (fun i=>(L.level A i).term p) n)
  induction n generalizing p with
  | zero =>
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := (L.step A p x).mp hx
    rw [bounded L A hb (by omega)] at hv
    rw [show v=0 from hv,map_zero,add_zero]
    exact hu
  | succ n ih=>
    intro x hx
    obtain ⟨u,hu,v,hv,hr⟩ := (L.step A p x).mp hx
    exact (L.level_step A n p x).mpr ⟨u,hu,v,ih (p+1) (by omega) hv,hr⟩

include h in
theorem bound (L:Seed r) (hb:∀p,L.term p≤V A 0) (n:ℕ) (p:ℤ) :
    (L.level A n).term p ≤ V A (-(n:ℚ)) := by
  induction n generalizing p with
  | zero=>simpa only [Nat.cast_zero,neg_zero,Seed.level] using hb p
  | succ n ih =>
    have hn : -((n+1:ℕ):ℚ)+1= -(n:ℚ) := by push_cast;ring
    apply plus_le ((L.level A n).smaller p) ((ih p).trans ((properties h).decreasing (by linarith)))
    intro y hy
    exact dV h _ (by rw [hn];exact ih _ hy)

include h in
theorem finite (L:Seed r) (hb:∀p,L.term p≤V A 0) {b:ℤ} (ht:L.term b=⊥) (p:ℤ) :
    ((L.generated A).term p).FG := by
  rw [enough L A ht (b-p).toNat p (by omega)]
  exact ((properties h).window _).finite.of_le (bound h L hb _ p)

theorem low (L:Seed r) (A:Sq K r) {p:ℤ} (hp:L.term p≤L.term (p+1)) :
    (L.generated A).term p=plus A ((L.generated A).term (p+1)) ((L.generated A).term (p+1)) le_rfl := by
  refine le_antisymm ?_ (plus_le _ ((L.generated A).smaller p) (L.filtered A p))
  intro x hx
  obtain ⟨u,hu,v,hv,he⟩ := (L.step A p x).mp hx
  exact ⟨u,L.base A _ (hp hu),v,hv,he⟩

end d20good

/-!
## Meromorphic and logarithmic Hodge flags
-/

section d20seed

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

structure Hodge (A:Sq K r) (F:ℤ → Submodule K (Row K r)) : Prop where
  anti : Antitone F
  low : ∃p,F p=⊤
  high : ∃p,F p=⊥
  griffiths : ∀p,MapsTo (operator A) (F (p+1)) (F p)

variable (g:Hodge A F) (P:Submodule O (Row K r))
theorem regular {H L:Submodule K (Row K r)} (hc:MapsTo (operator A) H L) : MapsTo (derivation A) H L :=
  fun _ hx=>L.smul_mem t⁻¹ (hc hx)

def startFlag : Seed r := ⟨fun p=>meet P (F p),fun _ _ hp _ hx=>⟨hx.1,g.anti hp hx.2⟩⟩
abbrev flag := (startFlag g P).generated A
abbrev term := (flag g P).term

theorem generic (p:ℤ) : term g P p≤(F p).restrictScalars O :=
  (startFlag g P).least A (fun b=>(F b).restrictScalars O) (fun _=>inf_le_right)
    (fun b=>regular (g.griffiths b)) p

theorem equals {U:Submodule O (Row K r)} (hp:U≤P) (p:ℤ) : U⊓term g P p=meet U (F p) :=
  le_antisymm (inf_le_inf_left _ (generic g P p)) (fun _ hx=>⟨hx.1,(startFlag g P).base A p ⟨hp hx.1,hx.2⟩⟩)

theorem seed_top (p:ℤ) (hp:F p=⊤) : (startFlag g P).term p=P :=
  le_antisymm inf_le_left (fun _ hx=>⟨hx,by rw [hp];exact Submodule.mem_top⟩)
theorem seed_bot (p:ℤ) (hp:F p=⊥) : (startFlag g P).term p=⊥ := by
  apply bot_unique
  intro x hx
  have ht : x∈F p := hx.2
  rwa [hp] at ht

theorem exhaust : (flag g P).total=BoundaryMinimal.generated A P := by
  rw [flag,Seed.exhaust]
  congr 1
  obtain ⟨p,hp⟩ := g.low
  exact le_antisymm (iSup_le fun _=>inf_le_left)
    ((seed_top g P p hp).ge.trans (le_iSup (startFlag g P).term p))

theorem localizes (hp:Nearby.Full X P) (p:ℤ) (x:Row K r) :
    x∈F p ↔ ∃n:ℕ,X^n • x∈term g P p := by
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := hp x
    exact ⟨n,(startFlag g P).base A p ⟨hn,((F p).restrictScalars O).smul_mem _ hx⟩⟩
  rintro ⟨n,hn⟩
  have ht := generic g P p hn
  rw [←IsScalarTower.algebraMap_smul K,map_pow] at ht
  exact ((F p).smul_mem_iff (pow_ne_zero n nz)).mp ht

structure Good (A:Sq K r) (L:Seed r) : Prop where
  finite : ∀p,(L.term p).FG
  zero : ∃b:ℤ,∀p,b≤p → L.term p=⊥
  shift : ∀p,MapsTo (derivation A) (L.term (p+1)) (L.term p)
  generation : ∃b:ℤ,∀p,p<b → L.term p=plus A (L.term (p+1)) (L.term (p+1)) le_rfl

include h in
theorem good (hp:P≤V A 0) : Good A (flag g P) := by
  obtain ⟨b,hb⟩ := g.high
  have ht := seed_bot g P b hb
  refine ⟨finite h _ (fun _=>inf_le_left.trans hp) ht,⟨b,fun _=>bounded _ A ht⟩,(startFlag g P).filtered A,?_⟩
  obtain ⟨c,hc⟩ := g.low
  refine ⟨c,fun p hv=>low _ A ?_⟩
  rw [seed_top g P (p+1) (top_unique (hc.ge.trans (g.anti (by omega))))]
  exact inf_le_left

end d20seed

end
end SharpPeriods.BoundaryFiltered
