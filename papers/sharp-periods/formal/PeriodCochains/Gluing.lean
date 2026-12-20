module

public import PeriodCochains.Dual

@[expose] public section

/-!
# Gluing cochains on two families of simplices
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## A short exact sequence computes the relative cone
-/

section hExact

variable {K : Type} [Field K] {n m k : ℕ}
  {C : AlgebraicBundleLine.Complex K n} {D : AlgebraicBundleLine.Complex K m}
  {E : AlgebraicBundleLine.Complex K k} (p : Map C D) (q : Map E C)
  (h : ∀ v, p.f (q.f v) = 0)

theorem exact_cone (he : p.f.ker ≤ q.f.range) (hp : Surjective p.f) (hq : Injective q.f) :
    Bijective (p.include' q h).h := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    obtain ⟨v,rfl⟩ := E.onto x
    obtain ⟨⟨a,b⟩,e⟩ := (p.cone.exact ((p.include' q h).z v)).mp hx
    have hc : C.d a = q.f v.val := congrArg Prod.fst e
    have hd : p.f a - D.d b = 0 := congrArg Prod.snd e
    obtain ⟨t,ht⟩ := hp b
    have hu : a - C.d t ∈ p.f.ker := by
      rw [LinearMap.mem_ker,map_sub,← p.chain,ht,hd]
    obtain ⟨s,hs⟩ := he hu
    refine (E.exact v).mpr ⟨s,hq ?_⟩
    rw [← q.chain,hs,map_sub,hc,C.square,sub_zero]
  · intro x
    obtain ⟨v,rfl⟩ := p.cone.onto x
    have hd : C.d v.val.1 = 0 := congrArg Prod.fst v.prop
    obtain ⟨t,ht⟩ := hp v.val.2
    have hu : v.val.1 - C.d t ∈ p.f.ker := by
      rw [LinearMap.mem_ker,map_sub,← p.chain,ht,p.balance,sub_self]
    obtain ⟨s,hs⟩ := he hu
    have hz : s ∈ E.Z := hq (by rw [← q.chain,hs,map_sub,hd,C.square,sub_zero,map_zero])
    refine ⟨E.cls ⟨s,hz⟩,?_⟩
    symm
    rw [Map.cls,p.cone.equality]
    refine ⟨(t,0),?_⟩
    change (C.d t,p.f t - D.d 0) = (v.val.1-q.f s,v.val.2-0)
    simp only [map_zero,sub_zero,ht,hs,sub_sub_cancel]

end hExact

/-!
## Gluing cochains on two families of simplices
-/

section hJoin

variable {X : Type} [TopologicalSpace X]
  (A B : Kind X)

def join : Kind X :=
  ⟨fun k => A.pick k ∪ B.pick k,fun h i => h.imp (fun e => A.closed e i) (fun e => B.closed e i)⟩

variable {A B} {C D : Kind X}
  (c₁ : Includes C A) (c₂ : Includes C B) (d₁ : Includes A D) (d₂ : Includes B D)

def difference := (restrict c₁).difference (restrict c₂)
def pair := (restrict d₁).pair (restrict d₂)

theorem match_at (v) : (difference c₁ c₂).f ((pair d₁ d₂).f v) = 0 := by
  funext k σ
  exact sub_self _

def cover := (difference c₁ c₂).include' (pair d₁ d₂) (match_at c₁ c₂ d₁ d₂)

theorem glue (hc : ∀ k, A.pick k ∩ B.pick k ⊆ C.pick k)
    (hd : ∀ k, D.pick k ⊆ A.pick k ∪ B.pick k) : Bijective (cover c₁ c₂ d₁ d₂).h := by
  classical
  apply exact_cone
  · rintro ⟨a,b⟩ h
    change (restrict c₁).f a - (restrict c₂).f b = 0 at h
    let v : D.Cochain := fun k σ => if h : σ.val ∈ A.pick k then a k ⟨σ.val,h⟩
      else b k ⟨σ.val,(hd _ σ.prop).resolve_left h⟩
    refine ⟨v,Prod.ext ?_ ?_⟩
    · funext k σ
      exact dite_eq_left σ.prop
    · funext k σ
      change v k ⟨σ.val,d₂ k σ.prop⟩ = b k σ
      dsimp only [v]
      split
      · rename_i ht
        exact congrFun (congrFun (sub_eq_zero.mp h) k) ⟨σ.val,hc k ⟨ht,σ.prop⟩⟩
      · rfl
  · intro v
    obtain ⟨a,ha⟩ := restrict_onto c₁ v
    refine ⟨(a,0),?_⟩
    change (restrict c₁).f a - (restrict c₂).f 0 = v
    rw [map_zero,sub_zero,ha]
  · intro v w he
    funext k σ
    rcases hd k σ.prop with h | h
    · exact congrFun (congrFun (congrArg Prod.fst he) k) ⟨σ.val,h⟩
    · exact congrFun (congrFun (congrArg Prod.snd he) k) ⟨σ.val,h⟩

theorem cover_bijective (hc : ∀ k, A.pick k ∩ B.pick k ⊆ C.pick k) (h : Same (join A B) D) :
    Bijective (cover c₁ c₂ d₁ d₂).h := by
  let a : Includes A (join A B) := fun _ _ h => .inl h
  let b : Includes B (join A B) := fun _ _ h => .inr h
  let c : Includes (join A B) D := fun k => union_subset (d₁ k) (d₂ k)
  exact trans _ _ _ (restrict c) (cover c₁ c₂ a b)
    (same c h) (glue c₁ c₂ a b hc (fun _ => Subset.rfl))

end hJoin

end
end SharpPeriods.Cochains
