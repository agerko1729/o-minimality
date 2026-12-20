module

public import PeriodCochains.Homotopy
public import PeriodCochains.Mayer

@[expose] public section

/-!
# The product on the two parts of a disjoint open cover
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Products over disjoint open components
-/

section hProduct

variable {X ι : Type} [TopologicalSpace X] {m n : ℕ} (f : C(X,RealSpace m))
  {V : ι → Set X} {U : Set X} (h : ∀ i, V i ⊆ U)

abbrev families (A : ι → Kind X) := ∀ i, (A i).Cochain

def diagonal (A : ι → Kind X) : Module.End ℂ (families A) where
  toFun v i := (A i).d (v i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a v := funext fun i => (A i).d.map_smul a (v i)

abbrev many (A : ι → Kind X) : AlgebraicBundleLine.Complex ℂ 0 :=
  unmarked (diagonal A) (fun v => funext (fun i => (A i).square (v i)))

def gather : Map (active f U).total (many (fun i => active f (V i))) where
  f := LinearMap.pi (fun i => (cut f (h i)).f)
  chain v := funext (fun i => (cut f (h i)).chain v)

theorem unique_component (ho : ∀ i, IsOpen (incl U ⁻¹' V i)) (hc : U ⊆ ⋃ i, V i)
    (hd : Pairwise (fun i j => Disjoint (V i) (V j))) (σ : Simp X n) (hσ : σ ∈ within U n) :
    ∃! i, σ ∈ within (V i) n := by
  classical
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc (hσ (center n)))
  let B (j) := σ ⁻¹' V j
  have hb (j) : IsOpen (B j) := (ho j).preimage (σ.continuous.subtype_mk hσ)
  let A := ⋃ j : {j // j ≠ i}, B j.val
  have ha : IsOpen A := isOpen_iUnion fun j => hb j.val
  have he : Disjoint (B i) A := disjoint_left.mpr fun x hx hy => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hd j.prop) hj hx
  have hu : univ ⊆ B i ∪ A := by
    intro x _
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc (hσ x))
    by_cases h' : j = i
    · exact .inl (h' ▸ hj)
    · exact .inr (mem_iUnion_of_mem ⟨j,h'⟩ hj)
  have hh := isPreconnected_univ.subset_left_of_subset_union (hb i) ha he hu ⟨center n,mem_univ _,hi⟩
  exact ⟨i,fun x => hh (mem_univ x),fun j hj => by
    by_contra h'
    exact disjoint_left.mp (hd h') (hj (center n)) hi⟩

theorem gather_bijective (ho : ∀ i, IsOpen (incl U ⁻¹' V i)) (hc : U ⊆ ⋃ i, V i)
    (hd : Pairwise (fun i j => Disjoint (V i) (V j))) : Bijective (gather f h).f := by
  have he (k : ℕ) (σ : (active f U).pick k) : ∃! i, σ.val ∈ within (V i) k :=
    unique_component ho hc hd σ.val σ.prop.1
  choose idx mem uniq using he
  constructor
  · intro v w e
    funext k σ
    exact congrFun (congrFun (congrFun e (idx k σ)) k) ⟨σ.val,mem k σ,σ.prop.2⟩
  · intro v
    let u (k) (σ : (active f U).pick k) := v (idx k σ) k ⟨σ.val,mem k σ,σ.prop.2⟩
    have hu k (σ : (active f U).pick k) i (hi : σ.val ∈ (active f (V i)).pick k) :
        u k σ = v i k ⟨σ.val,hi⟩ := by
      obtain rfl := uniq k σ i hi.1
      rfl
    exact ⟨u,funext fun i => funext fun k => funext fun σ => hu k ⟨σ.val,active_le f _ (h i) k σ.prop⟩ i σ.prop⟩

end hProduct

/-!
## The product on the two parts of a disjoint open cover
-/

section hPair

variable {X : Type} [TopologicalSpace X] {m : ℕ} (f : C(X,RealSpace m)) {U S T : Set X}
  (p : S ⊆ U) (q : T ⊆ U)

theorem pair_bijective (hs : IsOpen (incl U ⁻¹' S)) (ht : IsOpen (incl U ⁻¹' T))
    (hc : U ⊆ S ∪ T) (hd : Disjoint S T) : Bijective ((cut f p).pair (cut f q)).f := by
  classical
  have he (k : ℕ) (σ : (active f U).pick k) : σ.val ∈ within S k ∨ σ.val ∈ within T k := by
    let v : Simp U k := internal U ⟨σ.val,σ.prop.1⟩
    have h₁ : IsOpen (σ.val ⁻¹' S) := hs.preimage v.continuous
    have h₂ : IsOpen (σ.val ⁻¹' T) := ht.preimage v.continuous
    have h₃ : Disjoint (σ.val ⁻¹' S) (σ.val ⁻¹' T) := disjoint_left.mpr fun _ a b => disjoint_left.mp hd a b
    have h₄ : univ ⊆ (σ.val ⁻¹' S) ∪ (σ.val ⁻¹' T) := fun x _ => hc (σ.prop.1 x)
    exact (isPreconnected_univ.subset_or_subset h₁ h₂ h₃ h₄).imp
      (fun h x => h (mem_univ x)) (fun h x => h (mem_univ x))
  constructor
  · intro v w h
    funext k σ
    rcases he k σ with a | b
    · exact congrFun (congrFun (congrArg Prod.fst h) k) ⟨σ.val,a,σ.prop.2⟩
    · exact congrFun (congrFun (congrArg Prod.snd h) k) ⟨σ.val,b,σ.prop.2⟩
  · rintro ⟨a,b⟩
    let v : (active f U).Cochain := fun k σ => if h : σ.val ∈ within S k then a k ⟨σ.val,h,σ.prop.2⟩
      else b k ⟨σ.val,(he k σ).resolve_left h,σ.prop.2⟩
    refine ⟨v,Prod.ext ?_ ?_⟩
    · funext k σ
      exact dite_eq_left σ.prop.1
    · funext k σ
      have hn : σ.val ∉ within S k := fun h => disjoint_left.mp hd (h (center k)) (σ.prop.1 (center k))
      exact dite_eq_right hn

end hPair

end
end SharpPeriods.Cochains
