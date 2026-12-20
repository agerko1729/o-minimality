module

public import PeriodAlgebraicBundleLimits.Restrictions

@[expose] public section

/-! # Cutting a parametrized path into two closed subsegments -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
abbrev Unit := ↥unitInterval
variable (p : C(Unit,Pt K))
structure Split (a : Unit) where
  left : Set (Pt K)
  right : Set (Pt K)
  lower : left ⊆ range p
  upper : right ⊆ range p
  l : Path (p 0) (p a)
  r : Path (p a) (p 1)
  contains₁ : ∀ i,l i∈left
  contains₂ : ∀ i,r i∈right

def split (a : Unit) : Split p a where
  left := p '' Iic a
  right := p '' Ici a
  lower := image_subset_range _ _
  upper := image_subset_range _ _
  l := { toFun i := p (min i a)
         continuous_toFun := p.continuous.comp (continuous_id.min continuous_const)
         source' := congrArg p (min_eq_left a.prop.1)
         target' := congrArg p (min_eq_right a.prop.2) }
  r := { toFun i := p (max i a)
         continuous_toFun := p.continuous.comp (continuous_id.max continuous_const)
         source' := congrArg p (max_eq_right a.prop.1)
         target' := congrArg p (max_eq_left a.prop.2) }
  contains₁ i := ⟨min i a,min_le_right _ _,rfl⟩
  contains₂ i := ⟨max i a,le_max_right _ _,rfl⟩

namespace Domain
variable {p} (h : Captured S E) {k : ℕ} (b : Section S k)
def result (v : (total S E (range p)).E) (i : Unit) := read S E h (mem_range_self i) k (b (p i)) v
theorem constant (hb : Parallel S (range p) k b) (j : W⊆range p) (hc : Inside.Captures S E W)
    {x y : Unit} (g : Path (p x) (p y)) (ht : ∀i,g i∈W) (v : (total S E (range p)).E)
    (hv : (cut S E j).f ((total S E _).d v) = 0) : result S E h b v x = result S E h b v y := by
  have hx : p x∈W := g.source ▸ ht 0
  have hy : p y∈W := g.target ▸ ht 1
  obtain ⟨u,_,hu⟩ := variation S E h hc hx hy k _ _ g ht (hb _ _ g (fun i => j (ht i)))
  have e := hu ((cut S E j).f v)
  rw [Map.chain,hv,map_zero,use_cut,use_cut] at e
  exact (sub_eq_zero.mp e.symm).symm
theorem step (hb : Parallel S (range p) k b) {a : Unit} (t : Split p a)
    (hl : Inside.Captures S E t.left) (hr : Inside.Captures S E t.right)
    (v u : (total S E (range p)).E)
    (hu : (cut S E t.lower).f ((total S E _).d u) = (cut S E t.lower).f ((total S E _).d v))
    (hv : (cut S E t.upper).f ((total S E _).d u)=0) :
    result S E h b v a - result S E h b v 0 = result S E h b u 1 - result S E h b u 0 := by
  have hh := constant S E h b hb t.lower hl t.l t.contains₁ (u-v) (by rw [map_sub,map_sub,hu,sub_self])
  have hh' := constant S E h b hb t.upper hr t.r t.contains₂ u hv
  rw [← hh']
  unfold result at hh ⊢
  rw [map_sub,map_sub] at hh
  linear_combination hh
end Domain

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## Continuity of periods from truncated Stokes cocycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
variable {p : C(Unit,Pt K)}
open Domain
def Encoded (p : C(Unit,Pt K)) := Inside.Captures S E (range p) ∧
  ∀a,Inside.Captures S E (split p a).left ∧ Inside.Captures S E (split p a).right
structure Truncations (v : (total S E (range p)).E) where
  value : Unit → (total S E (range p)).Z
  converges : (select S E (range p)).Limit (𝓝 (0:Unit)) (fun a => (value a).val) 0
  end' : ∀ a,(endAt S E (mem_range_self (0:Unit))).f (value a).val=0
  low : ∀ a, (cut S E (split p a).lower).f (value a).val =
    (cut S E (split p a).lower).f ((total S E _).d v)
  high : ∀ a,(cut S E (split p a).upper).f (value a).val=0

theorem continuity (h : Captured S E) (ho : Encoded S E p)
    (r : C(Pt K,Unit)) (he : LeftInverse r p) (hs : Segment.Surjects S p 0)
    {k : ℕ} (b : Section S k) (hb : Parallel S (range p) k b)
    (v : (total S E (range p)).E) (t : Truncations S E v) : ContinuousAt (result S E h b v) 0 := by
  let γ : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let e : ∀ i,γ i∈range p := fun i => mem_range_self i
  obtain ⟨w,hw,e⟩ := variation S E h ho.1 (mem_range_self 0) (mem_range_self 1) k _ _ γ e (hb _ _ γ e)
  have eq (a : Unit) : result S E h b v a = w (t.value a).val + result S E h b v 0 := by
    obtain ⟨u,hu⟩ := Domain.exact S E h p r r.continuous he 0 hs ho.1 (t.value a) (t.end' a)
    have hb' := step S E h b hb (split p a) (ho.2 a).1 (ho.2 a).2 v u
      (by rw [hu,t.low]) (by rw [hu,t.high])
    rw [← hu,e];exact sub_eq_iff_eq_add.mp hb'
  have hv := ((select S E _).converge t.converges hw).add_const (result S E h b v 0)
  rw [map_zero,zero_add,← funext eq] at hv
  exact hv

structure Claims : Prop where
  variation : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) (p : C(Unit,Pt K)) (h : Captured S E),Encoded S E p →
    ∀ r : C(Pt K,Unit),LeftInverse r p → Segment.Surjects S p 0 →
    ∀ (k : ℕ) (b : Section S k),Parallel S (range p) k b →
    ∀ v : (total S E (range p)).E,Truncations S E v → ContinuousAt (result S E h b v) 0
theorem verified : Claims := ⟨fun S E _ h ho r he hs _ b hb v t => continuity S E h ho r he hs b hb v t⟩

end SharpPeriods.AlgebraicBundleLimits
