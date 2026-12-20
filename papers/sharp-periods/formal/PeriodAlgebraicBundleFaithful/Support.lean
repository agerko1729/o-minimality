module

public import PeriodAlgebraicBundleFaithful.Restriction

@[expose] public section

/-! # Dense annihilators and the differential criterion for faithfulness -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleFaithful
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCoherent AlgebraicBundleCut
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
def ann (w : S.H k) : Ideal K where
  carrier := {a | restricted S k a w=0}
  zero_mem' := by change restricted S k 0 w=0; simp
  add_mem' {a b} h h' := by
    change restricted S k (a+b) w=0
    rw [map_add,LinearMap.add_apply,h,h',add_zero]
  smul_mem' a b h := by
    change restricted S k (a*b) w=0
    rw [map_mul,Module.End.mul_apply,h,map_zero]
theorem ann_scale (w : S.H k) (a : K) : ann S w ≤ ann S (restricted S k a w) := by
  intro b hb
  change restricted S k b (restricted S k a w)=0
  rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply,hb,map_zero]
theorem ann_one (w : S.H k) (h : 1 ∈ ann S w) : w=0 := by
  change restricted S k 1 w=0 at h
  simpa using h
variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
  {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k)
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem vanishes (w : S.H k) (hw : V.map D w=0) (b : K) :
    (V.tensor (Away b)).map (old D b) ((incl (Away b) S).coho k w)=0 := by
  rw [V.change D,hw];exact funext fun _ => map_zero _
theorem ann_domain [IsDomain K] (w : S.H k) (hw : V.map D w=0) : ∃a∈ann S w,a ≠ 0 := by
  obtain ⟨a,ha,h,_⟩ := V.generic D
  obtain ⟨j,hj⟩ := (Open.degree (Away a) S a k).kill w (h.1 ((vanishes S D V w hw a).trans (map_zero _).symm))
  exact ⟨_,hj,pow_ne_zero j ha⟩
theorem ann_dense (w : S.H k) (hw : V.map D w=0) : DenseSupport (ann S w) := by
  intro a ha
  obtain ⟨b,hb,hu⟩ := principal_domain D ha
  have := hb
  let p := localize b
  let L := Away b
  let T := AlgebraicBundleBase.tensor L S
  let f := incl L S
  obtain ⟨c,hc,hc'⟩ := ann_domain T (old D b) (V.tensor L) _ (vanishes S D V w hw b)
  obtain ⟨j,d,hd⟩ := IsLocalization.Away.surj b c
  have hn : p d ≠ 0 := by
    change algebraMap K L d ≠ 0
    rw [← hd]
    exact mul_ne_zero hc' (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S := L) b).ne_zero)
  have he : f.coho k (restricted S k d w)=0 := by
    rw [f.graded]
    change restricted T k (algebraMap K L d) (f.coho k w)=0
    rw [← hd,mul_comm,map_mul,Module.End.mul_apply,hc,map_zero]
  obtain ⟨l,hl⟩ := (Open.degree L S b k).kill _ he
  refine ⟨d*b^l,?_,?_⟩
  · change restricted S k (d*b^l) w=0
    rw [mul_comm,map_mul,Module.End.mul_apply];exact hl
  rw [← mul_assoc]
  exact Model.persists (by rw [map_mul];exact mul_ne_zero hu hn) l
end SharpPeriods.AlgebraicBundleFaithful


end

/-! ## Vanishing by specialization away from the singular locus of a hypersurface -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleFaithful
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCoherent AlgebraicBundleCut
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
  {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k)
theorem faithful (h : ∀w:S.H k,V.map D w=0 → ∀g∈ann S w,∀i,
    ∃m : ℕ,(D.component i g)^m ∈ ann S w) : Injective (V.map D) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
  by_contra hn
  let P := fun I : Ideal K => ∃v:S.H k,v ≠ 0 ∧ V.map D v=0 ∧ I=ann S v
  obtain ⟨I,⟨v,hv,he,rfl⟩,hm⟩ := exists_maximal_of_wellFoundedGT P ⟨_,w,hn,hw,rfl⟩
  have mul (a b : K) (hb : b ∉ ann S v) (hab : a*b∈ann S v) : a∈ann S v := by
    have m : P (ann S (restricted S k b v)) :=
      ⟨_,hb,by rw [V.scale_apply,he,smul_zero],rfl⟩
    apply hm m (ann_scale S v b)
    change restricted S k a (restricted S k b v) = 0
    change restricted S k (a*b) v=0 at hab
    rwa [map_mul,Module.End.mul_apply] at hab
  have stable : Stable D (ann S v) := by
    intro i g hg
    let a := D.component i g
    by_contra! hb
    obtain ⟨m,hg⟩ := h v he g hg i
    have t : ∀j:ℕ,a^j ∈ ann S v → False := by
      intro j
      induction j with
      | zero => rw [pow_zero]; exact fun c => hv (ann_one S v c)
      | succ j ih => rw [pow_succ];exact fun ha => ih (mul _ _ hb ha)
    exact t m hg
  exact hv (ann_one S v ((Ideal.eq_top_iff_one _).mp (simple D _ (ann_dense S D V v he) stable)))
end SharpPeriods.AlgebraicBundleFaithful
