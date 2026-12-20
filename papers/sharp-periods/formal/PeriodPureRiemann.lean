module

public import PeriodPureRiemann.Orientation

@[expose] public section

/-! # The integral cup product polarization in weight one -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRiemann
open RationalHodge FiniteHodge PureDegeneration PureRotation

open RelativeBetti CategoryTheory PureCup PureDisk
variable {X : TopCat.{0}}

abbrev M := PureCup.V
variable [Module.Finite ℤ (HZ (P X) 1)]
abbrev full (X : TopCat.{0}) [Module.Finite ℤ (HZ (P X) 1)] := RelativeBetti.full (P X) 1

def Oriented (U : Submodule ℂ (M X 1)) (z : Z2 X) := Primitive z ∧ Riemann (full X) U (pair z)

theorem orientations {U : Submodule ℂ (M X 1)} {z w:Z2 X}
    (h:Oriented U z) (g:Oriented U w) : pair w=pair z ∧ (U≠⊥ → image w=image z) := by
  rcases h.1.choices g.1 with e|e
  · exact ⟨by ext x y;rw [pair_eq,pair_eq,e],fun _=>e⟩
  have a:pair w= -pair z:=by ext x y;simp [pair_eq,e]
  have b:U=⊥:=by
    apply bot_unique
    intro x hx
    change x=0
    by_contra nx
    have t:=h.2.positive x hx nx
    have v:=g.2.positive x hx nx
    rw [a,LinearMap.neg_apply,LinearMap.neg_apply,mul_neg,neg_pos] at v
    exact (asymm t) v
  have d:=h.2.opposed.sup_eq_top
  rw [b,bot_sup_eq] at d
  have ex (x:M X 1) : x=0:=by
    have hx:cc (full X) x∈bar (full X) ⊥:=by rw [d];trivial
    change cc (full X) (cc (full X) x)=0 at hx
    rwa [involution] at hx
  exact ⟨by ext x y;rw [ex x,map_zero,map_zero],fun n=>(n b).elim⟩

variable [CompactSpace X] [T2Space X] (D:Atlas X) {U : Submodule ℂ (M X 1)}
    (hu:U≤periods D) (half:Module.finrank ℂ (M X 1)=2*Module.finrank ℂ U)

include hu half in
theorem orient (z:Z2 X) (hz:Primitive z) : Oriented U z ∨ Oriented U (-z) := by
  have he:conjugation X 1=cc (full X):=PureCup.real
  have rr (w:Z2 X) : ∀ x y,star (pair w x y)=pair w (cc (full X) x) (cc (full X) y) := by
    rw [←he];exact real w
  have make (w:Z2 X) (hw:Primitive w) (hp:∀x∈U,x≠0 → 0<q (full X) (pair w) x) :
      Oriented U w := by
    refine ⟨hw,half,fun _ hx _ hy=>PureCup.integral hx hy w,skew w,rr w,fun x hx y hy=>?_,hp⟩
    rw [pair_eq,isotropic (hu hx) (hu hy)];rfl
  have nz (x:M X 1) (hx:x∈U) (h:q (full X) (pair z) x=0) : x=0 := by
    have v:pair z x (cc (full X) x)=0 := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
    refine nonvanishing (hu hx) (hz.detect ?_)
    change pair z (conjugation X 1 x) x=eval z 0
    rw [he,skew,v,neg_zero,map_zero]
  rcases sign _ _ _ (q_real _ _ (rr z) (skew z)) nz with e|e
  · left;exact make z hz e
  right;exact make (-z) hz.neg (by rwa [negative])

include hu in
theorem equality {z:Z2 X} (e:Oriented U z) : U=periods D := by
  have h:=e.2.opposed
  have k:=separated D
  rw [PureCup.real] at k
  refine le_antisymm hu fun x hx=>?_
  obtain ⟨u,tu,v,tv,rfl⟩:=Submodule.mem_sup.mp (show x∈U ⊔ bar (full X) U by rw [h.sup_eq_top];trivial)
  have s:v∈periods D:=by simpa using (periods D).sub_mem hx (hu tu)
  have w:v=0:=Submodule.disjoint_def.mp k _ s (hu tv)
  rwa [w,add_zero]

include hu half in
theorem polarization [Module.Finite ℤ (Z2 X)] (hr:Module.finrank ℂ (M X 2)=1) :
    U=periods D ∧ ∃ z:Z2 X,Oriented U z := by
  obtain ⟨z,hz⟩:=generator hr
  rcases orient D hu half z hz with h|h <;> exact ⟨equality D hu h,_,h⟩

structure Claims : Prop where
  characterization : ∀ (X : TopCat.{0}) [Module.Finite ℤ (HZ (P X) 1)] [Module.Finite ℤ (Z2 X)]
    [CompactSpace X] [T2Space X] (D : Atlas X) (U : Submodule ℂ (M X 1)), U ≤ periods D →
    Module.finrank ℂ (M X 1) = 2 * Module.finrank ℂ U → Module.finrank ℂ (M X 2) = 1 →
    U = periods D ∧ ∃ z : Z2 X, Oriented U z
  uniqueness : ∀ (X : TopCat.{0}) [Module.Finite ℤ (HZ (P X) 1)] (U : Submodule ℂ (M X 1))
    (z w : Z2 X), Oriented U z → Oriented U w → pair w = pair z ∧ (U ≠ ⊥ → image w = image z)

theorem verified : Claims where
  characterization _ _ _ _ _ D _ h k r := polarization D h k r
  uniqueness _ _ _ _ _ := orientations

end SharpPeriods.PureRiemann
