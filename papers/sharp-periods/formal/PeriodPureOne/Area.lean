module

public import PeriodPureReality
public import PeriodPureRotation

@[expose] public section

/-! # Opposition by dimension and integral area forms on a lattice of rank two. -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureOne
open RationalHodge FiniteHodge PureDegeneration PureRotation Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable (M : Submodule ℂ V)

theorem double (p : Disjoint M (bar h M)) :
    Module.finrank ℂ ↥(M ⊔ bar h M) = 2*Module.finrank ℂ M := by
  have := finite h
  have d := Submodule.finrank_sup_add_finrank_inf_eq M (bar h M)
  rw [p.eq_bot,finrank_bot,add_zero,←(equiv_bar h M).some.finrank_eq,←two_mul] at d
  exact d

theorem half (p : Disjoint M (bar h M)) :
    IsCompl M (bar h M) ↔ Module.finrank ℂ V = 2*Module.finrank ℂ M := by
  have := finite h
  rw [←double h M p]
  exact ⟨fun g => by rw [g.sup_eq_top,finrank_top],
    fun g => IsCompl.of_eq p.eq_bot (Submodule.eq_top_of_finrank_eq g.symm)⟩

theorem opposition (F : ℤ → Submodule ℂ V) (a : ∀j≤0,F j=⊤) (b : ∀j,1<j → F j=⊥)
    (g : Disjoint (F 1) (bar h (F 1))) :
    Opposed h 1 F ↔ Module.finrank ℂ V = 2*Module.finrank ℂ (F 1) := by
  rw [←half h _ g]
  constructor
  · intro t; exact t 1
  intro t j
  rcases lt_trichotomy j 1 with p|p|p
  · rw [a j (by omega),b _ (by omega),Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr (involution h).injective]
    exact isCompl_top_bot
  · subst j; exact t
  rw [b j p,a _ (by omega),Submodule.comap_top]
  exact isCompl_bot_top


abbrev Plane := Fin 2 → ℂ
def area : Bil Plane := LinearMap.mk₂ ℂ (fun x y : Plane => x 0*y 1-x 1*y 0)
  (by intros; simp only [Pi.add_apply]; ring)
  (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)
  (by intros; simp only [Pi.add_apply]; ring)
  (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)

structure IntegralArea (B : Bil V) : Prop where
  skew : ∀x y,B x y = -B y x
  real : ∀x y,star (B x y) = B (cc h x) (cc h y)
  integral : ∀x∈L,∀y∈L,B x y∈ZC
  unit : ∃x∈L,∃y∈L,B x y=1

theorem exists_area (d : Module.finrank ℂ V=2) : ∃B,IntegralArea h B := by
  obtain ⟨n,E,hE⟩ := show Hodge.Full L from h
  have e : n=2 := (Module.finrank_fin_fun ℂ).symm.trans (E.finrank_eq.trans d)
  subst n
  let Λ := range (Hodge.intVector (r:=2))
  have l : Hodge.Full Λ := ⟨2,LinearEquiv.refl ℂ _,rfl⟩
  have f : cc l = RationalHodge.bar 2 := by
    symm
    exact (real_structure l).choose_spec.2 _ (by rintro _ ⟨a,rfl⟩; exact fixed a)
  have u (x) : E.symm (cc h x)=star (E.symm x) := by
    have a : MapsTo E.symm L Λ := by rw [hE]; rintro _ ⟨z,rfl⟩; exact ⟨z,(E.symm_apply_apply _).symm⟩
    have b := RationalHodge.natural h l E.symm.toLinearMap (fun _ hx => RationalHodge.integral Λ (a hx)) x
    change cc l (E.symm x)=_ at b
    rw [f] at b
    exact b.symm
  let B := FiniteHodge.pull area E.symm.toLinearMap
  have val (x y) : B x y=E.symm x 0*E.symm y 1-E.symm x 1*E.symm y 0 := rfl
  refine ⟨B,?_,?_,?_,?_⟩
  · intro x y; rw [val,val]; ring
  · intro x y; rw [val,val,u,u]; simp
  · rw [hE]
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    refine ⟨a 0 * b 1 - a 1 * b 0,?_⟩
    rw [val,E.symm_apply_apply,E.symm_apply_apply]
    change ((a 0*b 1-a 1*b 0:ℤ):ℂ)=_
    simp [Hodge.intVector]
  · rw [hE]
    exact ⟨_,⟨![1,0],rfl⟩,_,⟨![0,1],rfl⟩,by simp [val,Hodge.intVector]⟩

variable {h} {B : Bil V} (b : IntegralArea h B)
include b

theorem IntegralArea.neg : IntegralArea h (-B) where
  skew x y := congrArg Neg.neg (b.skew x y)
  real x y := by simp [b.real]
  integral x hx y hy := ZC.neg_mem (b.integral x hx y hy)
  unit := by
    obtain ⟨x,hx,y,hy,p⟩ := b.unit
    exact ⟨y,hy,x,hx,(b.skew x y).symm.trans p⟩

theorem IntegralArea.self (x : V) : B x x=0 := by
  have t := b.skew x x
  linear_combination t / 2

end SharpPeriods.PureOne
