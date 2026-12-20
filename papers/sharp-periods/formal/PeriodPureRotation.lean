module

public import PeriodPureRotation.Spectrum

@[expose] public section

/-! # Integral polarization and purity from a lattice rotation -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRotation
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable (T : Module.End ℂ V) (B : Bil V) (m : ℕ)

variable {U : Submodule ℂ V}

theorem coordinate {n : ℕ} (e : U ≃ₗ[ℂ] (Fin n → ℂ)) (z : Fin n → Root m)
    (a : ∀x : U,∃y : U,T x.val = y.val ∧ ∀i,e y i = (z i).val * e x i) :
    U ≤ upper T m := by
  have one (i : Fin n) (v : ℂ) : (e.symm (Pi.single i v)).val ∈ upper T m := by
    let x := e.symm (Pi.single i v)
    obtain ⟨y,b,c⟩ := a x
    have eq : y = (z i).val • x := by
      apply e.injective
      funext j
      rw [c,map_smul,Pi.smul_apply,smul_eq_mul,LinearEquiv.apply_symm_apply]
      by_cases h : j=i
      · rw [h]
      rw [Pi.single_eq_of_ne h,mul_zero,mul_zero]
    exact includes T m (z i) (b.trans (congrArg Subtype.val eq))
  intro x hx
  let u : U := ⟨x,hx⟩
  have eq : e u = ∑i,Pi.single i (e u i) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j,Pi.single_eq_same]
    · intro k _ d;rw [Pi.single_eq_of_ne d.symm]
    simp
  have g := congrArg (U.subtype.comp e.symm.toLinearMap) eq
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,map_sum] at g
  change U.subtype u ∈ _
  rw [g]
  exact Submodule.sum_mem _ (fun i _ => one i _)

theorem period_upper (x : V) (a : x∈upper T m) : (T^m) x = x := by
  obtain ⟨s,w,hw,rfl⟩ := decompose T m x a
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => period T (hw i) i.prop.1)

structure Criterion (U : Submodule ℂ V) : Prop where
  size : 0<m
  lattice : MapsTo T L L
  half : Module.finrank ℂ V = 2*Module.finrank ℂ U
  upper : U ≤ PureRotation.upper T m

namespace Criterion
variable {T m} (a : Criterion (L:=L) T m U)
include a

theorem integral : ∃B,Riemann h U B := by
  obtain ⟨B,b⟩ := exists_form h
  exact ⟨_,polarization h T B m a.size a.lattice b U a.half a.upper⟩

include h in
theorem spectral : U = PureRotation.upper T m := by
  obtain ⟨B,b⟩ := exists_form h
  let r := polarization h T B m a.size a.lattice b U a.half a.upper
  refine le_antisymm a.upper fun x hx => ?_
  have g : x∈ U ⊔ bar h U := by rw [r.opposed.sup_eq_top];trivial
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp g
  have z : w∈PureRotation.upper T m := by
    simpa only [add_sub_cancel_left] using Submodule.sub_mem _ hx (a.upper hv)
  have e : w=0 := by
    by_contra t
    have p := on_upper h T B m a.size a.lattice b w z t
    rw [isotropic T B m a.size z (a.upper hw),mul_zero] at p
    exact lt_irrefl _ p
  rw [e,add_zero];exact hv

include h in
theorem order : T^m=1 := by
  obtain ⟨_,b⟩ := integral h a
  apply LinearMap.ext
  intro x
  have g : x∈ U ⊔ bar h U := by rw [b.opposed.sup_eq_top];trivial
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp g
  change (T^m) (v+w) = v+w
  have e : (T^m) w = w := by
    apply (involution h).injective
    rw [←commute h _ (preserves T a.lattice m)]
    exact period_upper T m _ (a.upper hw)
  rw [map_add,period_upper T m v (a.upper hv),e]

end Criterion

structure Result (F : ℤ → Submodule ℂ V) : Prop where
  period : T^m=1
  identifies : F 1 = upper T m
  integral : ∀B,Positive h B → Riemann h (F 1) (skew T (total T B m))
  polarized : Nonempty (Polarized h 1 F)
  opposed : Opposed h 1 F

theorem result (F : ℤ → Submodule ℂ V) (a : ∀j≤0,F j=⊤) (b : ∀j,1<j → F j=⊥)
    (t : Criterion (L:=L) T m (F 1)) : Result h T m F := by
  obtain ⟨_,r⟩ := t.integral h
  let H := r.polarization F a rfl b
  exact ⟨t.order h,t.spectral h,fun B e => polarization h T B m t.size t.lattice e _ t.half t.upper,
    ⟨H⟩,H.opposed⟩

structure Claims : Prop where
  weightOne : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)
    (F : ℤ → Submodule ℂ V) (B : Bil V),
    (∀j≤0,F j=⊤) → (∀j,1<j → F j=⊥) → Riemann h (F 1) B →
    Nonempty (Polarized h 1 F) ∧ Opposed h 1 F
  rotation : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)
    (T : Module.End ℂ V) (m : ℕ) (F : ℤ → Submodule ℂ V),
    (∀j≤0,F j=⊤) → (∀j,1<j → F j=⊥) → Criterion (L:=L) T m (F 1) → Result h T m F

theorem verified : Claims where
  weightOne _ F _ a b r := ⟨⟨r.polarization F a rfl b⟩,(r.polarization F a rfl b).opposed⟩
  rotation := result

end SharpPeriods.PureRotation
