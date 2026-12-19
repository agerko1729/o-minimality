module

public import PeriodLocalization.Compatibility
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

/-! # Lifting a ring presentation to principal localizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Subcover

variable {K R A B : Type} [CommRing K] [CommRing R] [CommRing A] [CommRing B]
    [Algebra K R] [Algebra K A] [Algebra K B]

abbrev Loc (x : R) := _root_.Localization.Away x

abbrev put (K : Type) [CommRing K] [Algebra K R] (x : R) : R →ₐ[K] Loc x := Localization.into K R (Loc x)

theorem put_local (x : R) : Localization.Localizes (put K x) (Submonoid.powers x) := by
  have he : Localization.action (put K x) = (inferInstance : Algebra R (Loc x)) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold Localization.Localizes
  rw [he]
  infer_instance

theorem loc_finite (x : R) [Algebra.FiniteType K R] : Algebra.FiniteType K (Loc x) :=
  Algebra.FiniteType.trans (S:=R) inferInstance inferInstance

theorem loc_smooth (x : R) [Algebra.FormallySmooth K R] : Algebra.FormallySmooth K (Loc x) := by
  have : Algebra.FormallySmooth R (Loc x) := Algebra.FormallySmooth.of_isLocalization (Submonoid.powers x)
  exact Algebra.FormallySmooth.comp K R _

variable (x : R) (q : R →ₐ[K] B) (h : IsUnit (q x))

def localLift : Loc x →ₐ[K] B := IsLocalization.Away.liftAlgHom x h

theorem localLift_apply (a : R) : localLift x q h (put K x a) = q a :=
  IsLocalization.Away.lift_eq x (g:=q.toRingHom) h a

theorem localLift_comp : (localLift x q h).comp (put K x) = q := AlgHom.ext (localLift_apply x q h)

theorem local_ext {u v : Loc x →ₐ[K] B} (he : u.comp (put K x) = v.comp (put K x)) : u = v :=
  IsLocalization.algHom_ext (Submonoid.powers x) he

variable {x} {y z : R} (K) (d : x ∣ y)

def enlarge : Loc x →ₐ[K] Loc y := localLift x (put K y) (IsLocalization.Away.isUnit_of_dvd y d)

theorem enlarge_comp : (enlarge K d).comp (put K x) = put K y := localLift_comp ..

theorem enlarge_id : enlarge K (dvd_refl x) = AlgHom.id _ _ := by
  apply local_ext x
  rw [enlarge_comp,AlgHom.id_comp]

theorem enlarge_chain (e : y ∣ z) : (enlarge K e).comp (enlarge K d) = enlarge K (d.trans e) := by
  apply local_ext x
  rw [AlgHom.comp_assoc,enlarge_comp,enlarge_comp,enlarge_comp]

theorem enlarge_along (I : Ideal R) : I.map (put K x) ≤ (I.map (put K y)).comap (enlarge K d) :=
  Localization.along I _ (enlarge_comp K d)

variable {K} {ι : Type} (p : R →ₐ[K] A) (hp : Surjective p) (u : ι → R) (v : ι → A)
    (he : ∀ i, p (u i) = v i) (I : Ideal A)

include hp he in
theorem lift_cover (hc : Ideal.span (range v) ⊔ I = ⊤) :
    Ideal.span (range u) ⊔ I.comap p = ⊤ := by
  let J := Ideal.span (range u) ⊔ I.comap p
  have hm : J.map p = ⊤ := by
    dsimp only [J]
    rw [Ideal.map_sup,Ideal.map_comap_of_surjective p hp,Ideal.map_span,← range_comp,
      show p ∘ u = v from funext he,hc]
  have hk : Ideal.comap p ⊥ ≤ J := (Ideal.comap_mono bot_le).trans le_sup_right
  have hh := Ideal.comap_map_of_surjective p hp J
  rw [hm,Ideal.comap_top,sup_eq_left.mpr hk] at hh
  exact hh.symm

end SharpPeriods.Subcover


end

/-! # Inverse images of the extended ideals -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Subcover

variable {K R A B : Type} [CommRing K] [CommRing R] [CommRing A] [CommRing B]
    [Algebra K R] [Algebra K A] [Algebra K B]
    (q : R →ₐ[K] A) (x : R) {f : A →ₐ[K] B} {I : Ideal A} {J : Ideal B}
    (h : Localization.Sections f (Submonoid.powers (q x)) I J)

include h in
theorem unit : IsUnit ((f.comp q) x) := by
  let := Localization.action f
  have : IsLocalization.Away (q x) B := h.1
  exact IsLocalization.Away.algebraMap_isUnit (S:=B) (q x)

def extend : Loc x →ₐ[K] B := localLift x (f.comp q) (unit q x h)

theorem extend_apply (y : R) : extend q x h (put K x y) = f (q y) :=
  localLift_apply _ _ _ _

theorem extend_comp : (extend q x h).comp (put K x) = f.comp q := localLift_comp _ _ _

theorem extend_onto (hq : Surjective q) : Surjective (extend q x h) := by
  let := Localization.action f
  have : IsLocalization.Away (q x) B := h.1
  intro z
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (q x) z
  obtain ⟨v,rfl⟩ := hq a
  have hx : IsUnit (put K x x ^ n) := (IsLocalization.Away.algebraMap_isUnit (S:=Loc x) x).pow n
  obtain ⟨y,hy⟩ := hx.dvd (a:=put K x v)
  refine ⟨y,((unit q x h).pow n).mul_left_cancel ?_⟩
  have he := congrArg (extend q x h) hy
  rw [map_mul,map_pow,extend_apply,extend_apply] at he
  exact he.symm.trans (ha.symm.trans (mul_comm ..))

theorem mem_extended {u : R →ₐ[K] B} {L : Ideal R} (p : Localization.Sections u (Submonoid.powers x) L J)
    (y : R) : u y ∈ J ↔ ∃ n : ℕ, x^n * y ∈ L := by
  let := Localization.action u
  have : IsLocalization.Away x B := p.1
  rw [← p.2]
  change algebraMap R B y ∈ L.map (algebraMap R B) ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers x)]
  exact ⟨fun ⟨_,⟨n,hn⟩,hy⟩ => ⟨n,by rwa [← hn] at hy⟩,fun ⟨n,hy⟩ => ⟨_,⟨n,rfl⟩,hy⟩⟩

theorem extend_ideal : (I.comap q).map (put K x) = J.comap (extend q x h) := by
  let L := (I.comap q).map (put K x)
  have he (a : R) : put K x a ∈ L ↔ extend q x h (put K x a) ∈ J := by
    rw [mem_extended x ⟨put_local x,rfl⟩,extend_apply,mem_extended (q x) h]
    simp only [Ideal.mem_comap,map_mul,map_pow]
  ext y
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x y
  have hx : IsUnit (put K x x ^ n) := (IsLocalization.Away.algebraMap_isUnit (S:=Loc x) x).pow n
  have hl : put K x x ^ n * y = put K x a := (mul_comm ..).trans ha
  change y ∈ L ↔ y ∈ J.comap (extend q x h)
  rw [← L.unit_mul_mem_iff_mem hx,← (J.comap _).unit_mul_mem_iff_mem hx,hl]
  exact he _

end SharpPeriods.Subcover
