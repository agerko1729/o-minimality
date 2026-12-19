module

public import PeriodProper.Reverse
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

/-!
# Pulling affine charts back to an arbitrary closed subscheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section Localization

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {u : R →+* S} {v : A →+* B} {p : R →+* A} {q : S →+* B}

theorem localized (H : IsPullback (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom v))
    (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom p))) {a : R} (h : Proper.Localized u a) :
    Proper.Localized v (p a) := by
  have t : IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom u) (CommRingCat.ofHom v) (CommRingCat.ofHom q) :=
    (IsPullback.of_map_of_faithful Scheme.Spec H).unop
  let : Algebra R A := p.toAlgebra
  let : Algebra R S := u.toAlgebra
  let : Algebra A B := v.toAlgebra
  let : Algebra S B := q.toAlgebra
  let : Algebra R B := (v.comp p).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R S B := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom t.w)
  have : IsLocalization.Away a S := h.away u a
  have : IsLocalization.Away (p a) B := by
    change IsLocalization (Submonoid.powers (algebraMap R A a)) B
    rw [← Algebra.algebraMapSubmonoid_powers]
    exact (Algebra.isLocalization_iff_isPushout _ S).mpr (CommRingCat.isPushout_iff_isPushout.mp t)
  refine ⟨IsLocalization.Away.algebraMap_isUnit (p a),fun x => ?_,fun x hx => ?_⟩
  · obtain ⟨n,y,he⟩ := IsLocalization.Away.surj (p a) x
    exact ⟨n,y,he.symm.trans (mul_comm ..)⟩
  · have he : algebraMap A B x = algebraMap A B 0 := hx.trans (map_zero _).symm
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (p a) he
    exact ⟨n,hn.trans (mul_zero _)⟩

end Localization

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  {X Y Z : Scheme} (f : Y ⟶ X) (i : Spec (.of R) ⟶ X)

/-- The quotient ring and open immersion presenting the inverse image.
The square is a categorical pullback. -/
structure Chart where
  ideal : Ideal R
  inc : Spec (.of (R ⧸ ideal)) ⟶ Y
  square : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ideal))) inc i f

theorem chart_exists [IsClosedImmersion f] : Nonempty (Chart f i) := by
  obtain ⟨I,e,h⟩ := (IsClosedImmersion.Spec_iff (f := pullback.fst i f)).mp inferInstance
  have he : e.inv ≫ pullback.fst i f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [h,Iso.inv_hom_id_assoc]
  refine ⟨⟨I,e.inv ≫ pullback.snd i f,IsPullback.of_iso_pullback ⟨?_⟩ e.symm he rfl⟩⟩
  rw [← he,Category.assoc,Category.assoc,pullback.condition]

def chart [IsClosedImmersion f] := (chart_exists f i).some

namespace Chart

variable {f i} (C : Chart f i)

abbrev ring := R ⧸ C.ideal
def proj : R →ₐ[K] C.ring := Ideal.Quotient.mkₐ K C.ideal

instance [IsOpenImmersion i] : IsOpenImmersion C.inc := MorphismProperty.of_isPullback C.square inferInstance

theorem opens [IsOpenImmersion i] : C.inc.opensRange = f ⁻¹ᵁ i.opensRange := by
  have h := Scheme.Hom.opensRange_comp_of_isIso C.square.isoPullback.hom (pullback.snd i f)
  simpa only [C.square.isoPullback_hom_snd,Scheme.Hom.opensRange_pullbackSnd] using h

variable (k : X ⟶ Spec (.of K)) (hi : i ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K R)))

include hi in
theorem base : C.inc ≫ f ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K C.ring)) := by
  rw [← Category.assoc,← C.square.w,Category.assoc,hi,← Spec.map_comp]
  rfl

include hi in
theorem smooth [IsOpenImmersion i] [AlgebraicGeometry.Smooth (f ≫ k)] : Algebra.Smooth K C.ring := by
  have h : AlgebraicGeometry.Smooth (C.inc ≫ f ≫ k) := inferInstance
  rw [C.base k hi,HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)] at h
  exact RingHom.smooth_algebraMap.mp h

variable {g : Z ⟶ X} {j : Spec (.of S) ⟶ X} (D : Chart g j) (E : Chart f j)
  (a : R →ₐ[K] S) (ha : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ i = j) (b : Z ⟶ Y) (hb : b ≫ f = g)

include ha hb in
theorem lift_exists : ∃ t : C.ring →ₐ[K] D.ring, t.comp C.proj = D.proj.comp a ∧
    Spec.map (CommRingCat.ofHom t.toRingHom) ≫ C.inc = D.inc ≫ b := by
  let u := Spec.map (CommRingCat.ofHom (D.proj (K := K)).toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom)
  have huv : u ≫ i = (D.inc ≫ b) ≫ f := by
    dsimp only [u]
    rw [Category.assoc,ha,Category.assoc,hb]
    exact D.square.w
  obtain ⟨l,hl⟩ := Spec.map_surjective (C.square.lift u (D.inc ≫ b) huv)
  have h₁ := C.square.lift_fst u (D.inc ≫ b) huv
  have h₂ := C.square.lift_snd u (D.inc ≫ b) huv
  rw [← hl] at h₁ h₂
  dsimp only [u] at h₁
  rw [← Spec.map_comp,← Spec.map_comp,Spec.map_injective.eq_iff] at h₁
  have he (x : R) : l.hom (C.proj (K := K) x) = D.proj (K := K) (a x) :=
    congrArg (fun t : CommRingCat.of R ⟶ .of D.ring => t.hom x) h₁
  let t : C.ring →ₐ[K] D.ring := ⟨l.hom,fun c => by
    change l.hom (algebraMap K C.ring c) = algebraMap K D.ring c
    rw [← (C.proj (K := K)).commutes,he,a.commutes,D.proj.commutes]⟩
  exact ⟨t,AlgHom.ext he,h₂⟩

def lift : C.ring →ₐ[K] D.ring := (C.lift_exists D a ha b hb).choose

theorem lift_proj (x : R) : C.lift D a ha b hb (C.proj (K := K) x) = D.proj (K := K) (a x) :=
  AlgHom.congr_fun (C.lift_exists D a ha b hb).choose_spec.1 x

theorem lift_inc : Spec.map (CommRingCat.ofHom (C.lift D a ha b hb).toRingHom) ≫ C.inc = D.inc ≫ b :=
  (C.lift_exists D a ha b hb).choose_spec.2

def res : C.ring →ₐ[K] E.ring := C.lift E a ha (𝟙 _) (Category.id_comp f)

theorem res_proj (x : R) : C.res E a ha (C.proj (K := K) x) = E.proj (K := K) (a x) :=
  C.lift_proj E a ha (𝟙 _) _ x

theorem res_inc : Spec.map (CommRingCat.ofHom (C.res E a ha).toRingHom) ≫ C.inc = E.inc :=
  (C.lift_inc E a ha (𝟙 _) _).trans (Category.comp_id _)

theorem localizes {z : R} (h : Proper.Localized a.toRingHom z) :
    Proper.Localized (C.res E a ha).toRingHom (C.proj (K := K) z) := by
  apply localized (q := (E.proj (K := K)).toRingHom) _ h
  apply IsPullback.of_bot (t := C.square)
  · rw [ha,C.res_inc]
    exact E.square
  · rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => (C.res_proj E a ha x).symm

end Chart

end SharpPeriods.SmoothProj.Closed
