module

public import PeriodTransverseSpecialization.Quotient

@[expose] public section

/-!
# Nearby comparison for the tensor restriction without choosing coordinates
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Principal smooth closed embeddings
-/

section t9model

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
structure Divisor (p : R →ₐ[ℂ] S) (g : R) : Prop where
  onto : Surjective p
  kernel : RingHom.ker p = Ideal.span {g}
  regular : IsRegular g

namespace Divisor
variable {p : R →ₐ[ℂ] S} {g : R} (T : Divisor p g)
include T
theorem zero (r : R) : p r=0 ↔ g ∣ r := by
  change r ∈ RingHom.ker p ↔ _
  rw [T.kernel,Ideal.mem_span_singleton]

theorem kills : p g=0 := (T.zero g).mpr dvd_rfl

variable [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S]
theorem transverse : Transverse g := smooth p g T.onto T.kernel T.regular
theorem lift (δ : Derivation ℂ S S) :
    ∃ d : Derivation ℂ R R,d g=0 ∧ FormalConnection.Related p d δ :=
  lifts p g T.onto T.kills T.transverse δ
end Divisor

end t9model

/-!
## Intrinsic covariant derivative on the restriction
-/

section t9pull

open FormalConnection
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S] {p : R →ₐ[ℂ] S} {g : R} (T : Divisor p g)
variable {M L : Type} [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [Module S L]
  (F : Flat R M) {q : M →ₗ[R] L} (b : Restricts q g)
  (hs : ∀ (a : R) v,q (a • v) = p a • q v)

def operator (δ : Derivation ℂ S S) (w : L) :=
  q (F.apply (T.lift δ).choose (b.onto w).choose)

omit [Module S L] in
theorem apply_lift (δ : Derivation ℂ S S) (d : Derivation ℂ R R) (e : Related p d δ) (v : M) :
    operator T F b δ (q v) = q (F.apply d v) := by
  let t := (T.lift δ).choose
  let w := (b.onto (q v)).choose
  have ht : t g=0 := (T.lift δ).choose_spec.1
  have hw : q w=q v := (b.onto (q v)).choose_spec
  have z (a : M) : q (g • a)=0 := (b.kernel _).mpr ⟨a,rfl⟩
  obtain ⟨u,hu⟩ := (b.kernel (w-v)).mp (by rw [map_sub,hw,sub_self])
  have hv : q (F.apply t w) = q (F.apply t v) := by
    rw [← sub_eq_zero,← map_sub,← map_sub,← hu,F.leibniz,ht,zero_smul,zero_add,z]
  obtain ⟨s,hk⟩ := divisible g (t-d) (fun x => (T.zero _).mp (by
    rw [Derivation.sub_apply,map_sub,← (T.lift δ).choose_spec.2 x,← e x,sub_self]))
  change q (F.apply t w) = _
  rw [hv,← sub_eq_zero,← map_sub,← AddMonoidHom.sub_apply,← map_sub,hk,map_smul,AddMonoidHom.smul_apply,z]

def derivative (δ : Derivation ℂ S S) : L →+ L where
  toFun := operator T F b δ
  map_zero' := by
    obtain ⟨d,_,hd⟩ := T.lift δ
    rw [← map_zero q,apply_lift T F b δ d hd,map_zero]
  map_add' x y := by
    obtain ⟨d,_,hd⟩ := T.lift δ
    obtain ⟨u,rfl⟩ := b.onto x
    obtain ⟨v,rfl⟩ := b.onto y
    rw [← map_add q,apply_lift T F b δ d hd]
    simp only [apply_lift T F b δ d hd,map_add]

omit [Module S L] in
theorem at_lift {δ : Derivation ℂ S S} {d : Derivation ℂ R R} (e : Related p d δ) (v : M) :
    derivative T F b δ (q v) = q (F.apply d v) := apply_lift T F b δ d e v

def directions : Derivation ℂ S S →ₗ[S] (L →+ L) where
  toFun := derivative T F b
  map_add' δ τ := by
    obtain ⟨d,_,hd⟩ := T.lift δ
    obtain ⟨t,_,ht⟩ := T.lift τ
    have e : Related p (d+t) (δ+τ) := fun x => by rw [Derivation.add_apply,Derivation.add_apply,map_add,hd,ht]
    refine AddMonoidHom.ext fun w => ?_
    obtain ⟨v,rfl⟩ := b.onto w
    rw [AddMonoidHom.add_apply,at_lift T F b e,at_lift T F b hd,at_lift T F b ht,
      map_add,AddMonoidHom.add_apply,map_add]
  map_smul' c δ := by
    obtain ⟨a,rfl⟩ := T.onto c
    obtain ⟨d,_,hd⟩ := T.lift δ
    have e : Related p (a • d) (p a • δ) := fun x => by
      simp only [Derivation.smul_apply,smul_eq_mul,map_mul,hd x]
    refine AddMonoidHom.ext fun w => ?_
    obtain ⟨v,rfl⟩ := b.onto w
    rw [AddMonoidHom.smul_apply,at_lift T F b e,at_lift T F b hd,
      map_smul,AddMonoidHom.smul_apply,hs,RingHom.id_apply]

end t9pull

/-!
## The nearby connection agrees with flat pullback along the divisor
-/

section t9conn

open FormalConnection
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S] {p : R →ₐ[ℂ] S} {g : R} (T : Divisor p g)
variable {M L : Type} [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [Module S L]
  (F : Flat R M) {q : M →ₗ[R] L} (b : Restricts q g)
  (hs : ∀ (a : R) v,q (a • v) = p a • q v)

def pullback : Flat S L where
  apply := directions T F b hs
  leibniz δ a w := by
    obtain ⟨d,_,hd⟩ := T.lift δ
    obtain ⟨c,rfl⟩ := T.onto a
    obtain ⟨v,rfl⟩ := b.onto w
    change derivative T F b δ (p c • q v) = δ (p c) • q v + p c • derivative T F b δ (q v)
    rw [← hs,at_lift T F b hd,F.leibniz,map_add,hs,hs,hd,at_lift T F b hd]
  bracket δ τ ρ hr w := by
    obtain ⟨d,_,hd⟩ := T.lift δ
    obtain ⟨t,_,ht⟩ := T.lift τ
    let r := Variation.Coordinates.commutator d t
    have he : Related p r ρ := fun x => by
      change ρ (p x) = p (d (t x) - t (d x))
      rw [hr,hd,ht,hd,ht,map_sub]
    obtain ⟨v,rfl⟩ := b.onto w
    change derivative T F b ρ (q v) =
      derivative T F b δ (derivative T F b τ (q v)) - derivative T F b τ (derivative T F b δ (q v))
    rw [at_lift T F b he,at_lift T F b ht,at_lift T F b hd,at_lift T F b hd,at_lift T F b ht,
      F.bracket d t r (fun _ => rfl),map_sub]

def Pulls (p : R →ₐ[ℂ] S) (F : Flat R M) (q : M →ₗ[R] L) (G : Flat S L) :=
  ∀ δ d,Related p d δ → ∀v,G.apply δ (q v) = q (F.apply d v)

theorem pulls : Pulls p F q (pullback T F b hs) := fun δ d h v => apply_lift T F b δ d h v

include T b hs in
theorem restriction : ∃! G,Pulls p F q G := by
  refine ⟨pullback T F b hs,pulls T F b hs,fun G hG => ?_⟩
  suffices e : G.apply = (pullback T F b hs).apply by
    generalize pullback T F b hs = H at *
    cases G;cases H;cases e;rfl
  refine LinearMap.ext fun δ => AddMonoidHom.ext fun w => ?_
  obtain ⟨d,_,hd⟩ := T.lift δ
  obtain ⟨v,rfl⟩ := b.onto w
  rw [hG δ d hd,pulls T F b hs δ d hd]

variable [Module.Finite R M] [Module.Projective R M] (A : KM F g)
def Restriction (G : Flat S L) (e : L ≃ₗ[R] supported A) :=
  (∀v,e (q v) = sectionMap A (top A T.transverse) v) ∧
  (∀δ d (hd : d g=0),Related p d δ → ∀w,e (G.apply δ w) = action A d hd (e w)) ∧
  (∀P : ℕ → Submodule R M,Antitone P → (∀j,Saturated g (P j)) →
    ((P 0).map q).map e.toLinearMap = (induced A 1 (flag P)).comap (supported A).subtype)

include b in
theorem compare {G : Flat S L} (hG : Pulls p F q G) :
    ∃! e,Restriction (q := q) T F A G e := by
  have h := top A T.transverse
  exact ⟨iso A h q b,⟨on_section A h q b,fun δ d hd he =>
    on_field A h q b _ d hd (hG δ d he),on_flag A h q b⟩,fun e he => unique A h q b e he.1⟩

end t9conn

/-!
## Nearby comparison for the tensor restriction without choosing coordinates
-/

section t9explicit

open FormalConnection
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S] {p : R →ₐ[ℂ] S} {g : R} (T : Divisor p g)
variable {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
  (F : Flat R M) (A : KM F g)
open scoped TensorProduct

def Comparison := letI := p.toRingHom.toAlgebra
  let q := TensorProduct.mk R S M 1
  (∃! G : Flat S (S ⊗[R] M),Pulls p F q G) ∧
    ∀ G,Pulls p F q G → ∃! e,Restriction (q := q) T F A G e

theorem nearby : Comparison T F A := by
  let _ := p.toRingHom.toAlgebra
  let q := TensorProduct.mk R S M 1
  have b : Restricts q g := tensor g T.onto T.kernel
  have hs (r : R) (v : M) : q (r • v) = p r • q v := by
    rw [map_smul,← IsScalarTower.algebraMap_smul S r (q v)]
    rfl
  exact ⟨restriction T F b hs,fun G he => compare T F b A he⟩

include T in
theorem canonical :
    Comparison T F (SpecializationAffine.canonical g F) ∧
      N (SpecializationAffine.canonical g F) 1 = 0 ∧
      ∀ a : ℚ,a<1 → Subsingleton (Piece (SpecializationAffine.canonical g F) a) := by
  have h := top (SpecializationAffine.canonical g F) T.transverse
  exact ⟨nearby T F _,no_residue _ h,fun _ ha => early_vanish _ h ha⟩

end t9explicit

end
end SharpPeriods.TransverseSpecialization
