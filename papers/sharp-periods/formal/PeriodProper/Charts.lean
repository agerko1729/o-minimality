module

public import PeriodSheaves.Modules
public import PeriodSpread.Theorem

@[expose] public section

/-!
# Localization of the integral affine rings
-/

namespace SharpPeriods.Proper

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Normalized projective charts over a supporting subring
-/

section Resid

open SharpPeriods.Spread Koszul
open scoped Classical

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (P : Local K R) (S : Subring K)

abbrev Model := P.entry S

instance algebra : Algebra S (Model P S) := ((P.eval S).comp MvPolynomial.C).toAlgebra

theorem algebra_value (a : S) : (algebraMap S (Model P S) a).val = algebraMap K R a := P.eval_const S a

theorem noetherian [IsNoetherianRing S] : IsNoetherianRing (Model P S) :=
  isNoetherianRing_of_surjective _ _ (P.eval S) (P.map S).rangeRestrict_surjective

theorem extend_unit {a : R} (h : IsUnit a) : ∀ᶠ S in large K, ∀ ha : a ∈ P.entry S, IsUnit (⟨a,ha⟩ : Model P S) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  filter_upwards [P.element b] with _ hk ha
  exact isUnit_iff_exists_inv.mpr ⟨⟨b,hk⟩,Subtype.ext hb⟩

variable {T : Type} [CommRing T] [Algebra K T] (Q : Local K T) (f : R →ₐ[K] T)
  (h : MapsTo f (P.entry S) (Q.entry S))

def restrict : Model P S →ₐ[S] Model Q S where
  toFun x := ⟨f x,h x.2⟩
  map_one' := Subtype.ext (map_one f)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.val b.val)
  map_mul' a b := Subtype.ext (map_mul f a.val b.val)
  commutes' c := by
    apply Subtype.ext
    change f (algebraMap S (Model P S) c).val = _
    rw [algebra_value,algebra_value,f.commutes]

end Resid

/-!
## Spreading the projective incidence and coordinate maps
-/

section Data

open SharpPeriods.Spread Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] (X : Sheaves.Space K R) (P : Spread.Atlas K R) (S : Subring K)

abbrev Rings := fun i => ↥(Model (P i) S)

structure Defined : Prop where
  coords : ∀ i a, X.x i a ∈ (P i).entry S
  map : ∀ i j (h : i ≤ j), MapsTo (X.res h) ((P i).entry S) ((P j).entry S)
  units : ∀ i a, a ∈ i.val → IsUnit (⟨X.x i a,coords i a⟩ : Rings P S i)

theorem defined [Fintype ι] : ∀ᶠ U in large K, Defined X P U := by
  have h (i j : Face ι) : ∀ᶠ U in large K, ∀ h : i ≤ j, MapsTo (X.res h) ((P i).entry U) ((P j).entry U) :=
    eventually_all.mpr fun h => (P i).restriction (P j) (X.res h).toRingHom (X.res h).commutes
  have hi (i : Face ι) (a : ι) : ∀ᶠ U in large K, ∀ _ : a ∈ i.val, ∀ ha : X.x i a ∈ (P i).entry U,
      IsUnit (⟨X.x i a,ha⟩ : Rings P U i) :=
    eventually_all.mpr fun ha => extend_unit (P i) (X.invert i a ha)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun a => (P i).element (X.x i a))),
    eventually_all.mpr (fun i => eventually_all.mpr (h i)),
    eventually_all.mpr (fun i => eventually_all.mpr (hi i))] with U h₁ h₂ h₃
  exact ⟨h₁,h₂,fun i a ha => h₃ i a ha _⟩

namespace Defined

variable {X P S} (h : Defined X P S)

def space : Sheaves.Space S (Rings P S) where
  x i a := ⟨X.x i a,h.coords i a⟩
  res g := restrict _ _ _ _ (h.map _ _ g)
  id i x := Subtype.ext (X.id i x.val)
  comp g f x := Subtype.ext (X.comp g f x.val)
  ratio g b := Subtype.ext (X.ratio g b)
  anchor i := Subtype.ext (X.anchor i)
  invert := h.units

theorem res {i j : Face ι} (g : i ≤ j) (x : Rings P S i) :
    (h.space.res g x).val = X.res g x.val := rfl

theorem factor (i j : Face ι) : (h.space.factor i j).val = X.factor i j := by
  change ((P i).entry S).subtype (∏ a ∈ j.val, h.space.x i a) = _
  rw [map_prod]
  rfl

theorem eval (i : Face ι) (p : Coherent.Poly ι S) :
    (h.space.eval i p).val = X.eval i (MvPolynomial.map S.subtype p) := by
  let f := ((P i).entry S).subtype.comp (h.space.eval i).toRingHom
  let g := (X.eval i).toRingHom.comp (MvPolynomial.map S.subtype)
  have he : f = g := MvPolynomial.ringHom_ext (fun a => by
    change (h.space.eval i (MvPolynomial.C a)).val = X.eval i (MvPolynomial.map S.subtype _)
    rw [MvPolynomial.map_C,Sheaves.Space.eval,Sheaves.Space.eval,MvPolynomial.aeval_C,MvPolynomial.aeval_C,algebra_value]
    rfl) (fun j => by
    change (h.space.eval i (MvPolynomial.X j)).val = X.eval i (MvPolynomial.map S.subtype _)
    rw [MvPolynomial.map_X,Sheaves.Space.eval_X,Sheaves.Space.eval_X]
    rfl)
  exact DFunLike.congr_fun he p

end Defined

end Data

/-!
## A finite test for clearing denominators
-/

section Clear

open SharpPeriods.Spread Koszul

variable {A : Type*} [CommRing A] (V : Subring A) (b : A) (hb : b ∈ V)

def clear : Subring A where
  carrier := {x | ∃ n : ℕ, b^n*x ∈ V}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l,?_⟩
    rw [mul_add]
    refine V.add_mem ?_ ?_
    · rw [add_comm,pow_add,mul_assoc]; exact V.mul_mem (V.pow_mem hb _) hk
    · rw [pow_add,mul_assoc]; exact V.mul_mem (V.pow_mem hb _) hl
  neg_mem' := by
    rintro x ⟨k,hk⟩
    exact ⟨k,by rw [mul_neg]; exact V.neg_mem hk⟩
  mul_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨k+l,by rw [pow_add,mul_mul_mul_comm]; exact V.mul_mem hk hl⟩

theorem le_clear : V ≤ clear V b hb := fun _ h => ⟨0,by simpa using h⟩

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (P : Local K R) (S : Subring K)

def gen (i : Fin P.patch.m) : Model P S := ⟨P.coord i,P.coord_mem S i⟩

theorem eval_gen (i : Fin P.patch.m) : P.eval S (MvPolynomial.X i) = gen P S i := by
  apply Subtype.ext
  change P.patch.poly (MvPolynomial.map S.subtype _) = _
  rw [MvPolynomial.map_X]
  rfl

theorem generates (U : Subring (Model P S)) (hc : ∀ s, algebraMap S (Model P S) s ∈ U)
    (hg : ∀ i, gen P S i ∈ U) (x : Model P S) : x ∈ U := by
  obtain ⟨p,rfl⟩ := (P.map S).rangeRestrict_surjective x
  exact Arithmetic.eval_inside (P.eval S) U hc (fun i => by rw [eval_gen]; exact hg i) p

end Clear

/-!
## Projective coordinate generation over the ring of definition
-/

section Quotient

open SharpPeriods.Spread Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {X : Sheaves.Space K R}
  (P : Spread.Atlas K R) (hq : X.Quotient) (i : Face ι)

include hq in
theorem quotient_var (a : Fin (P i).patch.m) : ∀ᶠ S in large K, ∀ h : Defined X P S,
    ∃ n : ℕ, h.space.factor i i ^ n * gen (P i) S a ∈ (h.space.eval i).toRingHom.range := by
  obtain ⟨k,p,hp⟩ := hq i ((P i).coord a)
  filter_upwards [polynomial p] with S hs h
  obtain ⟨r,hr⟩ := hs
  refine ⟨k,r,Subtype.ext ?_⟩
  change (h.space.eval i r).val = (h.space.factor i i).val ^ k * (P i).coord a
  rw [h.eval,hr,h.factor,hp]

include hq in
theorem quotient_at : ∀ᶠ S in large K, ∀ h : Defined X P S, ∀ x : Rings P S i,
    ∃ (k : ℕ) (p : Coherent.Poly ι S), h.space.factor i i ^ k * x = h.space.eval i p := by
  filter_upwards [eventually_all.mpr (quotient_var P hq i)] with S hs h x
  let f := h.space.eval i
  let W := f.toRingHom.range
  let b := h.space.factor i i
  have hb : b ∈ W := ⟨_,h.space.eval_prod i i⟩
  have hc (a : S) : algebraMap S (Rings P S i) a ∈ W := ⟨_,f.commutes a⟩
  obtain ⟨k,t,ht⟩ := generates (P i) S (clear W b hb) (fun a => le_clear W b hb (hc a)) (fun a => hs a h) x
  exact ⟨k,t,ht.symm⟩

include hq in
theorem quotient [Fintype ι] : ∀ᶠ S in large K, ∀ h : Defined X P S, h.space.Quotient :=
  (eventually_all.mpr (quotient_at P hq)).mono fun _ hs h i => hs i h

end Quotient

/-!
## Localization of the integral affine rings
-/

section Localized

open SharpPeriods.Spread Koszul Sheaves
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {X : Sheaves.Space K R}
  (P : Spread.Atlas K R) (hl : X.Localized) (i j : Face ι)

include hl in
theorem localized_var (a : Fin (P (join i j)).patch.m) : ∀ᶠ S in large K, ∀ h : Defined X P S,
    ∃ n : ℕ, h.space.res (left i j) (h.space.factor i j) ^ n * gen (P (join i j)) S a ∈
      (h.space.res (left i j)).toRingHom.range := by
  obtain ⟨n,y,hy⟩ := (hl i j).1 ((P (join i j)).coord a)
  filter_upwards [(P i).element y] with S hs h
  refine ⟨n,⟨y,hs⟩,Subtype.ext ?_⟩
  change X.res (left i j) y = X.res (left i j) (h.space.factor i j).val ^ n * (P (join i j)).coord a
  rw [h.factor,hy]

include hl in
theorem localized_at : ∀ᶠ S in large K, ∀ h : Defined X P S, ∀ x : Rings P S (join i j),
    ∃ (k : ℕ) (y : Rings P S i), h.space.res (left i j) y = h.space.res (left i j) (h.space.factor i j)^k * x := by
  filter_upwards [eventually_all.mpr (localized_var P hl i j)] with S hs h x
  let f := h.space.res (left i j)
  let W := f.toRingHom.range
  let b := f (h.space.factor i j)
  have hb : b ∈ W := ⟨_,rfl⟩
  have hc (a : S) : algebraMap S (Rings P S (join i j)) a ∈ W := ⟨_,f.commutes a⟩
  exact generates (P (join i j)) S (clear W b hb) (fun a => le_clear W b hb (hc a)) (fun a => hs a h) x

include hl in
theorem localized [Fintype ι] : ∀ᶠ S in large K, ∀ h : Defined X P S, h.space.Localized := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (localized_at P hl i))] with S hs h i j
  refine ⟨hs i j h,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := (hl i j).2 x.val (congrArg Subtype.val hx)
  refine ⟨k,Subtype.ext ?_⟩
  change (h.space.factor i j).val ^ k * x.val = 0
  rw [h.factor,hk]

end Localized

end
end SharpPeriods.Proper
