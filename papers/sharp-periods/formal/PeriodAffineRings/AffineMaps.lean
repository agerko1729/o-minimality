module

public import PeriodHartshorne.Present
public import PeriodStokes.Description

@[expose] public section

/-!
# Affine complex points from finite-type rings

Choose any finite system of algebra generators.
The points of a closed locus are exactly the
common zeros of the relations and the ideal.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes
open scoped Classical

namespace SharpPeriods.AffineRings

abbrev P (m : ℕ) := MvPolynomial (Fin m) ℂ

variable {m : ℕ}

def decode (x : RealSpace (m+m)) (i : Fin m) : ℂ := ⟨initial x i,suffix x i⟩

def encode (x : Fin m → ℂ) := Fin.append (fun i => (x i).re) (fun i => (x i).im)

theorem decode_encode (x : Fin m → ℂ) : decode (encode x) = x := by
  funext i
  simp only [decode,encode,initial_append,suffix_append]

theorem encode_decode (x : RealSpace (m+m)) : encode (decode x) = x := append_split x

variable (A : Type) [CommRing A] [Algebra ℂ A]

structure Affine where
  number : ℕ
  π : P number →ₐ[ℂ] A
  onto : Function.Surjective π

def affine [Algebra.FiniteType ℂ A] : Affine A := by
  have h : Nonempty (Affine A) := by
    obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp (inferInstance : Algebra.FiniteType ℂ A)
    let e := MvPolynomial.renameEquiv ℂ (Fintype.equivFin ↥s).symm
    exact ⟨⟨_,f.comp e.toAlgHom,hf.comp e.surjective⟩⟩
  exact h.some

namespace Affine

variable {A} (E : Affine A)

abbrev dim := E.number + E.number

abbrev Polynomial := P E.number

abbrev Ambient := RealSpace E.dim

def gen (i : Fin E.number) : A := E.π (MvPolynomial.X i)

def lift (a : A) : E.Polynomial := (E.onto a).choose

theorem lift_eq (a : A) : E.π (E.lift a) = a := (E.onto a).choose_spec

def store (f : A →ₐ[ℂ] ℂ) : E.Ambient := encode (f ∘ E.gen)

def ev (x : E.Ambient) : E.Polynomial →ₐ[ℂ] ℂ := MvPolynomial.aeval (decode x)

def value (a : A) (x : E.Ambient) := E.ev x (E.lift a)

theorem ev_store (f : A →ₐ[ℂ] ℂ) : E.ev (E.store f) = f.comp E.π := by
  refine MvPolynomial.algHom_ext fun i => ?_
  unfold ev store
  rw [decode_encode,MvPolynomial.aeval_X]
  rfl

theorem value_store (a : A) (f : A →ₐ[ℂ] ℂ) : E.value a (E.store f) = f a := by
  rw [value,ev_store,AlgHom.comp_apply,lift_eq]

theorem injective : Function.Injective E.store := by
  intro f g h
  exact AlgHom.ext fun a => by rw [← E.value_store a f,h,E.value_store]

def locus (I : Ideal A) : Set E.Ambient := {x | I.comap E.π ≤ RingHom.ker (E.ev x).toRingHom}

variable {I : Ideal A} {x : E.Ambient}

theorem vanishes (hx : x ∈ E.locus I) {a : A} (ha : a ∈ I) : E.value a x = 0 := by
  apply hx
  change E.π (E.lift a) ∈ I
  rwa [lift_eq]

def point (hx : x ∈ E.locus I) : A →ₐ[ℂ] ℂ :=
  AlgHom.liftOfSurjective E.π E.onto (E.ev x) (by
    intro p hp
    apply hx
    change E.π p ∈ I
    rw [show E.π p = 0 from hp]
    exact I.zero_mem)

theorem point_apply (hx : x ∈ E.locus I) (p : E.Polynomial) : E.point hx (E.π p) = E.ev x p :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem point_value (hx : x ∈ E.locus I) (a : A) : E.point hx a = E.value a x := by
  unfold value
  rw [← E.point_apply hx,lift_eq]

theorem store_point (hx : x ∈ E.locus I) : E.store (E.point hx) = x := by
  have he : E.point hx ∘ E.gen = decode x := funext fun i =>
    (E.point_apply hx _).trans (MvPolynomial.aeval_X _ _)
  rw [store,he,encode_decode]

theorem store_mem {f : A →ₐ[ℂ] ℂ} (hf : I ≤ RingHom.ker f.toRingHom) : E.store f ∈ E.locus I := by
  intro p hp
  change E.ev (E.store f) p = 0
  rw [ev_store]
  exact hf hp

theorem locus_iff : x ∈ E.locus I ↔ ∃ f : A →ₐ[ℂ] ℂ, I ≤ RingHom.ker f.toRingHom ∧ E.store f = x :=
  ⟨fun h => ⟨E.point h,fun a ha => (E.point_value h a).trans (E.vanishes h ha),E.store_point h⟩,
    fun ⟨_,hf,he⟩ => he ▸ E.store_mem hf⟩

end Affine

end SharpPeriods.AffineRings

end

/-!
## Real coordinates for complex polynomial maps

Both parts of each coordinate are real
polynomials. The formula on the ambient
real space is smooth everywhere.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open scoped Classical

namespace SharpPeriods.AffineRings

variable {n m : ℕ}

structure CPoly (f : RealSpace m → ℂ) : Prop where
  real : Poly (fun x => (f x).re)
  imag : Poly (fun x => (f x).im)
  smooth : ContDiff ℝ 2 f

namespace CPoly

variable {f g : RealSpace m → ℂ}

theorem const (c : ℂ) : CPoly (fun _ : RealSpace m => c) :=
  ⟨Poly.const _, Poly.const _,contDiff_const⟩

theorem add (h : CPoly f) (j : CPoly g) : CPoly (fun x => f x + g x) :=
  ⟨h.real.add j.real,h.imag.add j.imag,h.smooth.add j.smooth⟩

theorem mul (h : CPoly f) (j : CPoly g) : CPoly (fun x => f x * g x) :=
  ⟨by simpa only [Complex.mul_re] using (h.real.mul j.real).sub (h.imag.mul j.imag),
    by simpa only [Complex.mul_im] using (h.real.mul j.imag).add (h.imag.mul j.real),h.smooth.mul j.smooth⟩

theorem copy {u : RealSpace n → RealSpace m} (h : CPoly f) (hu : Copy u) : CPoly (f ∘ u) := by
  have hw : ContDiff ℝ 2 u := by
    obtain ⟨q,hq⟩ := hu
    apply contDiff_pi.mpr
    intro i
    simp only [hq]
    exact contDiff_apply ℝ _ _
  exact ⟨h.real.pre hu,h.imag.pre hu,h.smooth.comp hw⟩

theorem coord (i : Fin m) : CPoly (fun x : RealSpace (m+m) => decode x i) := by
  have hh {p : RealSpace (m+m) → RealSpace m} (hp : Copy p) :
      ContDiff ℝ 2 (fun x : RealSpace (m+m) => (p x i : ℂ)) := by
    obtain ⟨u,hu⟩ := hp
    simp only [hu]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ _ (u i))
  have he : (fun x : RealSpace (m+m) => decode x i) =
      (fun x => (initial x i : ℂ) + (suffix x i : ℂ) * Complex.I) :=
    funext fun x => (Complex.re_add_im (decode x i)).symm
  refine ⟨Tuple.copy (Copy.left m m) i,Tuple.copy (Copy.right m m) i,?_⟩
  rw [he]
  exact (hh (Copy.left m m)).add ((hh (Copy.right m m)).mul contDiff_const)

theorem eval (p : P m) : CPoly (fun x => MvPolynomial.aeval (decode x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const (m := m+m) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.aeval_X] using hp.mul (coord i)

theorem eqv (h : CPoly f) (j : CPoly g) : Described (fun x => f x = g x) :=
  ((h.real.eqv j.real).both (h.imag.eqv j.imag)).of_iff fun _ =>
    ⟨fun he => Complex.ext he.1 he.2,fun he => ⟨congrArg _ he,congrArg _ he⟩⟩

theorem semi (h : CPoly f) : Hartshorne.Semi f := by
  intro i
  have hq : Poly (fun x => Hartshorne.part i (f x)) := by
    unfold Hartshorne.part
    split
    · exact h.real
    · exact h.imag
  exact (Tuple.copy (Copy.right m 1) 0).eqv (hq.pre (Copy.left m 1))

end CPoly

namespace Affine

variable {A : Type} [CommRing A] [Algebra ℂ A] (E : Affine A) (I : Ideal A)

theorem polynomial (b : A) : CPoly (E.value b) := CPoly.eval _

theorem finite_equations : ∃ s : Finset E.Polynomial, ∀ x,
    x ∈ E.locus I ↔ ∀ p ∈ s, E.ev x p = 0 := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (I.comap E.π)
  refine ⟨s,fun x => ?_⟩
  change I.comap E.π ≤ RingHom.ker (E.ev x).toRingHom ↔ _
  rw [← hs,Submodule.span_le]
  rfl

theorem described : Described (· ∈ E.locus I) := by
  obtain ⟨s,hs⟩ := E.finite_equations I
  have he := Described.all (fun p : ↥s => (CPoly.eval p.val).eqv (CPoly.const 0))
  refine he.of_iff (fun x => ?_)
  rw [hs]
  exact ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h p p.2⟩

end Affine

end SharpPeriods.AffineRings

end

/-!
## Affine maps and fibers

Precomposition on complex points has a
polynomial extension in the chosen real
coordinates. The fibers and graphs admit
finite sign descriptions.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes SharpPeriods.Volumes SharpPeriods.Stokes.Description
open scoped Classical

namespace SharpPeriods.AffineRings.Affine

variable {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (E : Affine A) (F : Affine B) (H : Affine C) (f : A →ₐ[ℂ] B)

def pre (x : F.Ambient) : E.Ambient := encode fun i => F.value (f (E.gen i)) x

theorem pre_store (g : B →ₐ[ℂ] ℂ) : E.pre F f (F.store g) = E.store (g.comp f) := by
  unfold pre
  simp only [value_store]
  rfl

theorem pre_smooth : ContDiff ℝ 2 (E.pre F f) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [pre,encode,Fin.append_left]
    exact Complex.reCLM.contDiff.comp (F.polynomial _).smooth
  | right i =>
    simp only [pre,encode,Fin.append_right]
    exact Complex.imCLM.contDiff.comp (F.polynomial _).smooth

theorem pre_poly : Tuple (E.pre F f) := by
  intro i
  cases i using Fin.addCases with
  | left i => simp only [pre,encode,Fin.append_left]; exact (F.polynomial _).real
  | right i => simp only [pre,encode,Fin.append_right]; exact (F.polynomial _).imag

theorem pre_along {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f) {x : F.Ambient} (hx : x ∈ F.locus J) :
    E.pre F f x ∈ E.locus I := by
  obtain ⟨g,hg,rfl⟩ := F.locus_iff.mp hx
  rw [pre_store]
  exact E.store_mem (fun _ ha => hg (h ha))

theorem pre_value (b : A) {J : Ideal B} {x : F.Ambient} (hx : x ∈ F.locus J) :
    E.value b (E.pre F f x) = F.value (f b) x := by
  obtain ⟨_,_,rfl⟩ := F.locus_iff.mp hx
  rw [pre_store,value_store,value_store,AlgHom.comp_apply]

theorem pre_comp (g : B →ₐ[ℂ] C) {I : Ideal C} {x : H.Ambient} (hx : x ∈ H.locus I) :
    E.pre F f (F.pre H g x) = E.pre H (g.comp f) x := by
  obtain ⟨z,_,rfl⟩ := H.locus_iff.mp hx
  rw [pre_store,pre_store,pre_store,AlgHom.comp_assoc]

def fiber (J : Ideal B) (y : E.Ambient) := {x ∈ F.locus J | E.pre F f x = y}

theorem fiber_iff (J : Ideal B) (y : E.Ambient) (x : F.Ambient) :
    x ∈ E.fiber F f J y ↔ ∃ g : B →ₐ[ℂ] ℂ,
      J ≤ RingHom.ker g.toRingHom ∧ E.store (g.comp f) = y ∧ F.store g = x := by
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨g,hg,rfl⟩ := F.locus_iff.mp hx
    exact ⟨g,hg,by rwa [pre_store] at he,rfl⟩
  · rintro ⟨g,hg,he,rfl⟩
    exact ⟨F.store_mem hg,(E.pre_store F f g).trans he⟩

theorem fiber_described (J : Ideal B) :
    Described (fun z : RealSpace (E.dim+F.dim) => suffix z ∈ E.fiber F f J (initial z)) :=
  ((F.described J).pull (Tuple.copy (Copy.right ..))).both
    (((E.pre_poly F f).pre (Copy.right ..)).eqv (Tuple.copy (Copy.left ..)))

theorem base_value (J : Ideal B) (y : E.Ambient) {x : F.Ambient} (hx : x ∈ E.fiber F f J y) (b : A) :
    F.value (f b) x = E.value b y := by rw [← E.pre_value F f b hx.1,hx.2]

end SharpPeriods.AffineRings.Affine