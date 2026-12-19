module

public import PeriodGenericCover.Regions

@[expose] public section

/-!
# Recovering the algebra maps between affine intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible

variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
  [Algebra K R] [Algebra K S] [Algebra K T]

abbrev spec (r : R →ₐ[K] S) := Spec.map (CommRingCat.ofHom r.toRingHom)

theorem compose (t : S →ₐ[K] T) (r : R →ₐ[K] S) : spec (t.comp r) = spec t ≫ spec r :=
  Spec.map_comp (CommRingCat.ofHom r.toRingHom) (CommRingCat.ofHom t.toRingHom)

theorem recover {r t : R →ₐ[K] S} (h : spec r = spec t) : r = t := by
  have e := Spec.map_injective h
  exact AlgHom.ext (fun x => congrArg (fun w : CommRingCat.of R ⟶ CommRingCat.of S => w.hom x) e)

namespace Region

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {V : Member X}
  {i j k : Fin 2} {U W Z : Set X} (A : Region f V i U R) (B : Region f V j W S)
  (C : Region f V k Z T)

def Induces (e : R →ₐ[K] S) := spec e ≫ A.into = B.into

theorem identity : A.Induces A (AlgHom.id _ _) := by
  change Spec.map (𝟙 _) ≫ A.into = _
  rw [Spec.map_id,Category.id_comp]

theorem unique {a b : R →ₐ[K] S} (ha : A.Induces B a) (hb : A.Induces B b) : a = b :=
  recover ((cancel_mono A.into).mp (ha.trans hb.symm))

theorem composite {r : R →ₐ[K] S} {t : S →ₐ[K] T} (hr : A.Induces B r) (ht : B.Induces C t) :
    A.Induces C (t.comp r) := by
  unfold Induces at *
  rw [compose,Category.assoc,hr,ht]

theorem exists_map (hi : i ≤ j) (hu : W ⊆ U) : ∃ r : R →ₐ[K] S, A.Induces B r := by
  obtain ⟨g,hg⟩ := A.factor B hi hu
  have e : CommRingCat.ofHom (algebraMap K R) ≫ Spec.preimage g = CommRingCat.ofHom (algebraMap K S) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← A.base,← Category.assoc,hg,B.base]
  let r : R →ₐ[K] S := { (Spec.preimage g).hom with
    commutes' := fun x => congrArg (fun w : CommRingCat.of K ⟶ CommRingCat.of S => w.hom x) e }
  refine ⟨r,?_⟩
  change Spec.map (Spec.preimage g) ≫ _ = _
  rwa [Spec.map_preimage]

theorem bijective {r : R →ₐ[K] S} (hr : A.Induces B r) (hi : j ≤ i) (hu : U ⊆ W) :
    Function.Bijective r := by
  obtain ⟨t,ht⟩ := B.exists_map A hi hu
  have u := A.unique A (A.composite B A hr ht) A.identity
  have v := B.unique B (B.composite A B ht hr) B.identity
  exact ⟨(show Function.LeftInverse t r from AlgHom.congr_fun u).injective,
    (show Function.RightInverse t r from AlgHom.congr_fun v).surjective⟩

end Region

end SharpPeriods.GenericCover
