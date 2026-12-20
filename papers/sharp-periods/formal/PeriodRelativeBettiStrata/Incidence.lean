module

public import PeriodRelativeBettiStrata.Profile
public import PeriodRelativeBettiStrata.Lift
public import PeriodSchemes.Coordinates

@[expose] public section

/-!
# Equations for every labeled fiber of an affine projection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set MvPolynomial
open scoped Classical AffineRings

variable {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
  (E : AffineRings.Affine A)

theorem coord_continuous : Continuous (Schemes.coords E) :=
  continuous_pi fun j => AffineRings.continuous_eval (E.gen j)

theorem coord_reflect (Z : Type) [TopologicalSpace Z] (f : Z → Pt A)
    (hf : Continuous (Schemes.coords E ∘ f)) : Continuous f := by
  apply (AffineRings.continuous_iff _).mpr
  intro a
  simp_rw [← Schemes.eval_coords E _ a]
  exact (E.lift a).continuous_eval.comp hf

def constant {m : ℕ} (p : Poly m) : vars R m := MvPolynomial.map (algebraMap ℂ R) p

@[simp] theorem constant_eval {m : ℕ} (p : Poly m) (x : Pt R) (v : Space m) :
    chart x v (constant p) = MvPolynomial.eval v p := by
  change eval₂ x.toRingHom v _ = _
  rw [constant,eval₂_map]
  have he : x.toRingHom.comp (algebraMap ℂ R) = RingHom.id ℂ := by ext; simp
  rw [he]
  rfl

variable {J Y : Type} (d : J → A) (c : J → R)

def equality (i : J) : vars R E.number := constant (E.lift (d i)) - MvPolynomial.C (c i)

theorem equality_eval (x : Pt R) (y : Pt A) (i : J) :
    chart x (Schemes.coords E y) (equality E d c i) = 0 ↔ y (d i) = x (c i) := by
  rw [equality,map_sub,sub_eq_zero,constant_eval,Schemes.eval_coords]
  simp [chart]

variable [Fintype J] (u : Pt A → Y) (φ : Y → Pt R)

theorem incidence (eqn : ∀ z y, u z = y ↔ ∀ j, z (d j) = φ y (c j)) (w : Finset A) :
    ∃ S : Finset (vars R E.number), ∀ x y v v', Same S (chart (φ x) v) (chart (φ y) v') →
      (v ∈ Isotopy.image (Schemes.coords E) u x ↔ v' ∈ Isotopy.image (Schemes.coords E) u y) ∧
      ∀ z z', Schemes.coords E z = v → Schemes.coords E z' = v' → Same w z z' := by
  obtain ⟨_,T,_,_,hT⟩ := Schemes.values_constructible E ⊥
  let S := (T ∪ w.image E.lift).image (constant (R := R)) ∪ Finset.univ.image (equality E d c)
  refine ⟨S,fun x y v v' h => ?_⟩
  have hc (p) (hp : p ∈ T ∪ w.image E.lift) : MvPolynomial.eval v p = 0 ↔ MvPolynomial.eval v' p = 0 := by
    simpa only [constant_eval] using h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have hv := hT v v' fun p hp => hc p (Finset.mem_union_left _ hp)
  have ht (i) := h (equality E d c i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  constructor
  · constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨z',_,rfl⟩ := hv.mp (Schemes.coords_in E z)
      exact ⟨z',(eqn z' y).mpr (fun j => (equality_eval E d c _ _ j).mp
        ((ht j).mp ((equality_eval E d c _ _ j).mpr ((eqn z x).mp hz j)))),rfl⟩
    · rintro ⟨z',hz',rfl⟩
      obtain ⟨z,_,rfl⟩ := hv.mpr (Schemes.coords_in E z')
      exact ⟨z,(eqn z x).mpr (fun j => (equality_eval E d c _ _ j).mp
        ((ht j).mpr ((equality_eval E d c _ _ j).mpr ((eqn z' y).mp hz' j)))),rfl⟩
  rintro z z' rfl rfl a ha
  simpa only [Schemes.eval_coords] using hc _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

end SharpPeriods.RelativeBetti.Strata
