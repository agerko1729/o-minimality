module

public import PeriodSpecializationPiece.Arrow

@[expose] public section

/-!
# Variation and the adjacent-grade isomorphisms
-/

namespace SharpPeriods.SpecializationPiece

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Tangential differential operators on a rational specialization
-/

section i7flat

variable {R M N : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (a : ℚ)

theorem preserved (d : Derivation ℂ R R) : MapsTo (along F g d) (above A a) (above A a) := by
  obtain ⟨b,_,he⟩ := gap A a
  rw [he]
  exact (A.stable b).fields d

def field (d : Derivation ℂ R R) : Piece A a →+ Piece A a :=
  ((QuotientAddGroup.map (above A a).toAddSubgroup (above A a).toAddSubgroup
    (along F g d) (preserved A a d)).comp (piece A a).subtype.toAddMonoidHom).codRestrict
    (piece A a).toAddSubgroup (fun w => by
      obtain ⟨v,hv,rfl⟩ := surjective A a w
      exact ⟨along F g d v,(A.stable a).fields d hv,rfl⟩)

theorem on_mark (d : Derivation ℂ R R) {v : Jet M} (h : v ∈ A.V a) :
    field A a d (mark A a v h) = mark A a _ ((A.stable a).fields d h) := rfl

def connection : FormalConnection.Flat R (Piece A a) where
  apply := {
    toFun := field A a
    map_add' d e := by
      refine AddMonoidHom.ext fun w => ?_
      obtain ⟨v,hv,rfl⟩ := surjective A a w
      apply Subtype.ext
      let Q := (above A a).mkQ
      let P := graph F g
      change Q (P.apply (d+e) v) = Q (P.apply d v) + Q (P.apply e v)
      rw [map_add,AddMonoidHom.add_apply,map_add]
    map_smul' c d := by
      refine AddMonoidHom.ext fun w => ?_
      obtain ⟨v,hv,rfl⟩ := surjective A a w
      apply Subtype.ext
      let Q := (above A a).mkQ
      let P := graph F g
      change Q (P.apply (c • d) v) = c • Q (P.apply d v)
      rw [map_smul,AddMonoidHom.smul_apply,map_smul] }
  leibniz d c w := by
    obtain ⟨v,hv,rfl⟩ := surjective A a w
    apply Subtype.ext
    let Q := (above A a).mkQ
    change Q (along F g d (c • v)) = d c • Q v + c • Q (along F g d v)
    rw [leibniz,map_add,map_smul,map_smul]
  bracket d e r h w := by
    obtain ⟨v,hv,rfl⟩ := surjective A a w
    apply Subtype.ext
    let Q := (above A a).mkQ
    let P := graph F g
    change Q (P.apply r v) = Q (P.apply d (P.apply e v)) - Q (P.apply e (P.apply d v))
    rw [P.bracket d e r h,map_sub]

variable [AddCommGroup N] [Module R N] {G : FormalConnection.Flat R N}
  {B : KM G g} {b : ℚ} {A a} {p : Jet M →ₗ[R] Jet N}

theorem Arrow.horizontal (h : Arrow A B a b p) (he : Horizontal (graph F g) (graph G g) p) :
    Horizontal (connection A a) (connection B b) h.map := by
  intro d w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  exact Subtype.ext (congrArg (above B b).mkQ (he d v))

end i7flat

/-!
## Rational nearby and vanishing operators
-/

section i7res

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (a : ℚ)

theorem rising : Arrow A A a (a+1) (target M g) := moving 1 A.x rfl

theorem falling : Arrow A A (a+1) a (up R M) :=
  moving (-1) (fun b => by rw [← sub_eq_add_neg];exact A.d b) (by ring)

theorem closed (b : ℚ) : MapsTo (step M g a) (A.V b) (A.V b) :=
  fun _ h => (A.V b).sub_mem ((A.stable b).E h) ((A.V b).smul_mem _ h)

theorem stable : Arrow A A a a (step M g a) := moving 0 (fun b => by rw [add_zero];exact closed A a b) (add_zero a)

def X := (rising A a).map
def D := (falling A a).map
def N := (stable A a).map

theorem X_horizontal : Horizontal (connection A a) (connection A (a+1)) (X A a) :=
  (rising A a).horizontal (along_target F g)
theorem D_horizontal : Horizontal (connection A (a+1)) (connection A a) (D A a) :=
  (falling A a).horizontal (along_up F g)
theorem N_horizontal : Horizontal (connection A a) (connection A a) (N A a) :=
  (stable A a).horizontal (fun d => along_step F g d a)

theorem power (k : ℕ) : MapsTo (step M g a ^ k) (A.V a) (A.V a) := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => rw [pow_succ'];exact fun _ h => closed _ _ _ (ih h)

theorem iterate (k : ℕ) {v : Jet M} (h : v ∈ A.V a) :
    (N A a ^ k) (mark A a v h) = mark A a _ (power A a k h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow_succ',Module.End.mul_apply,ih];rfl

theorem nilpotent (h : Uniform A) : IsNilpotent (N A a) := by
  obtain ⟨b,k,hb,hk⟩ := h a
  refine ⟨k,LinearMap.ext fun w => ?_⟩
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  rw [iterate,LinearMap.zero_apply,zero]
  exact enter A hb (hk hv)

abbrev cast (R : Type) [CommRing R] [Algebra ℂ R] (a : ℚ) := algebraMap ℂ R (a:ℂ)
theorem dx : (D A a).comp (X A a) = N A a + cast R a • 1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  apply Subtype.ext
  let Q := (above A a).mkQ
  change Q (euler M g v) = Q (euler M g v - cast R a • v) + cast R a • Q v
  rw [map_sub,map_smul,sub_add_cancel]

theorem xd : (X A a).comp (D A a) = N A (a+1) + cast R a • 1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A (a+1) w
  apply Subtype.ext
  let Q := (above A (a+1)).mkQ
  change Q (target M g (up R M v)) = Q (euler M g v - cast R (a+1) • v) + cast R a • Q v
  have he : cast R (a+1) = cast R a + 1 := by simp [cast]
  rw [he,weyl,add_smul,one_smul,add_sub_add_right_eq_sub,map_sub,map_smul,sub_add_cancel]

end i7res

/-!
## Variation and the adjacent-grade isomorphisms
-/

section i7pair

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (a : ℚ)

theorem unit (p : Module.End R M) (h : IsNilpotent p) (ha : a ≠ 0) : IsUnit (p + cast R a • 1) := by
  have hh := (isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr ha : (a:ℂ) ≠ 0)).map (algebraMap ℂ R)
  obtain ⟨u,hu⟩ := hh
  change (u:R) = cast R a at hu
  rw [← hu]
  have hx := (u.isUnit.map (algebraMap R (Module.End R M))).mul (h.smul (↑u⁻¹:R)).isUnit_add_one
  rwa [← Algebra.smul_def,smul_add,smul_smul,Units.mul_inv,one_smul] at hx

theorem adjacent (h : Uniform A) (ha : a ≠ 0) : Bijective (X A a) ∧ Bijective (D A a) := by
  have h₁ : Bijective ((D A a) ∘ (X A a)) := by
    change Bijective ((D A a).comp (X A a))
    rw [dx]
    exact (Module.End.isUnit_iff _).mp (unit a _ (nilpotent A a h) ha)
  have h₂ : Bijective ((X A a) ∘ (D A a)) := by
    change Bijective ((X A a).comp (D A a))
    rw [xd]
    exact (Module.End.isUnit_iff _).mp (unit a _ (nilpotent A (a+1) h) ha)
  exact ⟨⟨h₁.1.of_comp,h₂.2.of_comp⟩,h₂.1.of_comp,h₁.2.of_comp⟩

theorem variation : (D A 0).comp (X A 0) = N A 0 ∧ (X A 0).comp (D A 0) = N A (0+1) :=
  by simp [dx,xd,cast]

theorem support (w : Piece A a) : ∃ k : ℕ,g^k • w=0 := by
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  obtain ⟨k,hk⟩ := extent v
  have hu (j : ℕ) (u : Jet M) (h : u ∈ A.V a) (he : ∀ l ≥ j,u l=0) : g^j • u ∈ above A a := by
    induction j generalizing u with
    | zero =>
      rw [show u=0 from Finsupp.ext (fun l => he l (Nat.zero_le _)),smul_zero]
      exact Submodule.zero_mem _
    | succ j ih =>
      let p := down R M u
      have hp : g • u = target M g u + p := (sub_add_cancel ..).symm
      have ht : target M g u ∈ above A a := enter A (lt_add_one _) (A.x _ h)
      have hv : p ∈ A.V a := by
        rw [show p = g • u - target M g u by rw [hp,add_sub_cancel_left]]
        exact (A.V a).sub_mem ((A.V a).smul_mem _ h) ((A.stable _).t h)
      rw [pow_succ,mul_smul,hp,smul_add]
      apply (above A a).add_mem ((above A a).smul_mem _ ht)
      refine ih _ hv (fun l hl => ?_)
      rw [show p l = _ from down_at u l,he _ (Nat.succ_le_succ hl),smul_zero]
  refine ⟨k,Subtype.ext ?_⟩
  change g^k • (above A a).mkQ v = 0
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hu _ _ hv hk

end i7pair

end
end SharpPeriods.SpecializationPiece
