module

public import PeriodSpecializationPiece.Generation

@[expose] public section

/-!
# The specialized differential modules and comparison maps
-/

namespace SharpPeriods.SpecializationPiece

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Natural maps on the specialized modules
-/

section i7map

variable {R M L : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup L] [Module R L] [Module.Finite R L]
  {F : FormalConnection.Flat R M} {G : FormalConnection.Flat R L} {g : R}
  (A : KM F g) (B : KM G g) (a : ℚ) (f : M →ₗ[R] L)

theorem preserves : Arrow A B a a (jet f) := by
  refine moving 0 (fun c => ?_) (add_zero a)
  rw [add_zero,SpecializationAffine.formula A,SpecializationAffine.formula B]
  exact Submodule.map_le_iff_le_comap.mp (map_tensor _ f c)

def map := (preserves A B a f).map
theorem horizontal (h : Horizontal F G f) : Horizontal (connection A a) (connection B a) (map A B a f) :=
  (preserves A B a f).horizontal (along_jet f g h)

theorem x_natural : (X B a).comp (map A B a f) = (map A B (a+1) f).comp (X A a) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  exact Subtype.ext (congrArg (above B (a+1)).mkQ (target_jet f g v))

theorem d_natural : (D B a).comp (map A B (a+1) f) = (map A B a f).comp (D A a) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A (a+1) w
  exact Subtype.ext (congrArg (above B a).mkQ (raise_jet f v))

theorem n_natural : (N B a).comp (map A B a f) = (map A B a f).comp (N A a) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  exact Subtype.ext (congrArg (above B a).mkQ (nil_jet f g a 1 v))

theorem undo (e : L →ₗ[R] M) (he : LeftInverse e f) : LeftInverse (map B A a e) (map A B a f) := by
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  have h : jet e (jet f v) = v := Finsupp.ext fun _ => he _
  exact Subtype.ext (congrArg (above A a).mkQ h)

def iso (p : M ≃ₗ[R] L) : Piece A a ≃ₗ[R] Piece B a where
  toLinearMap := map A B a p.toLinearMap
  invFun := map B A a p.symm.toLinearMap
  left_inv := undo _ _ _ _ _ p.symm_apply_apply
  right_inv := undo _ _ _ _ _ p.apply_symm_apply

theorem strict (p : M ≃ₗ[R] L) {U : Submodule R (Jet M)} {V : Submodule R (Jet L)}
    (h : ∀ v,v ∈ U ↔ jet p.toLinearMap v ∈ V) :
    (induced A a U).map (iso A B a p).toLinearMap = induced B a V := by
  apply le_antisymm (Submodule.map_le_iff_le_comap.mpr ((preserves A B a p.toLinearMap).into (fun v hv => (h v).mp hv)))
  intro w hw
  refine ⟨_,(preserves B A a p.symm.toLinearMap).into (fun v hv => (h _).mpr ?_) hw,(iso A B a p).apply_symm_apply w⟩
  rwa [show jet p.toLinearMap (jet p.symm.toLinearMap v) = v from Finsupp.ext (fun j => p.apply_symm_apply (v j))]

end i7map

/-!
## The specialized differential modules and comparison maps
-/

section i7claims

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (a : ℚ)

structure Grade : Prop where
  generated : Generated (connection A a)
  supported : ∀ w : Piece A a, ∃ k : ℕ,g^k • w=0
  nil : IsNilpotent (N A a)
  horizontal : Horizontal (connection A a) (connection A a) (N A a)
  x : Horizontal (connection A a) (connection A (a+1)) (X A a)
  d : Horizontal (connection A (a+1)) (connection A a) (D A a)
  dx : (D A a).comp (X A a) = N A a + cast R a • 1
  xd : (X A a).comp (D A a) = N A (a+1) + cast R a • 1
  adjacent : a ≠ 0 → Bijective (X A a) ∧ Bijective (D A a)

theorem grade (h : Uniform A) : Grade A a :=
  ⟨generated A a h,support A a,nilpotent A a h,N_horizontal A a,X_horizontal A a,D_horizontal A a,
    dx A a,xd A a,adjacent A a h⟩

structure Claims : Prop where
  grade : ∀ {R M : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {F : FormalConnection.Flat R M} {g : R}
    (A : KM F g) (a : ℚ),Grade A a
  maps : ∀ {R M L : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup L] [Module R L] [Module.Finite R L]
    {F : FormalConnection.Flat R M} {G : FormalConnection.Flat R L} {g : R}
    (A : KM F g) (B : KM G g) (a : ℚ) (f : M →ₗ[R] L),
    (Horizontal F G f → Horizontal (connection A a) (connection B a) (map A B a f)) ∧
      (X B a).comp (map A B a f) = (map A B (a+1) f).comp (X A a) ∧
      (D B a).comp (map A B (a+1) f) = (map A B a f).comp (D A a) ∧
      (N B a).comp (map A B a f) = (map A B a f).comp (N A a)

theorem verified : Claims where
  grade A a := grade A a (SpecializationAffine.uniform A)
  maps A B a f := ⟨horizontal A B a f,x_natural A B a f,d_natural A B a f,n_natural A B a f⟩

end i7claims

end
end SharpPeriods.SpecializationPiece
