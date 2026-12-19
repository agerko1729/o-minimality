module

public import PeriodFormalConnection.Difference
public import PeriodFormalConnection.Polynomial
public import PeriodHomotopy
public import PeriodRefinement.Compare

@[expose] public section

/-! # Flatness on the compatible polynomial ambient diagrams -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : Covering m K}
    (P : Generators A) (τ σ ρ : Derivation ℂ K K) (k : ℕ)

def vector : Vector τ P.ambient where
  lift i := polynomial τ (P.Vars i)
  compatible i j h := rate_rename τ (P.raise i j h)

variable (x : P.ambient.cochains.Cohomology k)

theorem vector_add : (vector P (τ+σ)).induced k x = (vector P τ).induced k x + (vector P σ).induced k x := by
  obtain ⟨v,rfl⟩ := P.ambient.cochains.surj k x
  simp only [Vector.induced_class,← map_add]
  refine congrArg _ (Subtype.ext ?_)
  funext n i
  exact Lift.complete_add (polynomial τ _) (polynomial σ _) (polynomial (τ+σ) _) (adding τ σ) (v.1 n i)

theorem vector_scale (c : K) : (vector P (c • τ)).induced k x = c • (vector P τ).induced k x := by
  obtain ⟨v,rfl⟩ := P.ambient.cochains.surj k x
  simp only [Vector.induced_class,← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  funext n i
  exact Lift.complete_smul (polynomial τ _) (polynomial (c • τ) _) c (scaling τ c) (v.1 n i)

theorem vector_bracket (h : ∀ a, ρ a = τ (σ a) - σ (τ a)) :
    (vector P ρ).induced k x =
      (vector P τ).induced k ((vector P σ).induced k x) -
        (vector P σ).induced k ((vector P τ).induced k x) := by
  obtain ⟨v,rfl⟩ := P.ambient.cochains.surj k x
  simp only [Vector.induced_class,← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  funext n i
  exact Lift.complete_bracket (polynomial τ _) (polynomial σ _) (polynomial ρ _) (bracket τ σ ρ h) (v.1 n i)

end SharpPeriods.FormalConnection


end

/-! # The flat connection on intrinsic formal relative de Rham cohomology -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.FormalConnection

variable (K M : Type) [CommRing K] [Algebra ℂ K] [AddCommGroup M] [Module K M]

/-- The vector field description of a flat connection. All derivatives
in the algebra of base functions vanish on complex constants. -/
structure Flat where
  apply : Derivation ℂ K K →ₗ[K] (M →+ M)
  leibniz : ∀ τ c x, apply τ (c • x) = τ c • x + c • apply τ x
  bracket : ∀ τ σ ρ, (∀ c, ρ c = τ (σ c) - σ (τ c)) →
    ∀ x, apply ρ x = apply τ (apply σ x) - apply σ (apply τ x)

variable {K M} (D : Flat K M) (τ σ : Derivation ℂ K K)

theorem Flat.constant (c : ℂ) (x : M) : D.apply τ (algebraMap ℂ K c • x) = algebraMap ℂ K c • D.apply τ x := by
  rw [D.leibniz,Derivation.map_algebraMap,zero_smul,zero_add]

theorem Flat.commutes (h : ∀ a, τ (σ a) = σ (τ a)) (x : M) :
    D.apply τ (D.apply σ x) = D.apply σ (D.apply τ x) := by
  apply sub_eq_zero.mp
  rw [← D.bracket τ σ 0 (fun a => by rw [h,sub_self];rfl),map_zero]
  rfl

variable {m : ℕ} {A B : Covering m K} (P : Generators A) (Q : Generators B) (k : ℕ)

def connection : Flat K (P.H k) where
  apply := {
    toFun d := (vector P d).induced k
    map_add' d e := AddMonoidHom.ext (vector_add P d e k)
    map_smul' c d := AddMonoidHom.ext (fun x => vector_scale P d k x c) }
  leibniz d c x := (vector P d).leibniz k c x
  bracket d e u h x := vector_bracket P d e u k x h

theorem action (b : Hom A B) (x : P.H k) :
    (connection Q k).apply τ (P.action Q b k x) = P.action Q b k ((connection P k).apply τ x) :=
  (vector P τ).natural (vector Q τ) (P.lifted Q b) x

variable (A) [∀ i, Algebra.FiniteType K (A.ring i)]

def gauss (k : ℕ) : Flat K (Homotopy.Cohomology A k) := connection (generators A) k

variable {A} [∀ i, Algebra.FiniteType K (B.ring i)] (b : Hom A B)

theorem natural (x : Homotopy.Cohomology A k) :
    (gauss B k).apply τ (Homotopy.functor b k x) = Homotopy.functor b k ((gauss A k).apply τ x) :=
  action τ (generators A) (generators B) k b x

end SharpPeriods.FormalConnection


end

/-! # Horizontality under smooth comparison and change of cover -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] {τ : Derivation ℂ K K}
    {m l k : ℕ} {A B : Covering l K} {C : Covering m K} (F : Vector τ B) (f : Fin m → Fin l)

def Vector.shift : Vector τ (shift B f) where
  lift i := F.lift (Change.target f i)
  compatible _ _ h := F.compatible _ _ (mono f h)

theorem Vector.shift_total (x : B.cochains.Cochain) :
    (F.shift f).total (Refinement.total B f x) = Refinement.total B f (F.total x) := by
  funext n i
  simp only [Vector.total_apply,Refinement.total_apply,Vector.constant]
  rfl

theorem Vector.shift_induced (x : B.cochains.Cohomology k) :
    (F.shift f).induced k (Refinement.induced B f k x) = Refinement.induced B f k (F.induced k x) := by
  obtain ⟨v,rfl⟩ := B.cochains.surj k x
  simp only [Vector.induced_class,Refinement.induced_class]
  exact congrArg _ (Subtype.ext (F.shift_total f v.1))

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
    (p : Hom B A) (hp : p.Closed)

theorem Vector.identifies (x : B.cochains.Cohomology k) :
    (gauss A k).apply τ (FormalSmooth.identify p hp k x) = FormalSmooth.identify p hp k (F.induced k x) := by
  have he := (vector (generators A) τ).natural F (FormalSmooth.lift p hp) (FormalSmooth.identify p hp k x)
  rw [FormalSmooth.lifted,FormalSmooth.lifted,LinearEquiv.symm_apply_apply] at he
  exact ((FormalSmooth.identify p hp k).symm_apply_eq.mp he.symm)

variable (τ) [∀ i, Algebra.FiniteType K (C.ring i)] (g : Hom (shift A f) C)

theorem horizontal (x : Homotopy.Cohomology A k) :
    (gauss C k).apply τ (intrinsic f g k x) = intrinsic f g k ((gauss A k).apply τ x) := by
  let P := generators A
  let W := vector P τ
  unfold intrinsic
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [natural,(W.shift f).identifies,W.shift_induced]
  rfl

end SharpPeriods.FormalConnection
