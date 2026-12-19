module

public import PeriodFormalComparison.Theorem
public import PeriodFormalMotion.Cone

@[expose] public section

/-!
# Homotopy invariance and contraction of singular cone pairs
-/

namespace SharpPeriods.FormalMotion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## All sections of the homotopy induce the same pullback
-/

section Section

open MvPolynomial AlgebraicPairs Embeddings SharpPeriods.FormalMotion.Dilation
open scoped Classical

variable {K ι : Type} [Field K] {m : ℕ} (A : Covering m K) (w : ι → ℕ)

namespace Cone

variable [Algebra ℂ K] [Fintype ι] {A w} (P : Cone A w)
  [∀ i, Algebra.FiniteType K (A.ring i)] (s : Hom P.model A)
  (h : (s.comp P.inclusion).Agrees (Hom.id A)) (k : ℕ)

include h in
theorem inverse : Homotopy.functor s k = (P.equivalence k).symm.toLinearMap := by
  let U := generators A
  let V := generators P.model
  have he : (Homotopy.functor s k).comp (Homotopy.functor P.inclusion k) = LinearMap.id :=
    ((U.action_comp V U _ _).symm.trans (U.action_agrees U _ h)).trans U.action_id
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (P.equivalence k).surjective x
  exact (DFunLike.congr_fun he y).trans ((P.equivalence k).symm_apply_apply y).symm

variable {B : Covering m K} [∀ i, Algebra.FiniteType K (B.ring i)] (g : Hom B P.model)

include h in
theorem restrict : Homotopy.functor (s.comp g) k = (P.equivalence k).symm.toLinearMap.comp (Homotopy.functor g k) := by
  rw [← P.inverse s h k]
  exact (generators B).action_comp (generators P.model) (generators A) _ _

end Cone

end Section

/-!
## Polynomial homotopies with arbitrary parameters
-/

section Affine

open MvPolynomial AlgebraicPairs Embeddings SharpPeriods.FormalMotion.Dilation
open scoped Classical

variable {K ι : Type} [Field K] {m : ℕ} (A : Covering m K) (w : ι → ℕ)

namespace Cylinder

variable (v : ι → K)

def value (i : Cech.Index m) : Poly ι (A.ring i) →ₐ[K] A.ring i :=
  (aeval (R := A.ring i) (fun j => algebraMap K (A.ring i) (v j))).restrictScalars K

theorem value_C (i : Cech.Index m) (a : A.ring i) : value A v i (C a) = a := aeval_C _ _

theorem value_X (i : Cech.Index m) (a : ι) : value A v i (X a) = algebraMap K (A.ring i) (v a) := aeval_X _ _

def eval : Hom (cylinder A ι).model A where
  map := value A v
  comm i j g := by
    change (A.restrict i j g).comp (value A v i) = (value A v j).comp (mapAlgHom (A.restrict i j g))
    refine compare (fun a => ?_) (fun z => ?_)
    · rw [AlgHom.comp_apply,AlgHom.comp_apply,value_C,map_constant,value_C]
    · rw [AlgHom.comp_apply,AlgHom.comp_apply,value_X,map_var,value_X,AlgHom.commutes]
  along i := by
    refine Ideal.span_le.mpr ?_
    rintro p (⟨a,h,rfl⟩|h)
    · change value A v i (C a) ∈ A.ideal i
      rwa [value_C]
    · exact h.elim

theorem retract : (eval A v).comp (cylinder A ι).inclusion = Hom.id A :=
  Hom.ext (funext fun i => AlgHom.ext (value_C A v i))

variable [Algebra ℂ K] [Fintype ι] {B : Covering m K}
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
  (f : Hom B (cylinder A ι).model) (k : ℕ)

theorem specializes : Homotopy.functor ((eval A v).comp f) k =
    ((cylinder A ι).equivalence k).symm.toLinearMap.comp (Homotopy.functor f k) :=
  (cylinder A ι).restrict _ (by rw [retract]; exact Hom.self _) k f

theorem invariant (u : ι → K) :
    Homotopy.functor ((eval A v).comp f) k = Homotopy.functor ((eval A u).comp f) k :=
  (specializes A v f k).trans (specializes A u f k).symm

end Cylinder

end Affine

/-!
## Branch graphs for algebraic families over a weighted cone
-/

section Graphs

open AlgebraicPairs Embeddings AlgebraicChart Descent

variable {n a r m : ℕ} {W : Affine n a} (S : Point.Component W) (X : Point.Equation W r)
  {A : Covering m S.K} [∀ i, Algebra.FiniteType S.K (A.ring i)] {ι : Type} [Fintype ι]
  {w : ι → ℕ} (P : Cone A w) (k : ℕ) (Z : Point.Sections (FormalComparison.system S P.model k) (X.atPoint S))

include Z in
theorem unrestricted (hs : General.Semialgebraic W) (h : Mixed.Origin (FormalComparison.system S A k)) :
    GraphsOn W X.localMatrix 1 :=
  FormalComparison.unrestricted S X P.model k hs ((P.origin k (Coframe.parameter S)).mp h) Z

end Graphs

/-!
## Homotopy invariance and contraction of singular cone pairs
-/

section Claims

open AlgebraicPairs Embeddings

structure Claims : Prop where
  action : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A B : Covering m K)
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] (F : Homotopy.Flow A B) (k : ℕ),
    Homotopy.functor (F.point 1) k = Homotopy.functor (F.point 0) k
  singular : ∀ (K ι : Type) [Field K] [Algebra ℂ K] [Fintype ι] (m : ℕ)
    (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)] (w : ι → ℕ) (P : Cone A w) (k : ℕ),
    ∃ e : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology P.model k,
      e.toLinearMap = Homotopy.functor P.inclusion k ∧
      ∀ τ x, e ((FormalConnection.gauss A k).apply τ x) = (FormalConnection.gauss P.model k).apply τ (e x)
  cylinder : ∀ (K ι : Type) [Field K] [Algebra ℂ K] [Fintype ι] (m : ℕ)
    (A B : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    (f : Hom B (cylinder A ι).model) (k : ℕ) (u v : ι → K),
    Homotopy.functor ((Cylinder.eval A u).comp f) k = Homotopy.functor ((Cylinder.eval A v).comp f) k

theorem verified : Claims where
  action _ _ _ _ _ _ _ _ _ _ F k := invariant F k
  singular _ _ _ _ _ _ _ _ _ P k := ⟨P.equivalence k,rfl,P.horizontal k⟩
  cylinder _ _ _ _ _ _ A _ _ _ f k u v := Cylinder.invariant A u f k v

end Claims

end
end SharpPeriods.FormalMotion
