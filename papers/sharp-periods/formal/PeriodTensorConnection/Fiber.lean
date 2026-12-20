module

public import PeriodTensorConnection.Model
public import PeriodFreeConnection.Fiber

@[expose] public section

/-!
# Field-valued fibers of the split sheaf are the scalar extensions of the module
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}
variable {M : Type} [AddCommGroup M] [Module A M] (S : Split A M)
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)
namespace Split

def point : M →+ p.space S.sh :=
  (p.push S.sh (full A) (allCenter p)).comp (S.assign (full A))

theorem push_eq (U : Op (space A)) (h : p.center ∈ U.val) (w : M) :
    p.push S.sh U h (S.assign U w) = S.point p w := by
  have l : U ≤ full A := show U.val ≤ ⊤ from le_top
  rw [← S.cut_assign (full A) U l,p.push_cut S.sh (full A) U l]
  rfl

theorem point_scale (a : A) (x : M) :
    S.point p (a • x) = Schemes.algebraMapOf p a • S.point p x := by
  have e (U : Op (space A)) (h : p.center ∈ U.val) :
      p.onRing U h (fromRing U a) = Schemes.algebraMapOf p a :=
    DFunLike.congr_fun (baseField p U h) a
  rw [← push_eq S p (full A) (allCenter p),S.assign_smul,p.push_smul,e,push_eq]

variable (C : Chart S.sh) (h : p.center ∈ C.U.val)

def coord : p.space S.sh →ₗ[L] (Fin S.n → L) :=
  (p.basis C h).constr L fun j i => p.onRing C.U h ((S.system C.U).repr (C.frame j) i)

theorem coordinate (w : Op.sections C.U S.sh) (i : Fin S.n) :
    S.coord p C h (p.push S.sh C.U h w) i = p.onRing C.U h ((S.system C.U).repr w i) := by
  rw [← C.frame.sum_repr w]
  simp only [map_sum,p.push_smul,← p.basis_apply,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_mul,coord,Module.Basis.constr_basis]

def ofChart : System S (Schemes.algebraMapOf p) (p.space S.sh) where
  map := S.point p
  scale := S.point_scale p
  repr := S.coord p C h
  value x i := by
    rw [← S.push_eq p C.U h,S.coordinate]
    change p.onRing C.U h ((S.system C.U).repr ((S.system C.U).map x) i) = _
    rw [System.value,← AlgHom.comp_apply,baseField]
  expand w := by
    let u : p.space S.sh →ₗ[L] p.space S.sh :=
      ((standard L S.n).constr L fun i => S.point p (S.vec i)).comp (S.coord p C h)
    have hu (v : p.space S.sh) : u v = ∑ i, S.coord p C h v i • S.point p (S.vec i) := by
      unfold u
      rw [LinearMap.comp_apply, Module.Basis.constr_apply_fintype]
      rfl
    have e : u = LinearMap.id := by
      apply (p.basis C h).ext
      intro i
      rw [LinearMap.id_apply,hu,p.basis_apply]
      simp only [coordinate,← S.push_eq p C.U h,← p.push_smul,← map_sum]
      exact congrArg _ (S.expand C.U _)
    rw [← hu,e,LinearMap.id_apply]

variable [Smooth (space A).hom] [SheafOfModules.IsLocallyFree S.sh]

theorem exists_fiber : ∃ e : System S (Schemes.algebraMapOf p) (p.space S.sh), e.map = S.point p := by
  obtain ⟨C,h,_⟩ := AlgebraicBundle.shrink S.sh ⊤ p.center (allCenter p)
  exact ⟨S.ofChart p C h,rfl⟩

def fiber := (S.exists_fiber p).choose

theorem fiber_map : (S.fiber p).map = S.point p := (S.exists_fiber p).choose_spec

end Split

end SharpPeriods.TensorConnection
