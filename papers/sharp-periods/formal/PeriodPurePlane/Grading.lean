module

public import PeriodPurePlane.Normalize

@[expose] public section

/-! # The homogeneous grading on the algebra defined by a ternary equation -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}

variable (h:Presentation p F) (d:F.IsHomogeneous n)

def grade (p:V R) (k:ℕ):Submodule ℂ R:=(homogeneousSubmodule _ _ k).map (evalAt p).toLinearMap

theorem standard (p:V R) : Proj.Standard ℂ p (grade p):=by
  intro k
  simp only [grade,Coherent.forms,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast]

instance monoid (p:V R) : SetLike.GradedMonoid (grade p) where
  one_mem:=⟨1,isHomogeneous_one _ _,map_one (evalAt p)⟩
  mul_mem:=by
    rintro i j x y ⟨u,a,rfl⟩ ⟨v,b,rfl⟩
    exact ⟨u*v,IsHomogeneous.mul a b,map_mul (evalAt p) u v⟩

abbrev scalar (R:Type) [CommRing R] [Algebra ℂ R]: R→ₐ[ℂ]Polynomial R:=Polynomial.CAlgHom
def vector (p:V R):V (Polynomial R):=fun j=>Polynomial.X*scalar R (p j)

theorem encoded (p:V R) {G:Poly} {k:ℕ} (e:G.IsHomogeneous k) :
    aeval (vector p) G=Polynomial.monomial k (aeval p G) := by
  unfold vector;rw [scaling e,←post,mul_comm,←Polynomial.C_mul_X_pow_eq_monomial];rfl

def dilate : R→ₐ[ℂ]Polynomial R:=h.lift (vector p) (by rw [encoded p d,h.zero,map_zero])

theorem encode {k} {x} (e:x∈grade p k) : dilate h d x=Polynomial.monomial k x:=by
  obtain ⟨v,a,rfl⟩:=e
  change dilate h d (aeval p v)=_
  rw [post,show (fun i=>dilate h d (p i))=vector p from funext fun _=>h.coordinate ..]
  exact encoded p a

include h d in
theorem decomposition : DirectSum.IsInternal (grade p):=by
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  constructor
  · intro i
    let L:=((Polynomial.lcoeff R i).restrictScalars ℂ).comp (dilate h d).toLinearMap
    have e:(⨆j,⨆ (_:j≠i),grade p j)≤L.ker:=by
      refine iSup₂_le fun j a x b=>?_
      change (dilate h d x).coeff i=0
      rw [encode h d b,Polynomial.coeff_monomial,ite_eq_right a]
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have v:(dilate h d x).coeff i=0:=e hy
    rwa [encode h d hx,Polynomial.coeff_monomial,ite_eq_left rfl] at v
  let Z:=⨆k,grade p k
  have has {k} {x} (e:x∈grade p k): x∈Z:=(le_iSup (grade p) k) e
  apply top_unique
  intro x hx;clear hx
  obtain ⟨u,rfl⟩:=h.onto x
  change aeval p u∈Z
  induction u using MvPolynomial.induction_on with
  | C a=>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one]
    exact Z.smul_mem _ (has (SetLike.one_mem_graded _))
  | add u v hu hv=>rw [map_add]; exact Z.add_mem hu hv
  | mul_X u i hu=>
    rw [map_mul,aeval_X]
    have t:Z≤ Z.comap (LinearMap.mulRight ℂ (p i)) :=
      iSup_le fun n _ a=>has (SetLike.mul_mem_graded a (homogeneous _ (standard p) i))
    exact t hu

abbrev graded : GradedRing (grade p) :=
  { monoid p,(decomposition h d).chooseDecomposition _ with }

end SharpPeriods.PurePlane
