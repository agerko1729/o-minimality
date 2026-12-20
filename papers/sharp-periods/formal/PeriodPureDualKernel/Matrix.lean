module

public import PeriodPureDualRows

@[expose] public section

/-! # Lifting a fiber kernel vector by Cramer’s rule -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualKernel
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings

open RationalEtale (Pt)
variable {S:Space}[Smooth S.hom]{Q:Pair S}{m:ℕ}
  (a:∀s:Point S,V Q s→ₗ[ℂ]Vec m)(D:Image Q)(C:AlgebraicBundle.Chart D.M)

variable {R:Type}[CommRing R][Algebra ℂ R]{r:ℕ}(y:R→ₐ[ℂ]ℂ)

theorem vector (A:Matrix (Fin m) (Fin r) R)(t:Fin r→R):
    y ∘ (A *ᵥ t)=A.map y *ᵥ (y ∘ t):=funext (y.toRingHom.map_mulVec A t)

theorem lift (A:Matrix (Fin m) (Fin r) R)(h:Surjective (A.map y).mulVec)(v:Vec r)(k:A.map y *ᵥ v=0):
    ∃t:Fin r→R,A *ᵥ t=0 ∧y ∘ t=v:=by
  choose w hw using fun i:Fin m=>h (Pi.single i 1)
  let T:Matrix (Fin r) (Fin m) R:=fun i j=>algebraMap ℂ R (w j i)
  let b:=algebraMap ℂ R ∘ v
  let G:=A*T
  have c:y ∘ b=v:=by ext; simp [b]
  have g:G.map y=1:=by
    rw [show G=A*T from rfl,Matrix.map_mul]
    ext i j
    have l:=congrFun (hw j) i
    simp only [Matrix.mul_apply,Matrix.map_apply]
    simpa [T,Matrix.mulVec,dotProduct,Matrix.one_apply,Pi.single_apply] using l
  have d:y G.det=1:=(y.toRingHom.map_det G).trans ((congrArg Matrix.det g).trans Matrix.det_one)
  let q:=G.cramer (A *ᵥ b)
  have p:y ∘ q=0:=by
    rw [show q=G.adjugate *ᵥ (A *ᵥ b) from Matrix.cramer_eq_adjugate_mulVec _ _,vector,vector,c,k,mulVec_zero]
  refine ⟨G.det • b-T *ᵥ q,?_,?_⟩
  · rw [mulVec_sub,mulVec_smul,mulVec_mulVec,show A*T=G from rfl,show q=G.cramer (A *ᵥ b) from rfl,
      Matrix.mulVec_cramer,sub_self]
  have r':y ∘ (T *ᵥ q)=0:=by rw [vector,p,mulVec_zero]
  funext i
  change y (G.det*b i-(T *ᵥ q) i)=v i
  rw [map_sub,map_mul,d,show y ((T *ᵥ q) i)=0 from congrFun r' i,one_mul,sub_zero]
  exact congrFun c i

end SharpPeriods.PureDualKernel
