module

public import PeriodAlgebraicBundleCompare
public import PeriodAffineSphere.Language

@[expose] public section

/-!
# A character presentation of a fiber maps to the intrinsic affine chart
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgSphere.Single AlgebraicBundleSheet DeRham Hartshorne
open Cycles Cycles.Chains
open scoped Schemes AffineRings

variable {K R A : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] [CommRing A] [Algebra ℂ A]
  (S : Emb K) (E : Emb R) (F : Emb A) (x : Pt K)
  (g : R →ₐ[ℂ] A) (eq : ∀ b, g (algebraMap K R b) = algebraMap ℂ A (x b))
  {k : ℕ}

abbrev layout := model (I := (⊤ : Ideal R)) K S E
abbrev node := ((layout S E).bundle.fiber (S.store x)).X main
abbrev realization := (layout S E).realize (absolute K R).constant

def lift : RelativeBase.Lift x.toRingHom R A := ⟨g.toRingHom,eq⟩

include eq in
theorem restriction (w : Pt A) :
    (w.comp g).comp (IsScalarTower.toAlgHom ℂ K R) = x := by
  apply AlgHom.ext
  intro b
  change w (g (algebraMap K R b)) = x b
  rw [eq,w.commutes];rfl

def position (w : Pt A) : node S E x := by
  have he : w.comp g ∈ AffineRings.V (ideal (⊤ : Ideal R) main) := by
    rw [main_ideal]
    exact show (⊥ : Ideal R) ≤ RingHom.ker _ from bot_le
  exact ⟨E.store (w.comp g),E.store_mem he,
    (S.pre_store E _ _).trans (congrArg S.store (restriction x g eq w))⟩

def project : C(Pt A,node S E x) :=
  ⟨position S E x g eq,(E.continuous_store.comp (pre g).continuous).subtype_mk _⟩

theorem reading (y : Pt A) :
    ((absolute K R).readPoint (layout S E) main (S.store x) (project S E x g eq y)).val = y.comp g := by
  apply E.injective
  exact (absolute K R).read_eq (layout S E) main _ _

theorem project_tame (σ : AlgebraicBundleCompare.simplex F univ k) :
    (project S E x g eq).comp σ.val ∈ tame ((layout S E).coords.place (S.store x) main) k :=
  SmoothDescent.tame_forward E F g σ.prop.2

end SharpPeriods.GeometricEvaluation
