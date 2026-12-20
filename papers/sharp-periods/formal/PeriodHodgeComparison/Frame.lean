module

public import PeriodHodgeComparison.Pairing
public import PeriodAlgebraicBundle.DiscTransport

@[expose] public section

/-!
# The cohomology action on a transverse punctured disc
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

/-- A germ of a holomorphic curve into the complex scheme points. -/
def Curve (p : ℂ → Schemes.Point X) (z : ℂ) :=
  Probe (fun t : Vec 1 => p (t 0)) (fun _ => z)

theorem curve_continuous {p : ℂ → Schemes.Point X} {z : ℂ} (h : Curve p z) : ContinuousAt p z :=
  h.continuous.comp (f := fun w : ℂ => fun _ : Fin 1 => w) (continuousAt_pi.mpr (fun _ => continuousAt_id))

namespace Comparison

variable {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {F : Connection M} {A : Germs V}
variable (C : Comparison A F)
variable {r : ℕ} {N : Mat r}

/-- The dual basis is transported using the comparison on the
algebraic fiber. -/
def coframe {x : Schemes.Point X} (e : Vec r ≃ₗ[ℂ] Dual M x) : Vec r ≃ₗ[ℂ] V x :=
  ((dotProductEquiv ℂ (Fin r)).trans e.dualMap.symm).trans (C.toDR x).symm

theorem coframe_eval {x : Schemes.Point X} (e : Vec r ≃ₗ[ℂ] Dual M x) (v w : Vec r) :
    C.toDR x (C.coframe e v) (e w) = v ⬝ᵥ w := by
  rw [coframe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem shift_coframe {x y : Schemes.Point X} (h : x = y)
    (e : Vec r ≃ₗ[ℂ] Dual M x) (f : Vec r ≃ₗ[ℂ] Dual M y) (he : ∀ v, HEq (e v) (f (N *ᵥ v)))
    (w : Vec r) : HEq (C.coframe e (Nᵀ *ᵥ w)) (C.coframe f w) := by
  subst y
  apply heq_of_eq
  apply (C.toDR x).injective
  apply e.dualMap.injective
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, C.coframe_eval, eq_of_heq (he v),
    C.coframe_eval, mulVec_transpose, dotProduct_mulVec]

def cover (Y : DiscTransport F N) : Hodge.CoverFrame V Nᵀ where
  p := Y.p
  b z := C.coframe (Y.b z)
  periodic := Y.periodic
  shift z h v := C.shift_coframe (Y.periodic _ h) _ _ (Y.shift z h) v

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

/-- Constancy of a pairing on a neighborhood promotes the pointwise
dual basis to an actual frame of the pulled-back Betti local system. -/
theorem cover_flat (Y : DiscTransport F N) : (C.cover Y).Flat A := by
  intro z hz v
  obtain ⟨s, hs, he⟩ := C.onto (Y.p z) (C.coframe (Y.b z) v)
  refine ⟨s, hs, ?_⟩
  have h (u : Vec r) : ∀ᶠ w in 𝓝 z, C.toDR _ (s (Y.p w)) (Y.b w u) = v ⬝ᵥ u := by
    obtain ⟨O, ho, ho', g, hg, e⟩ := Y.flat z hz u
    have k := (C.flat _ _).mp hs O (ho.mem_nhds ho') g hg
    filter_upwards [(curve_continuous (Y.analytic z hz)).eventually k, e] with w hw hw'
    rw [hw', hw, ← e.self_of_nhds, he, C.coframe_eval]
  let b := Pi.basisFun ℂ (Fin r)
  filter_upwards [eventually_all.mpr (fun i => h (b i))] with w hw
  apply (C.toDR (Y.p w)).injective
  apply (Y.b w).dualMap.injective
  apply b.ext
  intro i
  exact (C.coframe_eval _ _ _).trans (hw i).symm

end Comparison

end SharpPeriods.HodgeComparison
