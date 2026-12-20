module

public import PeriodSaitoSubvariation.Arrow

@[expose] public section

/-!
# Every flat cohomology morphism comes from a map of relative cycles
-/

noncomputable section

namespace SharpPeriods.SaitoSubvariation

open Set Function Filter AlgebraicGeometry GeometricPeriods DeligneGeometry
open BoundaryTransport (loop H)
open RelativeBetti.Monodromy (upper punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open MixedComparison (V)
open BoundaryInvariance (Frame)
open BoundaryProjection (Map)
open BoundaryProjection.Map (Relates MatrixOf)
open SaitoDegree (data original)
open KashiwaraDisc (F point Limit)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l m : ℕ} {k j : ℕ → ℤ} {d s : ℤ}
  (f : Map P Q) (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
  (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E)
  {c : ℝ} (u : Frame D c) (v : Frame E c) {B : MatrixOf u v} (t : f.Connects u v B)
  {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "ξ" => point D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "η" => point E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)
local notation "H₁" => H D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "H₂" => H E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)


open RelativeBetti.Monodromy (cycles forms)
abbrev Family (P Q : Pair S) := ∀ x,V P x →ₗ[ℂ] V Q x
def Flat (b : Family P Q) := ∀ {x y} (γ : Path x y) w,b y (forms P γ w)=forms Q γ (b x w)

theorem finite (P : Pair S) (x : Schemes.Point S) : FiniteDimensional ℂ (P.cycles x) := by
  have := RelativeBetti.finite_fibers P.p P.i P.degree x
  exact RelativeBetti.finite (P.space.pair x) P.degree

def ev (P : Pair S) (x : Schemes.Point S) : P.cycles x ≃ₗ[ℂ] Module.Dual ℂ (V P x) := by
  let _ := finite P x
  exact Module.evalEquiv ℂ (P.cycles x)

variable (b : Family P Q) (p : Flat b)
def cycle (x : Schemes.Point S) : Q.cycles x →ₗ[ℂ] P.cycles x :=
  (ev P x).symm.toLinearMap.comp ((b x).dualMap.comp (ev Q x).toLinearMap)

theorem evaluates (x : Schemes.Point S) (t' : V P x) (y : Q.cycles x) :
    t' (cycle b x y)=b x t' y := by
  change ev P x (cycle b x y) t'=_
  unfold cycle
  change ev P x ((ev P x).symm _) t'=_
  rw [LinearEquiv.apply_symm_apply];rfl

theorem travel (P : Pair S) {x y : Schemes.Point S} (γ : Path x y) (a' : P.cycles x) (b' : P.cycles y) :
    P.Travels γ a' b' ↔ cycles P γ a'=b' := by
  let D' := GeometricGlobal.image P 0
  exact ⟨fun t' => (D'.dual y).injective ((RelativeBetti.Monodromy.agrees D' γ _).trans (D'.travel γ t').symm),
    fun t' => t' ▸ (RationalHodge.enters P.space P.degree P.stable γ 1 γ.target a').symm⟩

def arrow : Map P Q where
  cycle := cycle b
  along {x y} γ {a' b'} u' := by
    apply (travel P γ _ _).mpr
    rw [←(travel Q γ _ _).mp u']
    apply (ev P y).injective
    apply LinearMap.ext
    intro w
    obtain ⟨w,rfl⟩ := (forms P γ).surjective w
    change (forms P γ w) (cycles P γ (cycle b x a'))=(forms P γ w) (cycle b y (cycles Q γ a'))
    erw [evaluates b y,p γ]
    change w ((cycles P γ).symm (cycles P γ _))=b x w ((cycles Q γ).symm (cycles Q γ _))
    erw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,evaluates b]

theorem field : (arrow b p).field=b := funext fun x =>
  LinearMap.ext (fun v' => LinearMap.ext (evaluates b x v'))


end SharpPeriods.SaitoSubvariation
