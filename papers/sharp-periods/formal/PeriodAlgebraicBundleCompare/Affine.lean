module

public import PeriodAlgebraicBundleCompare.Sheet
public import PeriodSmoothDescent

@[expose] public section

/-! # Integration on the Kähler complex of a finite-type complex algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompare

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open Cycles.Chains
attribute [local instance] SmoothDescent.scalar
abbrev deRham (A : Type) [CommRing A] [Algebra ℂ A] := SmoothDescent.total ℂ A
variable (E : Emb R) (U : Set (Pt R))
abbrev simplex (n) := Integral.selected (frame E).map (U := U) n
def read (n) (v : DeRham.Omega ℂ R n) (σ : simplex E U n) := Integral.read (readAlg E U) (frame E).map v σ
theorem scale {n} (v : DeRham.Omega ℂ R n) (c : ℂ) (σ : simplex E U n) :
    read E U n (c • v) σ = c * read E U n v σ := by
  rw [← IsScalarTower.algebraMap_smul R c]
  exact Integral.read_smul _ _ Subset.rfl (scalars E U) _ _ _
theorem zero {n} (σ : simplex E U n) : read E U n 0 σ = 0 := by
  simpa only [zero_smul,zero_mul] using scale E U 0 0 σ

def integrate : Map (deRham R) (cochains E U) where
  f := {
    toFun v n σ := read E U n (v n) σ
    map_add' _ _ := funext fun n => funext fun σ => Integral.read_add _ _ Subset.rfl _ _ σ
    map_smul' c v := funext fun n => funext fun σ => scale E U (v n) c σ }
  chain v := by
    funext n σ;cases n with
    | zero => exact (zero _ _ σ).symm
    | succ k => exact (Integral.read_d _ _ Subset.rfl _ σ).symm

variable {S : Type} [CommRing S] [Algebra ℂ S] (F : Emb S) (W : Set (Pt S)) (g : R →ₐ[ℂ] S)
theorem natural {n} (v : DeRham.Omega ℂ R n) (σ : simplex E U n) (τ : simplex F W n)
    (hg : ∀ z, σ.val z = pre g (τ.val z)) :
    read F W n (DeRham.pull g n v) τ = read E U n v σ := by
  obtain ⟨_,hs⟩ := σ.prop.2
  obtain ⟨_,ht⟩ := τ.prop.2
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_of_ae (Cycles.analytic_ae hs),
    MeasureTheory.ae_restrict_of_ae (Cycles.analytic_ae ht),
    MeasureTheory.ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet] with x hx hy he
  let s : Intrinsic.Test ((frame E).map '' U) n :=
    ⟨sample ((frame E).map.comp σ.val),x,hx he,Eventually.of_forall fun y => ⟨_,σ.prop.1 _,rfl⟩⟩
  let t : Intrinsic.Test ((frame F).map '' W) n :=
    ⟨sample ((frame F).map.comp τ.val),x,hy he,Eventually.of_forall fun y => ⟨_,τ.prop.1 _,rfl⟩⟩
  have eq (b : R) : F.value (g b) ∘ t.map = E.value b ∘ s.map := by
    funext z
    change F.value _ (F.store _) = E.value _ (E.store _)
    rw [F.value_store,E.value_store,hg]
    rfl
  have h : ((readAlg F W).sample t (Cycles.frame n)).comp g = (readAlg E U).sample s (Cycles.frame n) := by
    apply DeRham.Sample.ext
    · intro b
      change ((readAlg F W).sample t _).point (g b) = _
      rw [Hartshorne.Reads.point_apply,Hartshorne.Reads.point_apply]
      exact congrFun (eq b) x
    intro b i
    change fderiv ℝ (F.value (g b) ∘ t.map) x _ = fderiv ℝ (E.value b ∘ s.map) x _
    rw [eq]
  exact ((Integral.good _ _).value t).trans (((DeRham.Sample.natural _ g v).trans
    (congrArg (fun k : DeRham.Sample ℂ R ℂ n => k.read v) h)).trans ((Integral.good _ _).value s).symm)

theorem square : Map.Commutes (SmoothDescent.pull g) (SmoothDescent.bettiMap E F g)
    (integrate E univ) (integrate F univ) := fun v =>
  funext fun n => funext fun σ => natural E univ F univ g (v n) _ σ (fun _ => rfl)

def calculation : SmoothDescent.Calculation := ⟨fun E => integrate E univ,fun E F g => square E F g⟩

end SharpPeriods.AlgebraicBundleCompare


end

/-! ## Smooth affine algebraic de Rham comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompare

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable (E : Emb R) (X : Sheet ℂ R I)

theorem coframe (v : Coframe.Series ℂ R) (n) :
    (alg X).represent n (X.frame.mixed v) = v n := by
  apply X.frame.injective n
  exact ((alg X).represents n _).trans (X.frame.cut_bundle v n)

theorem framed (u : (deRham R).E) :
    (AlgebraicBundleStokes.integrate E X univ).f ((SmoothDescent.encode X.frame).f u) =
      (integrate E univ).f u := by
  funext n σ
  exact congrArg (fun v => read E univ n v σ) (coframe X u n)

theorem onSheets : calculation.OnSheets := by
  rintro S _ _ F ⟨J,i,⟨Y⟩⟩
  let _ := i
  have hb := (sheets Y F).comp ((SmoothDescent.encode Y.frame).bijective (SmoothDescent.encode_bijective Y.frame))
  have e : ⇑(AlgebraicBundleStokes.integrate F Y univ).h ∘ ⇑(SmoothDescent.encode Y.frame).h =
      ⇑(calculation.map F).h := by
    funext v
    obtain ⟨w,rfl⟩ := (deRham S).onto v
    exact congrArg _ (Subtype.ext (framed F Y w.val))
  rwa [e] at hb

theorem smooth [Algebra.Smooth ℂ R] : Bijective (integrate E univ).h := calculation.smooth E onSheets

end SharpPeriods.AlgebraicBundleCompare


end

/-! ## Natural comparison with ordinary complex singular cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompare

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
abbrev singular (A : Type) [CommRing A] [Algebra ℂ A] := (Cochains.all (Pt A)).total
variable (E : Emb R)
abbrev tame := Cochains.comparison (frame E).map univ
def all := LinearEquiv.ofBijective (tame E).h (full E).captures.bijective
def betti : (deRham R).H →ₗ[ℂ] (singular R).H := (all E).symm.toLinearMap.comp (integrate E univ).h
theorem determines (v) : (tame E).h (betti E v) = (integrate E univ).h v := (all E).apply_symm_apply _

variable {S : Type} [CommRing S] [Algebra ℂ S] (F : Emb S) (g : R →ₐ[ℂ] S)
theorem commute (v) : betti F ((SmoothDescent.pull g).h v) = (Cochains.global (pre g)).h (betti E v) := by
  have e : Map.Commutes (Cochains.global (pre g)) (SmoothDescent.bettiMap E F g) (tame E) (tame F) := fun _ => rfl
  apply (full F).captures.bijective.1
  rw [determines,e.classes,determines,(square E F g).classes]

theorem different (D : Emb R) : betti E = betti D := by
  apply LinearMap.ext;intro v
  have h := commute D E (AlgHom.id ℂ R) v
  have eq : (SmoothDescent.pull (AlgHom.id ℂ R)).h v = v := by
    obtain ⟨z,rfl⟩ := (deRham R).onto v
    exact congrArg _ (Subtype.ext (SmoothDescent.identity z.val))
  have hg : pre (AlgHom.id ℂ R) = ContinuousMap.id (Pt R) := rfl
  rwa [eq,hg,Cochains.global_id] at h

theorem affine [Algebra.Smooth ℂ R] : Bijective (betti E) :=
  (all E).symm.bijective.comp (smooth E)

end SharpPeriods.AlgebraicBundleCompare
