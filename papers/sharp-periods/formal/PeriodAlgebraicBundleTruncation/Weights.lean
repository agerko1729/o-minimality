module

public import PeriodAlgebraicBundleTruncation.Levels

@[expose] public section

/-! # Absolute representatives before specialization of a finite diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
namespace Diagram
theorem unit (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) (a : DeRham.Omega ℂ R n) :
    forget ℂ R n a=a := by
  obtain ⟨v,rfl⟩ := DeRham.symbol_surj ℂ a
  exact forget_sum _ _ _ _
def scalar : Morphism (Algebra.ofId ℂ K) S.abs S where
  map i := AlgHom.id ℂ (S.R i)
  base i b := IsScalarTower.algebraMap_apply ℂ K (S.R i) b
  square _ _ _ _ := rfl
abbrev reduction := (scalar S).rel
theorem node (v : S.absolute.E) (i) : (reduction S).f v i = (π K (S.R i)).f (v i) := by
  funext n
  have h := (scalar S).project i n (v i n)
  change forget K (S.R i) n (DeRham.pull (AlgHom.id ℂ _) n _) = _ at h
  rw [unit,DeRham.pull_id] at h
  exact h.symm
theorem onto : Surjective (reduction S).f := by
  intro v
  choose w hw using fun i => AlgebraicBundleRelative.surjective K (S.R i) (v i)
  exact ⟨w,funext fun i => (node S w i).trans (hw i)⟩
def Relative (v : S.absolute.E) := (reduction S).f v∈S.rel.Z
theorem vanishes {v : S.absolute.E} (h : Relative S v) (i) : Kernel.Vanishes K (S.R i) (S.absolute.d v i) := by
  change (π K (S.R i)).f _=0
  rw [← node,← Map.chain,show S.rel.d _=0 from h];rfl
variable {L : Type} [CommRing L] [Algebra ℂ L] {T : Rings L G} {g : K →ₐ[ℂ] L} (f : Morphism g S T)
theorem natural : Map.Commutes f.abs.total f.rel (reduction S) (reduction T) := by
  intro v;funext i
  rw [node]
  change (π L _).f _ = (f.row i).f ((reduction S).f v i)
  rw [node]
  exact funext fun n => f.project i n (v i n)
end Diagram

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Integrating absolute forms with regular scalar weights -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
namespace Diagram
variable (O : Set (Pt K)) (a : K)
abbrev M (i) := Extension.pure (E i) (Inside.locus S O i)
def carrier : Carrier S E O (fun x (_ : Fin 1) => x a) where
  M := M S E O
  a i _ := algebraMap K (S.R i) a
  same i x _ _ := (E i).value_store _ x
abbrev scaled := (carrier S E O a).slot 0
theorem same (v : S.absolute.E) (i) :
    scaled S E O a v i = (M S E O i).send.f (algebraMap K (S.R i) a • v i) := by
  change (M S E O i).send.f (algebraMap K (S.R i) a • toForm (AlgHom.id ℂ _) (v i)) = _
  rw [show toForm (AlgHom.id ℂ _) (v i)=v i from funext fun n => DeRham.pull_id n _]
theorem slope (v : S.absolute.E) (i) :
    (Domain.total S E O).d (scaled S E O a v) i = scaled S E O a (S.absolute.d v) i +
      G.sign i • (M S E O i).send.f (dx (algebraMap K (S.R i) a) (v i)) := by
  have he := (carrier S E O a).deriv 0 v i
  change _ = _ + G.sign i • (M S E O i).send.f (dx _ (toForm (AlgHom.id ℂ _) (v i))) at he
  rwa [show toForm (AlgHom.id ℂ _) (v i)=v i from funext fun n => DeRham.pull_id n _] at he
def send : Map S.absolute (Domain.total S E O) where
  f := scaled S E O 1
  chain v := by
    funext i
    rw [slope,map_one,show dx (1:S.R i) (v i)=0 from ?_,map_zero,smul_zero,add_zero]
    funext k;cases k with
    | zero => rfl
    | succ k =>
      change (DeRham.insertion ℂ (S.R i) k 1) _=0
      rw [Derivation.map_one_eq_zero];rfl
theorem entry (v : S.absolute.E) (i) : (send S E O).f v i = (M S E O i).send.f (v i) := by
  change scaled S E O 1 v i = _
  rw [same,map_one]
  exact congrArg _ (one_smul (S.R i) (show Ω _ from v i))

variable {m : ℕ} (D : Coframe.Coordinates ℂ K (Fin m)) (τ : K)
def Aligned := ∀ i,Kernel.Aligned D (algebraMap K (S.R i) τ) (Inside.locus S O i)
theorem closed (h : Aligned S O D τ) {v : S.absolute.E} (hv : Relative S v) :
    (Domain.total S E O).d (scaled S E O a (S.absolute.d v))=0 := by
  funext i
  have hh := Kernel.null D (E i) (h i) (vanishes S hv i) a
  rw [slope,S.absolute.square,map_zero,hh,smul_zero,add_zero]
end Diagram

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## A linear coordinate clock for a compact lifted segment -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open MeasureTheory
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)}
structure Clock (D : Coframe.Coordinates ℂ K (Fin m)) where
  p : C(Time,Pt K)
  τ : K
  time : ∀i,p i τ=(i.val:ℂ)
  axis : ∀j,∃ a b : ℂ,∀i,p i (D.x j)=a+b*i.val
namespace Clock
variable (P : Clock D)
def r : C(Pt K,Time) :=
  ⟨fun x => projIcc 0 1 zero_le_one (x P.τ).re,
   continuous_projIcc.comp (Complex.continuous_re.comp ((continuous_apply P.τ).comp AffineRings.character_embedding.continuous))⟩
theorem retract : LeftInverse P.r P.p := by
  intro i;change projIcc 0 1 zero_le_one (P.p i P.τ).re=i
  rw [P.time,Complex.ofReal_re,projIcc_of_mem _ i.prop]
abbrev area := range P.p
theorem read {x} (hx : x∈P.area) : x P.τ = ((P.r x).val : ℂ) := by
  obtain ⟨i,rfl⟩ := hx
  rw [P.retract,P.time]
theorem align : Diagram.Aligned S P.area D P.τ := by
  intro i j
  obtain ⟨a,b,h⟩ := P.axis j
  refine ⟨a,b,fun x hx => ?_⟩
  obtain ⟨l,hl⟩ := hx
  change S.projection i x (D.x j) = a+b*S.projection i x P.τ
  rw [← hl,h,P.time]
end Clock

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Cutting the total differential inside the integral -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open MeasureTheory
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)}
variable (P : Clock D) (v : S.absolute.E) (hv : Diagram.Relative S v)
namespace Slice
abbrev simplex (i n) := AlgebraicBundleCompare.simplex (E i) (Inside.locus S P.area i) n
variable (i : G.Node) {n : ℕ} (σ : simplex S E P i n)
abbrev measure := Level.μ n
abbrev at' (x) := S.projection i (Level.point (E i) σ x)
abbrev clock (x) := P.r (at' S E P i σ x)
abbrev field := Level.density (E i) σ (S.absolute.d v i)
abbrev weight (a k) := Portion.weight (clock S E P i σ) (field S E P v i σ) a k
abbrev mass (a) := Portion.read (Level.μ n) (clock S E P i σ) (field S E P v i σ) a
theorem time (x) : at' S E P i σ x P.τ = ((clock S E P i σ x).val : ℂ) :=
  P.read (σ.prop.1 _)
include hv in
theorem null : Portion.Null (Level.μ n) (clock S E P i σ) (field S E P v i σ) := by
  intro a
  have h := Level.atom D (E i) σ (S.absolute.d v i) (P.align S i) (Diagram.vanishes S hv i) (a.val:ℂ)
  filter_upwards [h] with x hx he
  apply hx
  change at' S E P i σ x P.τ=_
  rw [time,he]
theorem weighted (a k) :
    Level.density (E i) σ (algebraMap K (S.R i) (Cutoff.function P.τ a k) • (S.absolute.d v i)) =ᵐ[Level.μ n]
      weight S E P v i σ a k := by
  filter_upwards [Level.multiply (E i) σ (S.absolute.d v i) (algebraMap K _ (Cutoff.function P.τ a k))] with x hx
  refine hx.trans (congrArg (· * field S E P v i σ x) ?_)
  exact Cutoff.eval P.τ a (at' S E P i σ x) (time S E P i σ x) k
theorem measurable (a k) : AEStronglyMeasurable (weight S E P v i σ a k) (Level.μ n) :=
  (Level.integrable (E i) σ _).1.congr (weighted S E P v i σ a k)
theorem value (a k) :
    Diagram.scaled S E P.area (Cutoff.function P.τ a k) (S.absolute.d v) i n σ =
      ∫x,weight S E P v i σ a k x∂Level.μ n := by
  rw [Diagram.same]
  exact (Level.eqn _ _ _).trans (integral_congr_ae (weighted S E P v i σ a k))
include hv in
theorem approximate (a) :
    Tendsto (fun k => Diagram.scaled S E P.area (Cutoff.function P.τ a k) (S.absolute.d v) i n σ)
      atTop (𝓝 (mass S E P v i σ a)) := by
  rw [funext (value S E P v i σ a)]
  exact Portion.converges _ _ _ (Level.integrable (E i) σ _) (null S E P v hv i σ)
    (measurable S E P v i σ) a
include hv in
theorem small : Tendsto (mass S E P v i σ) (𝓝 (0:Time)) (𝓝 0) :=
  Portion.small _ _ _ (Level.integrable (E i) σ _) (null S E P v hv i σ) (measurable S E P v i σ)
end Slice

end SharpPeriods.AlgebraicBundleTruncation
