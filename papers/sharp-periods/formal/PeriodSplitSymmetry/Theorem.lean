module

public import PeriodSplitSymmetry.Subquotient
public import PeriodSplitSymmetry.Geometric

@[expose] public section

/-!
# Rational Hodge retractions from symmetries, and functoriality on subquotients
-/

noncomputable section

namespace SharpPeriods.SplitSymmetry

open Function Set CategoryTheory AlgebraicGeometry
open WeightRetractions (Retracts Good Keeps Split)
open DeligneGeometry (Mixed)
open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K}

open Cycles.Transport (pair pair_ext)
open Schemes (Point along Space)
open DeligneTerms (Pure)
open DeligneMarked (Mark)
open RelativeBetti (pull Cohomology)
variable {X Y : Space} {A : Mark X} (n : ℕ)
structure Claims : Prop where
  split : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {M : Mixed L} {k : ℤ}
    {f : Module.End ℂ V},M.Maps M f → f.ker=M.W k → Split M (M.W k)
  maps : ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K} {g : V →ₗ[ℂ] U} {k : ℤ},M.Maps R g →
    (∀p q,Good M (M.W k) p → Good R (R.W k) q → g.comp p=q.comp g) ∧
    (Function.Surjective g → Split M (M.W k) → Split R (R.W k)) ∧
    (Injective g → Split R (R.W k) → Split M (M.W k))
  finite : ∀ {X : Space} [Pure X] {A : Mark X} (v : A.Finite) (n : ℕ),Symmetry n A →
    ∀ k,Split (DeligneMarked.mixed v n) ((DeligneMarked.mixed v n).W k)
  closed : ∀ {X Y : Space} [Pure X] [Pure Y] (i : Y ⟶ X) [IsClosedImmersion i.left]
    (f : X ⟶ X) (g : Y ⟶ Y),g ≫ i=i ≫ f → (∀x∈DelignePairs.mark i,along f x=x) →
    ∀ n,NoInvariant n (DelignePairs.mark i) f → ∀k,Split (DelignePairs.mixed i n) ((DelignePairs.mixed i n).W k)

theorem verified : Claims := ⟨fun a b => kernel a b,fun h => ⟨fun _ _ a b => natural a b h,descend h,inherit h⟩,
  fun v n => marked n v,fun i _ f g e s n => ordinary n i f g e s⟩


end SharpPeriods.SplitSymmetry
