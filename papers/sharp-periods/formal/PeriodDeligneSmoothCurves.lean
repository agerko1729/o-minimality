module

public import PeriodDeligneSmoothCompletion
public import PeriodPureAll

@[expose] public section

/-! # Geometric mixed structures without a supplied model -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCurves
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneMarked (Mark arrow)
open PurePunctured (Compactification)
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom]
theorem existence : Nonempty (Compactification X) := by
  obtain ⟨Y,a,b,c,i,e,w⟩ := DeligneSmoothCompletion.compactification (X:=X)
  refine ⟨⟨Y,i,w.toFinset,?_⟩⟩
  change range (along i)=(↑w.toFinset:Set (Point Y))ᶜ
  rw [w.coe_toFinset,compl_compl]
def model (X:Space) [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] : Compactification X := Classical.choice existence

open PurePunctured.Compactification (Allowed)
variable {M:Mark X} (s:Allowed M)
abbrev mixed (k:ℕ) := (model X).relative s k
def Correct (M:Mark X) (k:ℕ) (a:DeligneCanonical.Mixed M k) :=
  DeligneEffective.Effective a ∧ DeligneGradedPolarization.All a ∧
    ∀(D:Compactification X) (s:Allowed M),a=D.relative s k

theorem agrees (k:ℕ) : Correct M k (mixed s k) :=
  ⟨(model X).relative_effective s k,(model X).relative_graded s k,fun D _ =>
    ((model X).relative_independent s D k).symm⟩

theorem pair {Y:Space} (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) :
    ∃!a:DeligneCanonical.Mixed (range (along i)) k,Correct _ k a := by
  let s := (model X).marking i
  exact ⟨mixed s k,agrees s k,fun _ v => v.2.2 (model X) s⟩

variable {Y:Space} [AlgebraicGeometry.IsIntegral Y.left] [IsSeparated Y.hom]
    [SmoothOfRelativeDimension 1 Y.hom] {N:Mark Y} (t:Allowed N)
theorem functorial (f:X⟶Y) (h:MapsTo (along f) M N) (k:ℕ) :
    (mixed t k).Maps (mixed s k) (RelativeBetti.pull k (arrow f h)) :=
  (model X).all_maps (model Y) s t f h k

structure Claims : Prop where
  pair : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ),
    ∃!a:DeligneCanonical.Mixed (range (along i)) k,Correct _ k a
  maps : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] [AlgebraicGeometry.IsIntegral Y.left] [IsSeparated Y.hom]
    [SmoothOfRelativeDimension 1 Y.hom] (M:Mark X) (N:Mark Y) (s:Allowed M) (t:Allowed N)
    (f:X⟶Y) (h:MapsTo (along f) M N) (k:ℕ),
    (mixed t k).Maps (mixed s k) (RelativeBetti.pull k (arrow f h))
theorem verified : Claims :=
  ⟨fun _ _ _ _ _ i _ => pair i,fun _ _ _ _ _ _ _ _ _ _ s t => functorial s t⟩
end SharpPeriods.DeligneSmoothCurves
