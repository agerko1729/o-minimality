module

public import PeriodRelativePotential.Linear

@[expose] public section

/-!
# A canonical potential on any compact smooth ambient variety with smooth closed marking
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)


open DeligneTerms (Pure)
open DeligneRational (dual)
variable (b : Y ⟶ X) [IsClosedImmersion b.left] (p : X ⟶ affine ℂ)
  [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]
  {M : Set (Point X)} (e : range (along b)=M)

def Gives {M : Set (Point X)} (x : dual (X:=points X) M 1) (f : Raw (points X) 1) :=
  RepresentsForm f x ∧ Analytic f

theorem exists_form (x : dual (X:=points X) M 1) (u : x∈DeligneCech.F p e 1 1) : ∃ f,Gives x f := by
  let A := PureFibers.regions p b
  let E := PureFibers.layout p b A
  rw [←DeligneCech.actual A p e E] at u
  obtain ⟨f,_,hf,_,_,_,h⟩ := realizes _ _ (DeligneCech.atlas A p e) u
  exact ⟨f,hf,analytic f A p e h⟩

omit [CompactSpace X.left] in
theorem agrees [Smooth X.hom] [CompactSpace (Point X)] {M N : Set (Point X)}
    {x : dual (X:=points X) M 1} {y : dual (X:=points X) N 1} {f g : Raw (points X) 1}
    (s : Gives x f) (t : Gives y g) (v : DelignePairWeights.pull (X:=points X) M 1 x=DelignePairWeights.pull (X:=points X) N 1 y) : f=g :=
  s.2.unique t.2 s.1.absolute (v.symm ▸ t.1.absolute)

theorem canonical [Smooth X.hom] [CompactSpace (Point X)] (x : dual (X:=points X) M 1)
    (u : x∈DeligneCech.F p e 1 1) : ∃! f,Gives x f := by
  obtain ⟨f,g⟩ := exists_form b p e x u
  exact ⟨f,g,fun _ t => agrees t g rfl⟩

structure Claims : Prop where
  geometric : ∀ {X Y : Space} (b : Y ⟶ X) [IsClosedImmersion b.left] (p : X ⟶ affine ℂ)
    [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]
    [Smooth X.hom] [CompactSpace (Point X)] {M : Set (Point X)} (e : range (along b)=M)
    (x : dual (X:=points X) M 1),x∈DeligneCech.F p e 1 1 → ∃! f,Gives x f
  independent : ∀ {X : Space} [Smooth X.hom] [CompactSpace (Point X)] {M N : Set (Point X)}
    {x : dual (X:=points X) M 1} {y : dual (X:=points X) N 1} {f g : Raw (points X) 1},
    Gives x f → Gives y g → DelignePairWeights.pull (X:=points X) M 1 x=DelignePairWeights.pull (X:=points X) N 1 y → f=g
  primitives : ∀ {X : Space} [Smooth X.hom] (f : Raw (points X) 1),Analytic f → Potential f

theorem verified : Claims := ⟨fun b _ p _ _ _ _ _ _ _ e => canonical b p e,@agrees,fun f => potential f⟩


end SharpPeriods.RelativePotential
