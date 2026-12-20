module

public import PeriodCurveDetection.Theorem
public import PeriodFiltrationDegree

@[expose] public section

/-!
# Enclosing finitely many comparison maps in one closed curve
-/

noncomputable section

namespace SharpPeriods.CurvePullbacks

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveComparisons (Site curve Agrees Sends)
open DeligneClosedSupports (complex)
open MixedSubobjects (ofMixed)
open CurveClosures (Narrow)
open CurveDetection (sub map)
open DeligneGeometry (Mixed)

open DeligneIrreducibleComponents (Index piece enter)
variable {X:Space} [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
omit [LocallyOfFiniteType X.hom] [IsSeparated X.hom] in
theorem enclose {ι:Type*} [Finite ι] (G:ι→Closeds X.left) (t:∀i,Narrow (X:=X) (G i)) :
    ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ ∀i,G i≤Z := by
  let _ := Fintype.ofFinite ι
  have a := fun i (_:i∈(Finset.univ:Finset ι)) => (G i).isClosed
  exact ⟨⟨_,isClosed_biUnion_finset a⟩,CurveClosures.finite_union _ _ a (fun i _ => t i),
    fun i _ h => mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,h⟩⟩

theorem enclosure {Y:Space} [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] (f:Y⟶X) (s:Small Y) :
    ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ range f.left⊆Z := by
  let G (i:Index Y) : Closeds X.left := ⟨closure (range (enter i≫f).left),isClosed_closure⟩
  have u (i:Index Y) : Narrow (X:=X) (G i) :=
    CurveClosures.image (enter i≫f) (Cardinal.le_one_iff.mpr (DeligneCurveDimension.curves s i).symm)
  obtain ⟨Z,a,t⟩ := enclose G u
  refine ⟨Z,a,?_⟩
  rintro _ ⟨x,rfl⟩
  let i : Index Y := ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
  have e : x∈range (enter i).left := (support _).symm.subset mem_irreducibleComponent
  obtain ⟨y,r⟩ := e
  exact t i (subset_closure ⟨y,congrArg f.left r⟩)

abbrev Test (A:Site) := CurveComparisons.To (curve 1) A
def test (A:Site) (Z:Closeds A.X.left) (s:Small (source Z)) : Test A := ⟨⟨sub A Z,s⟩,map A Z⟩
abbrev arrow {A:Site} (f:Test A) := f.2.betti 1
abbrev mixed {A:Site} (f:Test A) := (curve 1).mixed f.1

theorem together {A:Site}{ι:Type*} [Finite ι] (f:ι→Test A) :
    ∃Z:Closeds A.X.left,Small (source Z) ∧ ∀i,range (f i).2.hom.left⊆Z := by
  choose G a b using fun i => enclosure (f i).2.hom (f i).1.prop
  obtain ⟨Z,c,d⟩ := enclose G a
  exact ⟨Z,CurveClosures.small _ c,fun i => (b i).trans (d i)⟩


end SharpPeriods.CurvePullbacks
