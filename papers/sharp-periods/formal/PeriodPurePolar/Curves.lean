module

public import PeriodPurePolar.Dimension

@[expose] public section

/-! # Canonical polarization and the holomorphic periods of smooth curves -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePolar
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes

open PureCup PureDisk PureRiemann PureCech PureFibers
open PureCharts (SpaceOf Algebraic)
open scoped ComplexOrder
variable {X Y:Space} {b:Y⟶X} (p:X⟶affine ℂ) (e:range (along b)=∅)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]

abbrev transport (z:Z2 (SpaceOf X)) :=
  FiniteHodge.pull (pair z) (DeligneCech.backward p e 1).symm.toLinearMap

abbrev Oriented (z:Z2 (SpaceOf X)) :=
  letI : Module.Finite ℤ (RelativeBetti.HZ (P (SpaceOf X)) 1) := DeligneCech.finite p e 1
  PureRiemann.Oriented (X:=SpaceOf X) (DeligneCech.F p e 1 1) z

omit [Smooth (b ≫ p).left] in
theorem toRiemann (z:Z2 (SpaceOf X)) (h:Oriented p e z) :
    PureRotation.Riemann (PureAtlas.full p b 1) (canonical p b 1 1) (transport p e z) := by
  have : Module.Finite ℤ (RelativeBetti.HZ (P (SpaceOf X)) 1) := DeligneCech.finite p e 1
  let g := (DeligneCech.backward p e 1).symm
  let l:=PureAtlas.full p b 1
  let L:=PureRiemann.full (SpaceOf X)
  have t : ∀x,x∈PureAtlas.integral p b 1 ↔ g x∈RelativeBetti.lattice (P (SpaceOf X)) 1 := by
    intro x;rw [←DeligneCech.integral p e,LinearEquiv.apply_symm_apply]
  have u:=PureTransfer.compatible l L g t
  have v (x) (hx:x∈canonical p b 1 1) : g x∈DeligneCech.F p e 1 1:=⟨x,hx,rfl⟩
  have eq (x y):transport p e z x y=pair z (g x) (g y):=rfl
  refine ⟨?_,fun x hx y hy=>h.2.integral _ ((t x).mp hx) _ ((t y).mp hy),
    fun x y=>h.2.skew (g x) (g y),?_,fun x hx y hy=>h.2.isotropic _ (v x hx) _ (v y hy),?_⟩
  · have a:=h.2.half
    rw [DeligneCech.F,LinearEquiv.finrank_map_eq,←g.finrank_eq] at a
    exact a
  · intro x y
    rw [eq,eq,h.2.real]
    exact congrArg₂ (fun x y=>pair z x y) (u x) (u y)
  · intro x hx hn
    rw [eq,←u]
    exact h.2.positive _ (v x hx) ((g.map_ne_zero_iff).mpr hn)

def Realized :=
  (∃D:Atlas (SpaceOf X),Algebraic D) ∧
  (∀D:Atlas (SpaceOf X),Algebraic D → DeligneCech.F p e 1 1=periods D) ∧
  ∃(z:Z2 (SpaceOf X)) (H:PureDegeneration.Polarized (PureAtlas.full p b 1) 1 (canonical p b 1)),
    Oriented p e z ∧ H.H.B=transport p e z ∧ ∀w,Oriented p e w → pair w=pair z

theorem weight_one [SmoothOfRelativeDimension 1 X.hom] [CompactSpace (Point X)]
    (half:PureOne.halfRank p b) (top:Module.finrank ℂ (Dual (b:=b) p 2 idPoint)=1) : Realized p e := by
  have : Module.Finite ℤ (RelativeBetti.HZ (P (SpaceOf X)) 1):=DeligneCech.finite p e 1
  have : Module.Finite ℤ (Z2 (SpaceOf X)):=DeligneCech.finite p e 2
  have : CompactSpace (SpaceOf X):=inferInstanceAs (CompactSpace (Point X))
  have : T2Space (SpaceOf X):=PureCharts.hausdorff p
  obtain ⟨D,hD,hd⟩:=PureCharts.containment p e
  have k:Module.finrank ℂ (V (SpaceOf X) 1)=2*Module.finrank ℂ (DeligneCech.F p e 1 1):=by
    rw [DeligneCech.F,LinearEquiv.finrank_map_eq]
    exact (DeligneCech.backward p e 1).finrank_eq.trans half
  obtain ⟨v,z,hz⟩:=polarization D hd k ((DeligneCech.backward p e 2).finrank_eq.trans top)
  let H:=(toRiemann p e z hz).polarization _ (bounded p b 1).2.1 rfl (bounded p b 1).2.2
  exact ⟨⟨D,hD⟩,fun _ a=>v.trans (PureCharts.compare hD a),z,H,hz,rfl,
    fun w hw=>(orientations hz hw).1⟩

end SharpPeriods.PurePolar
