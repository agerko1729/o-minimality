module

public import PeriodGeometricIntegrals.Coordinates

@[expose] public section

/-!
# The semialgebraic incidence of a period window with an affine stratum
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricStrata AlgebraicBundle
open AlgebraicBundleSheet RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry AffineRings
open SharpLN.LN SharpLN.Filtration GeometricScalar Stokes.Description Volumes Boxes
variable {Y : Schemes.Space} {j : ℕ} (W : Window Y j)
  {K : Type} [CommRing K] [Algebra ℂ K] (A : Emb K)
  (g : Schemes.affine K ⟶ Schemes.affine (Op.ring W.U))

def incidence : Set (RealSpace (j+j+A.dim)) := {z | initial z ∈ W.Y ∧ suffix z ∈ A.locus ⊥ ∧
  initial z = projection W A g (suffix z)}

theorem described : Described (· ∈ incidence W A g) := by
  have u := Tuple.copy (Copy.left (j+j) A.dim)
  have v := Tuple.copy (Copy.right (j+j) A.dim)
  exact (W.semi.pull u).both (((A.described ⊥).pull v).both (u.eqv ((polynomial W A g).pre (Copy.right (j+j) A.dim))))

abbrev Z := incidence W A g

def source : C(Z W A g,Pt K) :=
  let p : C(Z W A g,A.locus ⊥) := ⟨fun z => ⟨suffix z.val,z.prop.2.1⟩,
    (continuous_suffix.comp continuous_subtype_val).subtype_mk _⟩
  ⟨fun z => A.point (p z).prop,(A.continuous_point ⊥).comp p.continuous⟩

theorem slot (z : Z W A g) : A.store (source W A g z) = suffix z.val :=
  A.store_point z.prop.2.1

theorem meets (z : Z W A g) : W.test.allowed (initial z.val) (point W g (source W A g z)) := by
  have h := through W g (show Schemes.origin (Schemes.specMap (source W A g z)) ∈ ⊤ from trivial)
  refine (W.allowed ..).mpr ⟨z.prop.1,(W.atPoint _ _ h).mp ?_⟩
  rw [← projection_at W A g,slot]
  exact z.prop.2.2

def target : C(Z W A g,W.locus) :=
  ⟨fun z => ⟨(initial z.val,point W g (source W A g z)),meets W A g z⟩,
    ((continuous_pi fun i => (continuous_apply (Fin.castAdd A.dim i)).comp continuous_subtype_val).prodMk
      ((point W g).continuous.comp (source W A g).continuous)).subtype_mk _⟩

end SharpPeriods.GeometricIntegrals
