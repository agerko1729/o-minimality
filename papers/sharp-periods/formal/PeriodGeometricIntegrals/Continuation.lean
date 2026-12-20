module

public import PeriodGeometricIntegrals.Incidence
public import PeriodGeometricIntegrals.Paths

@[expose] public section

/-!
# Scalar continuation restricts to one explicit diagram on the incidence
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
variable [Smooth Y.hom] {P : Pair Y} (D : Image P) (a : Op.sections W.U D.M)
  (f : RealSpace (j+j) → ℂ) (hf : Single D W a f) (Q : Hartshorne.Presentation A.dim)
  (hp : Presents D (via W g) a A Q)

include hp in
theorem used (z : Z W A g) : suffix z.val ∈ Q.used := by
  rw [← slot]
  exact hp.choose_spec.1 _

include hp hf in
theorem continued : Q.pairing.Continuation (Z W A g) (fun _ => ()) (f ∘ initial) := by
  obtain ⟨t,_,he,ht⟩ := hp
  intro y hy
  let u : Z W A g := ⟨y,hy⟩
  obtain ⟨b,hb⟩ := hf (target W A g u)
  refine ⟨reindex Q (slot W A g u) (t _ b),fun z γ hγ => ?_⟩
  have hz : z ∈ Z W A g := γ.target ▸ (hγ 1).1
  let v : Z W A g := ⟨z,hz⟩
  let δ : Path u v := restrictedPath γ hy hz (fun i => (hγ i).1)
  let α := δ.map (source W A g).continuous
  let β := δ.map (target W A g).continuous
  obtain ⟨c,hc,_⟩ := RelativeBetti.Local.travels P.space P.degree (α.map (point W g).continuous) P.stable b
  have h : P.Travels (α.map (point W g).continuous) b c := hc
  have e := congrFun (hb (target W A g v) β c h) 0
  refine ⟨reindex Q (slot W A g v) (t _ c),?_,(reindex_value Q _ _).trans ((he _ c).trans e)⟩
  exact reindex_path Q (α.map A.continuous_store) (γ.map continuous_suffix)
    (slot W A g u) (slot W A g v) (fun i => slot W A g (δ i)) _ _ (ht α b c h)

end SharpPeriods.GeometricIntegrals
