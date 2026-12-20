module

public import PeriodGeometricScalar.Projection
public import PeriodGeometricScalar.Transport

@[expose] public section

/-!
# Scalar transport along a connected incidence over a contractible base cell
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}

variable [Smooth S.hom] {P : Pair S} (D : Image P) {k v : ℕ} {L : Assignment} {R : Selection}
  {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}
  (W : Window S j) (s : Fin v → Op.sections W.U D.M) (J : Set (RealSpace (k+(j+j))))

def Situated : Prop :=
  ∀ z ∈ J, ∃ h : suffix z ∈ W.Y,
    (initial z,W.point ⟨suffix z,h⟩) ∈ U ∧
    a (initial z) (W.point ⟨suffix z,h⟩) = D.sections s (initial z) (W.point ⟨suffix z,h⟩)

theorem on_piece (hL : Reads R L) (hD : R D) (hb : Branch P U a f)
    (hw : IsCell W.Y) (hJ : IsCell J) (hj : Described (· ∈ J))
    (h : Situated D (U := U) (a := a) W s J) :
    Def L (Cycles.mapGraph (initial '' J) (Grid.split ∘ f)) := by
  have := cell_contractible hJ
  have hp : Continuous (suffix : RealSpace (k+(j+j)) → RealSpace (j+j)) :=
    continuous_pi fun i => by simp only [suffix_apply]; exact continuous_apply _
  have ht : Continuous (initial : RealSpace (k+(j+j)) → RealSpace k) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd (j+j) i)
  let b : C(J,W.Y) := ⟨fun z => ⟨suffix z.val,(h z.val z.prop).choose⟩,by
    apply Continuous.subtype_mk
    exact hp.comp continuous_subtype_val⟩
  let p : C(J,W.locus) := ⟨fun z => W.inc (b z),W.homeo.continuous.comp b.continuous⟩
  let t : C(J,U) := ⟨fun z => ⟨(initial z.val,(p z).val.2),(h z.val z.prop).choose_spec.1⟩,by
    apply Continuous.subtype_mk
    exact (ht.comp continuous_subtype_val).prodMk
      ((Locus.up W.locus).continuous.comp p.continuous)⟩
  let x : J := Classical.choice inferInstance
  obtain ⟨c,hc⟩ := hb (t x)
  obtain ⟨w,hf,he⟩ := extend D W hw (p x) c
  let g (z) (i) := evaluated D W (s i) w z
  have hd : Def L (Cycles.mapGraph W.Y (Grid.split ∘ g)) :=
    tuple (Def.signs L W.semi.choose_spec) g fun i => hL D hD W hw (s i) w _ hf (evaluation D W _ _)
  apply project J W.Y _ _ hj hd
  intro z hz
  let y : J := ⟨z,hz⟩
  let γ := PathConnectedSpace.somePath x y
  have e := hf (p x) (p y) (γ.map p.continuous)
  rw [he] at e
  have q := hc (t y) (γ.map t.continuous) (w (p y)) e
  change a (initial z) (W.point (b y)) (w (p y)) = f (initial z) at q
  have hh : a (initial z) (W.point (b y)) = D.sections s (initial z) (W.point (b y)) :=
    (h z hz).choose_spec.2
  rw [hh] at q
  refine ⟨(b y).prop,congrArg Grid.split ?_⟩
  rw [← q]
  exact funext fun i => (evaluation D W (s i) w (p y)).symm

end SharpPeriods.GeometricScalar
