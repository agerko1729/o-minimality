module

public import PeriodGeometricStrata.Family
public import PeriodGeometricStrata.Locus

@[expose] public section

/-!
# Cycle continuation restricts to a branch over each stable stratum
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}
open GeometricPeriods

variable {X Y V : Schemes.Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] (k : ℕ)

open SharpLN.LN AlgebraicBundle
variable {b v : ℕ} (U : Locus.Domain S b)

abbrev Values (b v : ℕ) := RealSpace b → (x : Schemes.Point S) → Schemes.betti p i x k → Hodge.Vec v

/-- Only existence of a transporting class giving the scalar value is
required on a possibly unstable ambient base. -/
def Continued (a : Values p i k b v) (g : RealSpace b → Hodge.Vec v) : Prop :=
  ∀ x : U, ∃ c : Schemes.betti p i x.val.2 k, ∀ (y : U) (γ : Path x y),
    ∃ d : Schemes.betti p i y.val.2 k, Schemes.Travels p i k (γ.map (Locus.up U).continuous) c d ∧
      a y.val.1 y.val.2 d = g y.val.1

variable [Smooth V.hom] [CompactSpace V.left] (f : V ⟶ S) (h : Supports p i (range f.left))

def reading (a : Values p i k b v) : Reading (change p i k f h) b v :=
  fun t x c => a t (Schemes.along f x) (Schemes.rebase p i k f x c)

def param : C(restrict U f,U) :=
  ⟨fun z => ⟨(z.val.1,Schemes.along f z.val.2),z.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((Schemes.continuous_along f).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

variable {p i k U} {a : Values p i k b v} {g : RealSpace b → Hodge.Vec v}

theorem Continued.branch (e : Continued p i k U a g) (D : Image (change p i k f h)) :
    Branch (change p i k f h) (restrict U f) (reading p i k f h a) g := by
  let R := Schemes.rebase p i k f
  let q := param U f
  intro x
  obtain ⟨c,hc⟩ := e (q x)
  refine ⟨(R x.val.2).symm c,fun y γ d hd => ?_⟩
  obtain ⟨t,ht,hv⟩ := hc (q y) (γ.map q.continuous)
  change Schemes.betti p i (Schemes.along f x.val.2) k at c
  change Schemes.betti p i (Schemes.along f y.val.2) k at t
  let δ := γ.map (Locus.up (restrict U f)).continuous
  have hy : (change p i k f h).Travels δ ((R x.val.2).symm c) ((R y.val.2).symm t) := by
    apply (Schemes.base_travels p i k f δ _ _).mpr
    change Schemes.Travels p i k (δ.map (Schemes.continuous_along f))
      (R x.val.2 ((R x.val.2).symm c)) (R y.val.2 ((R y.val.2).symm t))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ht
  have hy' : d = (R y.val.2).symm t :=
    (D.dual _).injective ((D.travel _ hd).trans (D.travel _ hy).symm)
  change a _ _ (R y.val.2 d) = _
  rw [hy',Equiv.apply_symm_apply]
  exact hv

end SharpPeriods.GeometricStrata
