module

public import PeriodSchmidDisc.Approach

@[expose] public section

/-!
# Both central flags have complementary dimensions on each pure grade
-/

noncomputable section

namespace SharpPeriods.SchmidDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


open KashiwaraNumbers (dim jump)
open KashiwaraDisc (point)
open SchmidCoordinates.Frame (layer)
theorem layer_rank {s r : ℕ} {L U : Submodule ℂ (Vec s)} (B : SchmidCoordinates.Frame L U r)
    (X : Submodule ℂ (Vec s)) : dim (B.layer X)=jump L U X := by
  have t : U ⊓ B.q.ker=L :=
    le_antisymm (fun x h => (B.ker x h.1).mp h.2) (fun _ h => ⟨B.le h,B.kills h⟩)
  rw [layer,inf_comm U,KashiwaraNumbers.nullity,inf_assoc,t,jump]

theorem bar_map (z : ℂ) (p : ℤ) :
    (Gbar T D C G Y Q z p).map (H D C G Y z).toLinearMap=
      (KashiwaraDisc.F T D C G Y Q z p).comap (MixedStrictness.starV P _) := by
  ext x
  obtain ⟨v,rfl⟩ := (H D C G Y z).surjective x
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change _ ↔ MixedStrictness.starV P _ (H D C G Y z v)∈KashiwaraDisc.F T D C G Y Q z p
  rw [← SchmidGeometric.reference,KashiwaraDisc.F,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  rfl

include h
theorem conjugate_rank (hz : 0<z.im) (j : Fin (l+1)) (p : ℤ) :
    dim (Gbar T D C G Y Q z p⊓W D C G Y T Q j)=dim (F T D C G Y Q p⊓W D C G Y T Q j) := by
  let E := H D C G Y z
  let x := point D C G Y z
  have := MixedFlags.finite P x
  have u (X : Submodule ℂ (Vec C.r)) :
      dim (X⊓W D C G Y T Q j)=dim (X.map E.toLinearMap ⊓ weights T x j) := by
    rw [← KashiwaraRank.weight T D h C G Y Q hz j,← Submodule.map_inf E.toLinearMap E.injective]
    exact congrArg Int.ofNat (E.finrank_map_eq _).symm
  rw [u,u,bar_map]
  exact KashiwaraNumbers.bar_dim (P.lattice.full x) _ _ (RationalHodge.defined T.rational x j)
variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)

theorem dimensions (n : BoundaryMixed.NoJump T D C G.toGerm Q) (hz : 0<z.im) (p : ℤ) :
    SchmidScale.rank (first T D C G Y Q i B p)+SchmidScale.rank (second T D C G Y Q i B z p)=r := by
  have a := KashiwaraRank.symmetry T D h C G Y Q n i (T.a i+p)
  have b := layer_rank B ⊤
  rw [B.last,jump,top_inf_eq,top_inf_eq] at b
  have x : dim (first T D C G Y Q i B p)+dim (second T D C G Y Q i B z p)=dim (⊤ : Submodule ℂ (Vec r)) := by
    rw [first,second,layer_rank,layer_rank,b,jump,jump,low,high,conjugate_rank T D h C G Y Q hz,
      conjugate_rank T D h C G Y Q hz]
    exact a
  simp only [dim,finrank_top,Module.finrank_pi,Fintype.card_fin] at x
  exact_mod_cast x


end SharpPeriods.SchmidDisc
