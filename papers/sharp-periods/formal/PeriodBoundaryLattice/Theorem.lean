module

public import PeriodBoundaryLattice.Spectrum

@[expose] public section

/-!
# The canonical Deligne lattice of a disc equation
-/

namespace SharpPeriods.BoundaryLattice

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm

set_option autoImplicit false

noncomputable section

/-!
## Recovery of the meromorphic coefficient and its algebraic curve restriction
-/

section d3coeff

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
open Exponential
variable {A : ℂ → Sq ℂ r} {c : ℝ} {F : Disc.LogSolution A c}
  {B : Sq ℂ r} {U T : Sq K r} {S : Set ℚ}
namespace Chart
variable (Q : Chart F S)
def coefficient := (Q.U.map euler.op + Q.U * fixed Q.B) * Q.U⁻¹

theorem coefficient_rep : Matches Q.coefficient A := by
  have h := (Q.rep.deriv.add (Q.rep.mul (Matches.const Q.B))).mul (Q.rep.inv Q.unit)
  intro i j
  apply (h i j).congr
  filter_upwards [BoundaryDisc.near (c:=c)] with z hz
  let V := BoundaryDisc.frame F Q.B
  have he : z • Matrix.of (fun i j=>deriv (fun t=>V t i j) z) + V z * Q.B = A z * V z := by
    ext k l
    change z * deriv (fun t=>V t k l) z + _ = _
    rw [(BoundaryDisc.frame_deriv F Q.B Q.deck hz k l).deriv,mul_div_cancel₀ _ hz.1,Matrix.sub_apply,sub_add_cancel]
  change ((z • _ + V z * Q.B) * (V z)⁻¹) i j = _
  rw [he,mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (BoundaryDisc.invertible F Q.B hz)),mul_one]

include Q in
theorem controlled : BoundaryDisc.Controlled F := by
  let G : Disc.LogSolution (fun _=>Q.B) c :=
    { Y := BoundaryDisc.power Q.B
      M := F.M
      unit := fun w _=>BoundaryDisc.unit _ w
      deck := fun w _=>by rw [BoundaryDisc.power_add,Q.deck]
      eqn := fun w _ i j=>by rw [(BoundaryDisc.commutes _ _).eq];exact BoundaryDisc.derivative _ _ _ _ }
  exact ⟨c,le_rfl,_,_,continuousAt_const,fun i j=>(Q.rep i j).meromorphic,
    G,rfl,fun _ h=>(BoundaryDisc.reconstruct F Q.B Q.deck h).symm⟩
end Chart

theorem exists_iff (hs : Representatives S) :
    Nonempty (Chart F S) ↔ BoundaryDisc.Controlled F ∧ QuasiUnipotent F.M :=
  ⟨fun ⟨Q⟩=>⟨Q.controlled,Q.quasi⟩,fun ⟨h,g⟩=>⟨(unramified hs h g).choose⟩⟩

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
  (u : Fin n→R) (Y : Fin n→Sq R r) (f : R →ₐ[ℂ] K)

def pull : Sq K r := fun a b => ∑i,euler.op (f (u i)) * f (Y i a b)

theorem pulls (γ : CurveTest.Arc R c) : Matches (pull u Y γ.germ) (γ.matrix u Y) := by
  intro i j
  simp only [RingHom.id_apply,pull,Arc.matrix]
  refine Rep.sum Finset.univ fun a _ => ?_
  exact (γ.germ_rep (u a)).logarithmic.mul (γ.germ_rep (Y a i j))

variable [Algebra.FiniteType ℂ R] {u Y}
theorem arc (h : CurveTest.Test u Y) (γ : CurveTest.Arc R c)
    (F : Disc.LogSolution (γ.matrix u Y) c) (hs : Representatives S) :
    Nonempty (Chart F S) :=
  (exists_iff hs).mpr ⟨BoundaryDisc.controlled γ F h.stable,h.monodromy _ γ F⟩

theorem ramified (h : CurveTest.Test u Y) (γ : CurveTest.Arc R c) (F : Disc.LogSolution (γ.matrix u Y) c)
    {k : ℕ} (hk : 0<k) (hm : IsNilpotent (F.M^k-1)) : Nonempty (Chart (BoundaryDisc.ramify F hk) {0}) :=
  zero_chart ((BoundaryDisc.controlled γ F h.stable).ramify hk) hm

end d3coeff

/-!
## The canonical Deligne lattice of a disc equation
-/

section d3claims

open SharpPeriods.Lattice HolomorphicGerm Exponential
open scoped Classical CurveTest CurveTest.DiscGerm

structure Claims : Prop where
  intervals : ∀a:ℚ,Separate (Ico a (a+1)) ∧ Representatives (Ico a (a+1)) ∧
    Separate (Ioc a (a+1)) ∧ Representatives (Ioc a (a+1))
  spectrum : ∀{r} (B:Mat r) (S:Set ℚ),Labels S B ↔ Spectrum S B
  disc : ∀{r} {A:ℂ → Mat r} {c} (F:Disc.LogSolution A c) {S:Set ℚ},Representatives S →
    (Nonempty (Chart F S) ↔ BoundaryDisc.Controlled F ∧ QuasiUnipotent F.M)
  lattice : ∀{r} {A:ℂ → Mat r} {c} {F:Disc.LogSolution A c} {S:Set ℚ},Separate S → ∀Q:Chart F S,
    (∀W:Chart F S,Q=W) ∧ (∃p:Poly,Q.B=Polynomial.aeval F.M p) ∧ Matches Q.coefficient A ∧
    ∀T,Matches T A → (∀P,Normal (connection T) S P ↔ P=Q.lattice) ∧
      (∀i,(basis Q.U Q.unit i).val=Q.U⁻¹ i) ∧ ∀x,
      (connection T).op (Q.frame x).val=(Q.frame (action (regular Q.B) x)).val ∧
      red r (action (regular Q.B) x)=red r x ᵥ* Q.B
  maps : ∀{r s} {A:ℂ → Mat r} {c} {F:Disc.LogSolution A c} {A':ℂ → Mat s} {c'} {F':Disc.LogSolution A' c'}
    {S:Set ℚ},Separate S → ∀(Q:Chart F S) (W:Chart F' S) (V:Rect K r s),
    Horizontal Q.coefficient W.coefficient V → ∃Z:Rect ℂ r s,Z*W.B=Q.B*Z ∧ V*W.U=Q.U*fixed Z
  algebraic : ∀{R:Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {r n} {u:Fin n→R} {Y:Fin n→Sq R r},CurveTest.Test u Y → ∀{c} (γ:CurveTest.Arc R c)
      (F:Disc.LogSolution (γ.matrix u Y) c),Matches (pull u Y γ.germ) (γ.matrix u Y) ∧
    (∀S,Representatives S → Nonempty (Chart F S)) ∧
    ∀k (hk:0<k),IsNilpotent (F.M^k-1) → Nonempty (Chart (BoundaryDisc.ramify F hk) {0})

theorem verified : Claims where
  intervals a := ⟨left_closed a,represents_left a,right_closed a,represents_right a⟩
  spectrum _ _ := ⟨Labels.spectrum,Spectrum.labels⟩
  disc _ _ := exists_iff
  lattice hs Q := ⟨Q.same hs,Q.polynomial hs,Q.coefficient_rep,fun _ h=>
    ⟨Q.unique hs h,basis_apply Q.U Q.unit,Q.rule h⟩⟩
  maps hs Q W _ := Q.transport W hs Q.coefficient_rep W.coefficient_rep
  algebraic h _ γ F := ⟨pulls _ _ γ,fun _=>arc h γ F,fun _=>ramified h γ F⟩

end d3claims

end
end SharpPeriods.BoundaryLattice
