module

public import PeriodKashiwaraTate.Monodromy

@[expose] public section

/-!
# A single step on the quotient by consecutive weights
-/

noncomputable section

namespace SharpPeriods.KashiwaraTate

open Set Function Filter AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open KashiwaraRank (central centralW varies variesW)


variable {E : Type} [AddCommGroup E] [Module ℂ E]
  (A : ℤ → Submodule ℂ E) (L U : Submodule ℂ E) (b : ℤ)

open KashiwaraLimit (grade)
def Vanishes := ∀ p,b<2*p → jump L U (A p)=0
def Simple := ∀ p,grade A L U p=if b<2*p then L else U

theorem map {E' : Type} [AddCommGroup E'] [Module ℂ E'] (φ : E ≃ₗ[ℂ] E') :
    Vanishes (fun i => (A i).map φ.toLinearMap) (L.map φ.toLinearMap) (U.map φ.toLinearMap) b ↔ Vanishes A L U b := by
  have t (V W : Submodule ℂ E) : dim (V.map φ.toLinearMap ⊓ W.map φ.toLinearMap)=dim (V⊓W) := by
    rw [← Submodule.map_inf φ.toLinearMap φ.injective]
    exact congrArg Int.ofNat (φ.finrank_map_eq _)
  simp only [Vanishes,jump,t]

theorem simple [FiniteDimensional ℂ E] (e : L≤U) (v : Vanishes A L U b) (g : Balanced A L U b) : Simple A L U b := by
  intro p
  have m : dim (grade A L U p)=dim L+jump L U (A p) := KashiwaraNumbers.grade_dim _ _ _ e
  split_ifs with hp
  · symm
    apply Submodule.eq_of_le_of_finrank_eq le_sup_left
    apply Int.ofNat_inj.mp
    change dim L=dim (grade A L U p)
    rw [m,v _ hp,add_zero]
  have a := g p
  rw [v (b+1-p) (by omega),add_zero] at a
  apply Submodule.eq_of_le_of_finrank_eq (sup_le e inf_le_left)
  apply Int.ofNat_inj.mp
  change dim (grade A L U p)=dim U
  omega

theorem conjugate {K : Set E} (f : Hodge.Full K) (d : Antitone A)
    (l : RationalHodge.Rational K L) (r : RationalHodge.Rational K U)
    (v : Simple A L U b) (j : Bool) : Simple (((Deligne.Conjugation.lattice f).flags A d).flag j) L U b := by
  cases j
  · exact v
  intro p
  have m := congrArg (Submodule.comap (RationalHodge.conjugate f)) (v p)
  have a := KashiwaraNumbers.real f _ l
  have z := KashiwaraNumbers.real f _ r
  have y (T : Submodule ℂ E) : T≤(RationalHodge.conjugate f).range := fun w _ => (RationalHodge.involution f).surjective w
  change L ⊔ (U ⊓ (A p).comap (RationalHodge.conjugate f))=_
  rw [grade,KashiwaraLimit.restrict,Submodule.comap_sup_of_injective (RationalHodge.involution f).injective (y _) (y _),
    Submodule.comap_inf,a,z] at m
  split_ifs at m ⊢ <;> first | exact m.trans a | exact m.trans z


end SharpPeriods.KashiwaraTate
