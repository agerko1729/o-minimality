module

public import PeriodMarkedLattice.Geometric

@[expose] public section

/-!
# Both disc conditions in the logarithmic basis of a marked line
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


open MarkedMotion MarkedDisc
open RelativeBetti.Monodromy (punctured parameter)
variable {S : Type} [TopologicalSpace S] (F : Family S n m)
  {q : ℝ} (g : C(punctured q,S)) {f : Data n m} (p : Parts f)

theorem comparison (h : p.Valid q) (e : Reads F g f) (w : RelativeBetti.Monodromy.left q) :
    (AdmissibleLog.normalized 2 1 (MarkedWeights.T F ((AdmissibleBetti.turn w).map g.continuous))).comp
      (betti F (g (parameter q w))).toLinearMap =
    -Exponential.turn • (betti F (g (parameter q w))).toLinearMap.comp
      ((hol p).map HolomorphicGerm.origin).vecMulLinear := by
  rw [monodromy F g p h e,origin,residue,neg_smul_neg,LinearMap.smul_comp]

structure Claims : Prop where
  adapted : ∀ {r l : ℕ} (d : ℤ → Set (Fin r)) (w : Fin (l+1) → Set (Fin r)),
    BoundaryFlag.Flags (band K ∘ d) (band K ∘ w) →
    ∀ A : Sq O r,IsNilpotent (A.map HolomorphicGerm.origin) →
    Nil (A.map inc) (standard r) ∧ Strict (standard r) (band K ∘ d) (band K ∘ w) ∧
    Covered (A.map inc) (band K ∘ d) (band K ∘ w) ∧ ∀ q : Change,Check q (A.map inc) (band K ∘ d) (band K ∘ w)
  geometric : ∀ {B : Type} [CommRing B] [Algebra ℂ B] {m n r : ℕ} {P : DeligneKummer.Poles B n}
    (M : DeligneKummer.Marks P m) (T : Coframe.Coordinates ℂ B (Fin r)) (g : B →ₐ[ℂ] K),
    BoundaryLattice.pull T.x (geometric M T) g=eulerMatrix (mapped g M.ratio) ∧
    MarkedLattice.Result (BoundaryLattice.pull T.x (geometric M T) g)
  cohomology : ∀ {S : Type} [TopologicalSpace S] {m n : ℕ} (F : Family S n m) (x : S),
    (W ℂ m n 1).map (betti F x).toLinearMap=MarkedWeights.bottom F x ∧
    (H ℂ m n 1).map (betti F x).toLinearMap=MarkedWeights.top F x ∧
    ∀ γ : Path x x,MarkedWeights.Result F x γ
  logarithm : ∀ {S : Type} [TopologicalSpace S] {m n : ℕ} (F : Family S n m) {q : ℝ}
    (g : C(punctured q,S)) {f : Data n m} (p : Parts f), p.Valid q → Reads F g f →
    ∀ w : RelativeBetti.Monodromy.left q,
    (AdmissibleLog.normalized 2 1 (MarkedWeights.T F ((AdmissibleBetti.turn w).map g.continuous))).comp
      (betti F (g (parameter q w))).toLinearMap =
    -Exponential.turn • (betti F (g (parameter q w))).toLinearMap.comp
      ((hol p).map HolomorphicGerm.origin).vecMulLinear

theorem verified : Claims where
  adapted := @criterion
  geometric M T g := ⟨geometric_pull M T g,by rw [geometric_pull];exact units _⟩
  cohomology F x := ⟨weight F x,hodge_step F x,MarkedWeights.result F x⟩
  logarithm F _ g _ p := comparison F g p


end SharpPeriods.MarkedLattice
