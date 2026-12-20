module

public import PeriodKashiwaraTate.Weights

@[expose] public section

/-!
# Opposition for the relative monodromy filtration of a Tate system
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

open KashiwaraLimit (grade flags)
variable (W : Fin (l+1) → Submodule ℂ E) (n : Fin l → ℤ)
  (v : Monotone W) (w : StrictMono n)

include v w in
theorem centered (i : Fin l) (j : ℤ) :
    grade (AdmissibleGraded.level W n) (W i.castSucc) (W i.succ) j=
      if j<n i then W i.castSucc else W i.succ := by
  have b := v (Fin.castSucc_le_succ i)
  unfold grade KashiwaraLimit.restrict
  split_ifs with q
  · apply sup_eq_left.mpr
    refine inf_le_right.trans (iSup₂_le fun r hr => v ?_)
    have t := w.lt_iff_lt.mp (hr.trans_lt q)
    change r.val+1 ≤ i.val
    exact t
  rw [inf_eq_left.mpr (show W i.succ≤AdmissibleGraded.level W n j from
    le_iSup₂ (f:=fun t (_ : n t≤j) => W t.succ) i (le_of_not_gt q)),sup_eq_right.mpr b]

theorem point_opposed (M : ℤ → Submodule ℂ E) (X : Deligne.Flags E)
    (u : ∀ j,M j=if j<b then L else U) (f : ∀ s p,X.flag s p=if b<2*p then L else U)
    (e : b%2=0) (j : ℤ) : Opposed X M j := by
  by_cases r : j=b
  swap
  · apply DeligneGeometry.empty
    rw [u,u]
    split_ifs <;> first | rfl | omega
  subst j
  have a : M b=U := by rw [u,ite_eq_right (lt_irrefl b)]
  have c : M (b-1)=L := by rw [u,ite_eq_left (by omega)]
  constructor
  · intro s p
    rw [a,c,f,f]
    by_cases k : b<2*p
    · rw [ite_eq_left k,ite_eq_right (show ¬b<2*(b+1-p) by omega),inf_idem]
      exact le_sup_right.trans le_sup_left
    rw [ite_eq_right k,inf_idem]
    exact le_sup_left.trans le_sup_left
  intro s p x hx y hy m
  rw [c] at m ⊢
  by_cases k : b<2*p
  · rw [f,ite_eq_left k] at hx;exact hx.1
  rw [f,ite_eq_left (show b<2*(b+1-p) by omega)] at hy
  rw [← add_sub_cancel_right x y]
  exact L.sub_mem m hy.1

include v w in
theorem opposed {K : Set E} (t : Hodge.Full K) (d : Antitone A) (z : ∀ i,RationalHodge.Rational K (W i))
    (e : ∀ i,n i%2=0) (q : ∀ i : Fin l,Simple A (W i.castSucc) (W i.succ) (n i)) :
    KashiwaraLimit.Graded ((Deligne.Conjugation.lattice t).flags A d) W (AdmissibleGraded.level W n) :=
  fun i => point_opposed _ _ _ _ _ (centered W n v w i)
    (conjugate A _ _ _ t d (z _) (z _) (q i)) (e i)


end SharpPeriods.KashiwaraTate
