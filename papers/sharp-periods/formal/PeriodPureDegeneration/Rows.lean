module

public import PeriodPureForms
public import PeriodPureDegeneration.Lifting

@[expose] public section

/-! # Vanishing of the horizontal cohomology of ordinary forms -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDegeneration
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleRelative PureForms
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
variable (S : Rings K G)
/-- The row in exterior degree n is a Čech or diagram complex.
Only its horizontal differential is used. -/
def row (n : ℕ) : S.rel.E →ₗ[ℂ] (∀ i, DeRham.Omega K (S.R i) n) where
  toFun v i := v i n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RowExact (k n : ℕ) := ∀ x, S.grade.part k x = x → row S n (S.block.h x) = 0 →
  ∃ y, row S n (S.block.h y) = row S n x

theorem step_down {n : ℕ} {v} (h : v ∈ forms S n) :
    v ∈ forms S ((n:ℤ)+1) ↔ row S n v = 0 := by
  refine ⟨fun hv => funext fun i => hv i n (by omega),fun he i j hj => ?_⟩
  by_cases e : j = n
  · subst j; exact congrFun he i
  exact h _ _ (by omega)

theorem cut_degree (k p v) : S.grade.part k (cut S p v) = cut S p (S.grade.part k v) := by
  funext i n
  change (if n+G.level i=k then if (n:ℤ)<p then 0 else v i n else 0) =
    (if (n:ℤ)<p then 0 else if n+G.level i=k then v i n else 0)
  split <;> split <;> rfl

theorem cut_row (n v) : row S n (cut S n v) = row S n v := funext fun _ => ite_eq_right (lt_irrefl _)

theorem row_h {n x y} (h : row S n x = row S n y) :
    row S n (S.block.h x) = row S n (S.block.h y) := by
  funext j
  let t : (S.block.X j).E →ₗ[ℂ] DeRham.Omega K (S.R j) n := LinearMap.proj n
  change t (S.block.h x j) = t (S.block.h y j)
  simp only [Block.horiz,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ =>
    congrArg (fun a => G.weight i j e • DeRham.pull (S.map i j e) n a) (congrFun h i)

theorem row_diff {n : ℕ} {v} (h : v ∈ forms S n) :
    row S n (S.rel.d v) = row S n (S.block.h v) := by
  have hz : row S n (S.block.d v) = 0 := funext fun i => vertical S n h i n (by omega)
  change row S n (S.block.d v + S.block.h v) = _
  rw [map_add,hz]
  funext i; exact zero_add _

theorem row_exact (k n : ℕ) : Exact (filtration S) k n ↔ RowExact S k n := by
  constructor
  · intro h x hx hv
    let z := cut S n x
    have e : S.grade.part k z = z := by unfold z; rw [cut_degree,hx]
    have f : z ∈ forms S n := cut_mem S n x
    have g : S.rel.d z ∈ forms S ((n:ℤ)+1) :=
      (step_down S (differential S _ _ f)).mpr ((row_diff S f).trans ((row_h S (cut_row S n x)).trans hv))
    obtain ⟨y,hy,he⟩ := h z ⟨e,f,g⟩
    have he' : row S n (z-S.rel.d y) = 0 := funext fun i => he i n (by omega)
    have he'' : row S n z = row S n (S.rel.d y) := funext fun i =>
      sub_eq_zero.mp (congrFun he' i)
    exact ⟨y,(row_diff S hy).symm.trans (he''.symm.trans (cut_row S n x))⟩
  intro h x hx
  have he : row S n (S.rel.d x) = 0 := funext fun i => hx.next i n (by omega)
  obtain ⟨y,hy⟩ := h x hx.degree ((row_diff S hx.step).symm.trans he)
  let z := cut S n y
  have hz : z ∈ forms S n := cut_mem S n y
  have g : row S n (S.rel.d z) = row S n x := (row_diff S hz).trans ((row_h S (cut_row S n y)).trans hy)
  refine ⟨z,hz,fun i j hj => ?_⟩
  change x i j - S.rel.d z i j = 0
  by_cases e : j = n
  · subst j; exact sub_eq_zero.mpr (congrFun g i).symm
  rw [hx.step i j (by omega),differential S _ _ hz i j (by omega),sub_self]

theorem strict_iff : (filtration S).Strict ↔ Lifts (filtration S) :=
  ⟨lifts _,fun h => strict _ h (fun _ x _ => ⟨0,show x ∈ forms S 0 by rw [full S le_rfl];trivial⟩)⟩

theorem diagonal_iff : Diagonal (filtration S) ↔ ∀ k n : ℕ, 2*n ≠ k → RowExact S k n := by
  refine ⟨fun h k n e => (row_exact S k n).mp (h _ _ (by omega)),?_⟩
  intro h k p e
  by_cases g : 0 ≤ p
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le g
    exact (row_exact S k n).mpr (h k n (by omega))
  exact fun x _ => ⟨0,Submodule.zero_mem _,show _ ∈ forms S (p+1) by rw [full S (by omega)];trivial⟩

theorem strict_diag (h : Diagonal (filtration S)) : (filtration S).Strict :=
  (strict_iff S).mpr (diagonal_lifts _ h (fun k => ⟨k+1,fun _ hv => vanishes S k (by omega) hv⟩))

end SharpPeriods.PureDegeneration
