module

public import PeriodAlgebraicBundleBase.Change
public import PeriodDeligne.Filtration

@[expose] public section

/-! # The ordinary form-degree filtration of relative algebraic de Rham cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureForms
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
variable (S : Rings K G)
/-- The ordinary Hodge filtration truncates in the differential form
degree, independently of the Čech or diagram degree. -/
def forms (p : ℤ) : Submodule ℂ S.rel.E where
  carrier := {v | ∀ (i : G.Node) (n : ℕ), (n : ℤ) < p → v i n = 0}
  add_mem' hu hv i n h := by rw [Pi.add_apply,Pi.add_apply,hu i n h,hv i n h,add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' r v hv i n h := by rw [Pi.smul_apply,Pi.smul_apply,hv i n h,smul_zero]

theorem decreasing : Antitone (forms S) := fun _ _ e _ h i n g => h i n (g.trans_le e)

theorem vertical (p) : forms S p ≤ (forms S (p+1)).comap S.block.d := by
  intro v hv i n h
  rw [Block.vert,Pi.smul_apply]
  suffices e : (S.block.X i).d (v i) n = 0 by rw [e,smul_zero]
  cases n with
  | zero => rfl
  | succ n =>
    change DeRham.d K (S.R i) n (v i n) = 0
    rw [hv i n (by omega),map_zero]

theorem horizontal (p) : forms S p ≤ (forms S p).comap S.block.h := by
  intro v hv i n h
  let φ : (S.block.X i).E →ₗ[ℂ] DeRham.Omega K (S.R i) n := LinearMap.proj n
  change φ (S.block.h v i) = 0
  rw [Block.horiz,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [map_smul]
  change G.weight j i e • DeRham.pull (S.map j i e) n (v j n) = 0
  rw [hv j n h,map_zero,smul_zero]

theorem differential (p) : ∀ v ∈ forms S p, S.rel.d v ∈ forms S p :=
  fun _ h => (forms S p).add_mem (decreasing S (by omega : p ≤ p+1) (vertical S p h)) (horizontal S p h)

theorem component (k p) : ∀ v ∈ forms S p, S.grade.part k v ∈ forms S p := by
  intro v hv i n h
  change (if n+G.level i = k then v i n else 0) = 0
  simp only [hv i n h,ite_self]

theorem full {p : ℤ} (h : p ≤ 0) : forms S p = ⊤ := by
  refine top_unique fun _ _ _ _ _ => ?_
  omega

theorem vanishes (k : ℕ) {p : ℤ} (h : (k:ℤ) < p) {v} (hv : v ∈ forms S p) :
    S.grade.part k v = 0 := by
  funext i n
  change (if n+G.level i = k then v i n else 0) = 0
  split
  · apply hv i n; omega
  · rfl

def filtration : Deligne.Filtration S.grade :=
  ⟨forms S, decreasing S, differential S, component S⟩

abbrev F (k : ℕ) := (filtration S).on k

theorem exhaustive (k : ℕ) {p : ℤ} (h : p ≤ 0) : F S k p = ⊤ := by
  refine top_unique fun v _ => ?_
  obtain ⟨w,hw⟩ := S.rel.onto v.val
  exact ⟨w,show w.val ∈ forms S p by rw [full S h]; trivial,
    (congrArg (S.grade.at' k) hw).trans (S.grade.fixes k v)⟩

theorem separated (k : ℕ) {p : ℤ} (h : (k:ℤ) < p) : F S k p = ⊥ := by
  refine bot_unique fun v hv => ?_
  obtain ⟨z,hz,he,ev⟩ := ((filtration S).mem k p v).mp hv
  have eq : z = 0 := Subtype.ext (hz.symm.trans (vanishes S k h he))
  exact Subtype.ext (ev.symm.trans ((congrArg S.rel.cls eq).trans (map_zero _)))

theorem bounded (k : ℕ) : (filtration S).Bounded k :=
  ⟨⟨0,exhaustive S k le_rfl⟩,⟨k+1,separated S k (by omega)⟩⟩

variable {L : Type} [CommRing L] [Algebra ℂ L] {t : K →ₐ[ℂ] L} {U : Rings L G}

theorem respects (f : AlgebraicBundleBase.Morphism t S U) :
    (filtration S).Respects (filtration U) f.rel := by
  intro p v hv i n h
  rw [f.relative, hv i n h, map_zero]

theorem natural (f : AlgebraicBundleBase.Morphism t S U) (k p) :
    ∀ v ∈ F S k p, f.coho k v ∈ F U k p :=
  (filtration S).respects f.grade (respects S f) k p

theorem scales (a : K) (k p) : ∀ v ∈ F S k p, AlgebraicBundleBase.restricted S k a v ∈ F S k p := by
  apply (filtration S).respects (AlgebraicBundleBase.homogeneous S a)
  intro j v hv i n h
  change algebraMap K (S.R i) a • v i n = 0
  rw [hv i n h, smul_zero]

/-- This restriction concerns submodules. It makes no claim of local
freeness for the steps in arbitrary smooth affine families. -/
def overBase (k : ℕ) (p : ℤ) : letI := AlgebraicBundleBase.baseModule S k
    Submodule K (S.H k) :=
  letI := AlgebraicBundleBase.baseModule S k
  ⟨(F S k p).toAddSubmonoid, fun a v h => scales S a k p v h⟩

end SharpPeriods.PureForms
