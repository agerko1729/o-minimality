module

public import PeriodDeligneLine.Rings
public import PeriodAlgebraicBundleBase

@[expose] public section

/-! # Two rows of the relative complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable (S : Rings B G)

def leg (i : G.Node) (n : ℕ) : Omega B (S.R i) n →ₗ[ℂ] S.rel.E :=
  (LinearMap.single ℂ (fun j => AlgebraicBundleRelative.Forms B (S.R j)) i).comp
    (LinearMap.single ℂ (Omega B (S.R i)) n)

theorem hit (i n x) : leg S i n x i n = x := by
  simp only [leg,LinearMap.comp_apply,LinearMap.single_apply,Pi.single_eq_same]

theorem miss (i n x j) (h : j≠i) : leg S i n x j = 0 := Pi.single_eq_of_ne h _

theorem off (i n x j l) (h : l≠n) : leg S i n x j l = 0 := by
  by_cases a : j=i
  · subst j
    simp only [leg,LinearMap.comp_apply,LinearMap.single_apply,Pi.single_eq_same,Pi.single_eq_of_ne h]
  rw [miss S _ _ _ _ a];rfl

theorem cut (i n k x) (e : n+G.level i=k) : S.grade.part k (leg S i n x)=leg S i n x := by
  funext j l
  rw [S.part]
  split_ifs with a
  · rfl
  by_cases b : j=i
  · subst j
    exact (off S i n x i l fun h => a (h ▸ e)).symm
  rw [miss S _ _ _ _ b];rfl

theorem ext {k : ℕ} {x y : S.rel.E} (h : S.grade.part k x = x) (g : S.grade.part k y=y)
    (e : x 0 k=y 0 k) (r : ∀ l,k=l+1 → x 1 l=y 1 l) : x=y := by
  rw [← h,← g]
  funext i l
  rw [S.part,S.part]
  split_ifs with a
  · fin_cases i
    · change l+0=k at a
      subst k;exact e
    · exact r _ a.symm
  rfl

def pack (n : ℕ) (x : Omega B (S.R 0) (n+1)) (y : Omega B (S.R 1) n) : S.rel.E :=
  leg S 0 (n+1) x + leg S 1 n y

theorem pack₁ (n x y) : pack S n x y 0 (n+1)=x := by
  rw [pack,Pi.add_apply,miss S 1 n y 0 (by decide),Pi.add_apply,Pi.zero_apply,add_zero,hit]

theorem pack₂ (n x y) : pack S n x y 1 n=y := by
  rw [pack,Pi.add_apply,miss S 0 (n+1) x 1 (by decide),Pi.add_apply,Pi.zero_apply,zero_add,hit]

theorem homogeneous (n x y) : S.grade.part (n+1) (pack S n x y)=pack S n x y := by
  rw [pack,map_add,cut S 0 (n+1) (n+1) x rfl,cut S 1 n (n+1) y rfl]

theorem part₀ (x : S.rel.E) : S.grade.part 0 x=leg S 0 0 (x 0 0) := by
  refine ext S (S.grade.idem _ _) (cut S _ _ _ _ rfl) ?_ fun l e => by omega
  rw [hit,S.part];exact ite_eq_left rfl

theorem part (n) (x : S.rel.E) : S.grade.part (n+1) x=pack S n (x 0 (n+1)) (x 1 n) := by
  refine ext S (S.grade.idem _ _) (homogeneous S _ _ _) ?_ ?_
  · rw [pack₁,S.part];exact ite_eq_left rfl
  intro l e
  cases Nat.succ.inj e
  rw [pack₂,S.part];exact ite_eq_left rfl

theorem step₀ (v : S.rel.E) (k : ℕ) :
    S.rel.d v 0 (k+1) = d B (S.R 0) k (v 0 k) := congrFun (left S.block v) _

theorem step₁ (v : S.rel.E) (k : ℕ) : S.rel.d v 1 (k+1) =
    pull (S.map 0 1 edge) (k+1) (v 0 (k+1)) - d B (S.R 1) k (v 1 k) :=
  congrFun (right S.block v) _

theorem step (v : S.rel.E) : S.rel.d v 1 0 = pull (S.map 0 1 edge) 0 (v 0 0) := by
  rw [right S.block]
  exact sub_zero _

theorem diff (n x y) : S.rel.d (pack S n x y)=pack S (n+1)
    (d B (S.R 0) (n+1) x) (pull (S.map 0 1 edge) (n+1) x - d B (S.R 1) n y) := by
  conv_lhs => rw [← homogeneous S n x y,S.grade.succ,part,step₀,step₁,pack₁,pack₂]

theorem diff₀ (x) : S.rel.d (leg S 0 0 x)=pack S 0 (d B (S.R 0) 0 x) (pull (S.map 0 1 edge) 0 x) := by
  conv_lhs => rw [← cut S 0 0 0 x rfl,S.grade.succ,part,step₀,step,hit]

end SharpPeriods.DeligneLine


end

/-! ## The marked punctured line diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable {n m : ℕ} {P : Poles B n} (M : Marks P m)

abbrev D := rings M.eval
abbrev V (B : Type) (m n : ℕ) := Marks.Index m n → B
abbrev Q (P : Poles B n) (m : ℕ) := Marks.Omega (P:=P) (m:=m)

instance sm (i) : Algebra.Smooth B ((D M).R i) := by
  have : Algebra.Smooth B P.Ring := P.smooth
  exact smooth M.eval i

def pair : Q P m →ₗ[ℂ] (D M).rel.E :=
  ((leg (D M) 0 1).comp ((line B P.Ring P.t).restrictScalars ℂ)).coprod
    ((leg (D M) 1 0).comp ((fn B (Marks.Ring B m)).restrictScalars ℂ))

def extract (v : (D M).rel.E) : Q P m :=
  (contract B P.Ring P.dx (v 0 1),read B _ (v 1 0))

theorem exact_pair (x : Q P m) : extract M (pair M x)=x := by
  change extract M (pack (D M) 0 (line B P.Ring P.t x.1) (fn B (Marks.Ring B m) x.2)) = x
  rw [extract,pack₁,pack₂,contract_line,read_fn]

theorem full (v : (D M).rel.E) : pair M (extract M v)=(D M).grade.part 1 v := by
  change pack (D M) 0 (line B P.Ring P.t (contract B P.Ring P.dx (v 0 1)))
    (fn B (Marks.Ring B m) (read B (Marks.Ring B m) (v 1 0))) = _
  rw [line_contract,fn_read,part (D M) 0]

theorem graded (x : Q P m) : (D M).grade.part 1 (pair M x)=pair M x :=
  homogeneous (D M) 0 _ _

theorem beyond (k : ℕ) (x : (D M).rel.E) : (D M).grade.part (k+2) x=0 := by
  have a : x 0 (k+2)=0 := higher P k _
  have b : x 1 (k+1)=0 := etale B (Marks.Ring B m) k _
  rw [part (D M) (k+1),a,b,pack,map_zero,map_zero]; exact add_zero (0 : (D M).rel.E)

theorem cycle (x : Q P m) : pair M x ∈ (D M).rel.Z := by
  change (D M).rel.d (pair M x) = 0
  rw [← graded M x,(D M).grade.succ,beyond M 0]

def z : Q P m →ₗ[ℂ] (D M).rel.Z := (pair M).codRestrict _ (cycle M)
def classOf : Q P m →ₗ[ℂ] (D M).H 1 :=
  ((D M).grade.at' 1).comp ((D M).rel.cls.comp (z M))

theorem value (x) : (classOf M x).val = (D M).rel.cls (z M x) :=
  congrArg (D M).rel.cls (Subtype.ext (graded M x))

def fn₀ (x : P.Ring) := leg (D M) 0 0 (fn B P.Ring x)

theorem diff_fn (x) : (D M).rel.d (fn₀ M x)=pair M (M.d x) := by
  rw [fn₀,diff₀]
  change pack (D M) 0 (d B P.Ring 0 (fn B P.Ring x)) (pull M.eval 0 (fn B P.Ring x)) = _
  rw [d_dx,pull_fn];rfl

theorem low (x : (D M).rel.E) : (D M).grade.part 0 x = fn₀ M (read B P.Ring (x 0 0)) := by
  rw [part₀,fn₀,fn_read]

theorem onto : Surjective (classOf M) := by
  intro x
  obtain ⟨y,hy⟩ := x.prop
  obtain ⟨v,rfl⟩ := (D M).rel.onto y
  refine ⟨extract M v.val,Subtype.ext ?_⟩
  rw [value,← hy,(D M).grade.cls]
  exact congrArg (D M).rel.cls (Subtype.ext (full M v.val))

theorem vanishes (x : Q P m) : classOf M x=0 ↔ x∈M.d.range := by
  constructor
  · intro e
    have h : (D M).rel.cls (z M x)=0 := (value M x).symm.trans (congrArg Subtype.val e)
    obtain ⟨t,ht⟩ := ((D M).rel.exact _).mp h
    refine ⟨read B P.Ring (t 0 0), (show Injective (pair M) from ?_) ?_⟩
    · exact LeftInverse.injective (exact_pair M)
    rw [← diff_fn,← low,(D M).grade.succ,ht]
    exact graded M x
  rintro ⟨t,rfl⟩
  apply Subtype.ext
  rw [value]
  exact ((D M).rel.exact _).mpr ⟨_,diff_fn M t⟩

end SharpPeriods.DeligneLine


end

/-! ## A free basis on relative Kähler cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable {n m : ℕ} {P : Poles B n} (M : Marks P m)

theorem scale (b : B) (x : Q P m) :
    AlgebraicBundleBase.act (D M) b (pair M x)=pair M (b • x) := by
  have e := AlgebraicBundleBase.homogeneous (D M) b 1 (pair M x)
  rw [graded] at e
  change (D M).grade.part 1 (AlgebraicBundleBase.act (D M) b (pair M x)) = AlgebraicBundleBase.act (D M) b (pair M x) at e
  rw [← e,← full]
  congr 1
  have u (v : (D M).rel.E) :
      extract M (AlgebraicBundleBase.act (D M) b v) = b • extract M v := by
    unfold extract
    rw [AlgebraicBundleBase.apply,AlgebraicBundleBase.apply]
    change (contract B P.Ring P.dx (P.c b • _),
      read B (Marks.Ring B m) (algebraMap B (Marks.Ring B m) b • _)) = _
    rw [map_smul,map_smul,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul];rfl
  rw [u,exact_pair]

abbrev base : Module B ((D M).H 1) := AlgebraicBundleBase.baseModule (D M) 1
attribute [local instance] base

def cl : Q P m →ₗ[B] (D M).H 1 where
  toFun := classOf M
  map_add' := map_add (classOf M)
  map_smul' a x := by
    apply Subtype.ext
    change (classOf M (a • x)).val=(AlgebraicBundleBase.times (D M) a).h (classOf M x).val
    rw [value,value]
    exact congrArg (D M).rel.cls (Subtype.ext (scale M a x).symm)

def entry : V B m n →ₗ[B] (D M).H 1 := (cl M).comp Marks.normal

theorem bijective : Bijective (entry M) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    obtain ⟨t,ht⟩ := (vanishes M (Marks.normal v)).mp h
    exact (M.zero ht.symm).1
  intro v
  obtain ⟨x,rfl⟩ := onto M v
  obtain ⟨w,t,he⟩ := M.coordinates x
  refine ⟨w,?_⟩
  rw [← he,map_add,(vanishes M (M.d t)).mpr ⟨_,rfl⟩,add_zero]
  rfl

def frame : V B m n ≃ₗ[B] (D M).H 1 := LinearEquiv.ofBijective _ (bijective M)
def basis := (Pi.basisFun B (Marks.Index m n)).map (frame M)
theorem basis_eq (i) : basis M i = entry M (Pi.single i 1) := by
  rw [basis,Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

theorem low_unique (v : (D M).rel.Z) : (D M).grade.part 0 v.val=0 := by
  have h : (D M).rel.d ((D M).grade.part 0 v.val)=0 := (D M).grade.cycle 0 _ v.prop
  rw [low,diff_fn] at h
  have t : Marks.normal (0:V B m n) = M.d (read B P.Ring (v.val 0 0)) := by
    apply (show Injective (pair M) from LeftInverse.injective (exact_pair M))
    rw [map_zero,map_zero,h]
  rw [low,(M.zero t).2,fn₀,map_zero,map_zero]

theorem other {k : ℕ} (h : k≠1) : (D M).H k=⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨v,rfl⟩
  obtain ⟨u,rfl⟩ := (D M).rel.onto v
  rw [(D M).grade.cls]
  have e : (D M).grade.z k u = 0 := by
    apply Subtype.ext
    obtain _|_|k := k
    · exact low_unique M u
    · exact (h rfl).elim
    exact beyond M _ _
  rw [e,map_zero];exact Submodule.zero_mem _

end SharpPeriods.DeligneLine
