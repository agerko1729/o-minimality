module

public import PeriodDeligneSpecialize
public import PeriodAlgebraicBundleRealization.Operator

@[expose] public section

/-! # Simplicial support on relative de Rham cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelative
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneSpecialize
open AlgebraicBundleRealization AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

structure Levels (G:Diagram.Shape) where
  row : G.Node→ℕ
  order : ∀i j,G.Edge i j → row i≤row j
  bound : ∀i,row i≤G.level i

variable (B:Levels G) (m:ℤ)
abbrev rejected : Mask G := fun i _ => B.row i < m
abbrev allowed := keep S (rejected B m)

def cut : Module.End ℂ S.rel.E where
  toFun v i := if B.row i < m then 0 else v i
  map_add' x y := by
    funext i n;by_cases h:(B.row i:ℤ)<m <;> simp [h]
    rfl
  map_smul' c x := by
    funext i n;by_cases h:(B.row i:ℤ)<m <;> simp [h]
    exact (smul_zero c (A:=DeRham.Omega K (S.R i) n)).symm

theorem atRow (v i) : cut S B m v i=if B.row i < m then 0 else v i := rfl
theorem zero {v} (hv:v∈allowed S B m) (i) (h:(B.row i:ℤ)<m) : v i=0 := funext fun n => hv i n h
theorem mem (v) : cut S B m v∈allowed S B m := by
  intro i n h
  rw [atRow,ite_eq_left h];rfl
theorem fixed {v} (e:v∈allowed S B m) : cut S B m v=v := by
  funext i
  rw [atRow]
  split
  · exact (zero S B m e i ‹_›).symm
  rfl

theorem differential {v} (h:v∈allowed S B m) : S.rel.d v∈allowed S B m := by
  apply Submodule.add_mem
  · intro i n hi
    rw [Block.vert,zero S B m h i hi,map_zero,smul_zero];rfl
  intro i n hi
  have z : S.block.h v i=0 := by
    rw [Block.horiz]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ => ?_
    rw [zero S B m h j (lt_of_le_of_lt (Nat.cast_le.mpr (B.order j i e)) hi),map_zero,smul_zero]
  rw [z];rfl

def filtration : Deligne.Filtration S.grade where
  sub := allowed S B
  down := fun _ _ h _ t i n e => t i n (lt_of_lt_of_le e h)
  diff := fun _ _ h => differential S B _ h
  part := by
    intro k j v hv i n hi
    rw [S.part,show v i n=0 from hv i n hi,ite_self]

abbrev W (k:ℕ) (n:ℤ) := classes S (rejected B (k-n)) k
theorem increasing (k:ℕ) : Monotone (W S B k) :=
  fun _ _ h => (filtration S B).mono k (sub_le_sub_left h k)
theorem total (k:ℕ) : W S B k k=⊤ := by
  have t : keep S (rejected B ((k:ℤ)-k))=PureForms.forms S 0 := by
    rw [PureForms.full S le_rfl]
    exact top_unique (fun _ _ i _ h => by unfold rejected at h;omega)
  unfold W classes
  rw [t]
  exact PureForms.exhaustive S k le_rfl
theorem negative (k:ℕ) : W S B k (-1)=⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨z,hz,w,u⟩ := ((filtration S B).mem k _ x).mp hx
  have t : z.val=0 := by
    rw [←hz]
    funext i n
    rw [S.part]
    split
    · exact w i n (by have := B.bound i;unfold rejected;omega)
    rfl
  exact Subtype.ext (u.symm.trans ((congrArg S.rel.cls (show z=0 from Subtype.ext t)).trans (map_zero _)))

end SharpPeriods.DeligneRelative


end

/-! ## Gauss–Manin preservation of simplicial support -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelative
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneSpecialize
open AlgebraicBundleRealization AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

open PureForms (sequence)
variable {n:ℕ} (T:Coframe.Coordinates ℂ K (Fin n)) (h:S.Sub T) (B:Levels G)

theorem slice (p:ℤ) (v i k) : cut S B p v i k=if B.row i < p then 0 else v i k := by
  rw [atRow];split <;> rfl

theorem cut_forget (p v) :
    (sequence S T h).π.f (cut S.abs B p v) = cut S B p ((sequence S T h).π.f v) := by
  funext i k
  rw [slice]
  change forget K (S.R i) k (cut S.abs B p v i k) = if B.row i < p then 0 else forget K (S.R i) k (v i k)
  rw [slice]
  split <;> simp only [map_zero]

theorem cut_wedge (p:ℤ) (j:Fin n) (v) :
    (sequence S T h).ω j (cut S.abs B p v) = cut S.abs B p ((sequence S T h).ω j v) := by
  funext i k
  rw [slice]
  cases k with
  | zero =>
    change G.sign i • (0 : DeRham.Omega ℂ (S.R i) 0) = if B.row i < p then 0 else G.sign i • 0
    simp
  | succ k =>
    let a := AlgebraicBundleRelative.t (S.R i) T j
    change G.sign i • DeRham.wedge ℂ a k (cut S.abs B p v i k) =
      if B.row i < p then 0 else G.sign i • DeRham.wedge ℂ a k (v i k)
    rw [slice]
    split <;> simp only [map_zero,smul_zero]
theorem witness {p : ℤ} (z : S.rel.Z) (hz : z.val ∈ allowed S B p) :
    ∃ v u, (sequence S T h).Witness v u ∧ (sequence S T h).π.f v = z.val ∧ ∀ i, (sequence S T h).π.f (u i) ∈ allowed S B p := by
  obtain ⟨w,hw⟩ := (sequence S T h).onto z.val
  let v := cut S.abs B p w
  have ev : (sequence S T h).π.f v = z.val := by rw [show v = cut S.abs B p w from rfl,cut_forget,hw,fixed S B p hz]
  obtain ⟨u,hu⟩ := (sequence S T h).exact (S.absolute.d v) (by rw [← Map.chain,ev]; exact z.prop)
  refine ⟨v,fun i => cut S.abs B p (u i),?_,ev,?_⟩
  · have hv := differential S.abs B p (mem S.abs B p w)
    change S.absolute.d v = ∑ i, (sequence S T h).ω i (cut S.abs B p (u i))
    refine ((fixed S.abs B p hv).symm.trans (congrArg (cut S.abs B p) hu.symm)).trans ?_
    change cut S.abs B p (∑ i, (sequence S T h).ω i (u i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (cut_wedge S T h B p j (u j)).symm
  intro i
  rw [cut_forget]
  exact mem S B _ _

theorem parallel (k : ℕ) (p : ℤ) (i : Fin n) (x : S.H k) (hx : x ∈ W S B k p) :
    ((S.respects T h).operators k).d i x ∈ W S B k p := by
  obtain ⟨z,_,hf,he⟩ := ((filtration S B).mem k (k-p) x).mp hx
  obtain ⟨v,u,hu,hv,hw⟩ := witness S T h B z hf
  let y := (sequence S T h).slot hu i
  have e : (sequence S T h).op i x.val = S.rel.cls y := by
    rw [←he]
    exact (sequence S T h).formula hu i z y hv rfl
  refine ⟨y,hw i,?_⟩
  exact (congrArg (S.grade.at' k) e.symm).trans (S.grade.fixes k (((S.respects T h).operators k).d i x))


end SharpPeriods.DeligneRelative


end

/-! ## Algebraic transversality for every derivation on a free Gauss–Manin module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelative
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneSpecialize
open AlgebraicBundleRealization AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

variable {S} {k:ℕ} (A:AlgebraicBundleCut.Ready S k)
def moduleOf (h:Mask G) : Submodule K (Fin A.r→K) where
  carrier := {x|basis A x ∈ classes S h k}
  zero_mem' := by rw [mem_ofPred_eq,map_zero];exact Submodule.zero_mem _
  add_mem' a b := by rw [mem_ofPred_eq,map_add]; exact Submodule.add_mem _ a b
  smul_mem' c x t := by rw [mem_ofPred_eq,AlgebraicBundleRealization.mult];exact DeligneSpecialize.scales h k c _ t

abbrev weight (B:Levels G) (i:ℤ) := moduleOf A (rejected B (k-i))
abbrev hodge (p:ℤ) := moduleOf A (low G p)
theorem w (B:Levels G) : Monotone (weight A B) :=
  fun _ _ h _ t => increasing S B k h t
theorem f : Antitone (hodge A) := fun _ _ h _ t => (PureForms.filtration S).mono k h t

variable [∀i,Algebra.Smooth K (S.R i)] (δ:Derivation ℂ K K)

theorem operator (x:Fin A.r→K) : (connection A).apply δ x=∑j,δ (A.D.x j) • der A j x :=
  Operator.formula A.D (fun j => (der A j).toAddMonoidHom) δ x

theorem stable (B:Levels G) (m:ℤ) (x:Fin A.r→K) (e:x∈weight A B m) :
    (connection A).apply δ x∈weight A B m := by
  rw [operator]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  change basis A (der A j x)∈W S B k m
  rw [sends]
  exact parallel S A.D _ B k m j _ e

theorem transverse (p:ℤ) (x:Fin A.r→K) (e:x∈hodge A p) :
    (connection A).apply δ x∈hodge A (p-1) := by
  rw [operator]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  change basis A (der A j x)∈PureForms.F S k (p-1)
  rw [sends]
  exact PureForms.transverse S A.D _ k p j _ e

end SharpPeriods.DeligneRelative


end

/-! ## The two filtrations and the geometric connection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRelative
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase DeligneSpecialize
open AlgebraicBundleRealization AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar AlgebraicBundleCut.terms
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)

structure Claims : Prop where
  simplicial : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)
    (B:Levels G) (k:ℕ), Monotone (W S B k) ∧ W S B k k=⊤ ∧ W S B k (-1)=⊥
  covariant : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} {S:Rings K G}
    {k:ℕ} (A:AlgebraicBundleCut.Ready S k) [∀i,Algebra.Smooth K (S.R i)] (δ:Derivation ℂ K K)
    (B:Levels G) (m p:ℤ) (x:Fin A.r→K),
    (x∈weight A B m → (connection A).apply δ x∈weight A B m) ∧
    (x∈hodge A p → (connection A).apply δ x∈hodge A (p-1))
theorem verified : Claims :=
  ⟨fun S B k => ⟨increasing S B k,total S B k,negative S B k⟩,
    fun A _ δ B m p x => ⟨stable A δ B m x,transverse A δ p x⟩⟩

end SharpPeriods.DeligneRelative
