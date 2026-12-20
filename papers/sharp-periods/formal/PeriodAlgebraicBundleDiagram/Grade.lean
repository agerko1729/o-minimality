module

public import PeriodAlgebraicBundleDiagram.Comparison

@[expose] public section

/-! # Cohomology in a fixed degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM
structure Grade (C : System) where
  part : ℕ → Module.End ℂ C.E
  idem : ∀ k v,part k (part k v)=part k v
  succ : ∀ k v,C.d (part k v) = part (k+1) (C.d v)
  zero : ∀ v,part 0 (C.d v)=0
namespace Grade
variable {C D : System} (P : Grade C) (k : ℕ)
theorem cycle (v) (hv : v ∈ C.Z) : P.part k v ∈ C.Z := by
  change C.d v = 0 at hv
  change C.d (P.part k v) = 0
  rw [P.succ,hv,map_zero]
theorem boundary (v) : P.part k (C.d v) ∈ C.d.range := by
  cases k with
  | zero => rw [P.zero];exact Submodule.zero_mem _
  | succ k => exact ⟨_,P.succ k v⟩
def z := C.mapZ C (P.part k) (P.cycle k)
def mark := C.map C (P.part k) (P.cycle k) (P.boundary k)
theorem cls (v : C.Z) : P.mark k (C.cls v) = C.cls (P.z k v) := rfl
theorem iterate (v) : P.mark k (P.mark k v) = P.mark k v := by
  obtain ⟨x,rfl⟩ := C.onto v
  exact congrArg C.cls (Subtype.ext (P.idem k x.val))
def H := (P.mark k).range
theorem mem (v) : v ∈ P.H k ↔ P.mark k v = v :=
  ⟨by rintro ⟨y,rfl⟩;exact P.iterate _ _,fun h => ⟨_,h⟩⟩
def at' : C.H →ₗ[ℂ] P.H k := (P.mark k).rangeRestrict
theorem fixes (x : P.H k) : P.at' k x.val = x := Subtype.ext ((P.mem k _).mp x.prop)
variable (Q : Grade D) (p : Map C D)
def Preserves := ∀ k v,Q.part k (p.f v) = p.f (P.part k v)
namespace Preserves
variable {P Q p} (h : P.Preserves Q p) (k : ℕ)
include h in
theorem commutes (v) : Q.mark k (p.h v) = p.h (P.mark k v) := by
  obtain ⟨z,rfl⟩ := C.onto v
  exact congrArg D.cls (Subtype.ext (h k z.val))
def map : P.H k →ₗ[ℂ] Q.H k := p.h.restrict (fun x hx => (Q.mem _ _).mpr (by rw [h.commutes,(P.mem _ _).mp hx]))
theorem comm (x) : h.map k (P.at' k x) = Q.at' k (p.h x) := Subtype.ext (h.commutes _ _).symm
theorem bijective (g : Bijective p.h) : Bijective (h.map k) := by
  refine ⟨fun x y e => Subtype.ext (g.1 (congrArg Subtype.val e)),?_⟩
  intro x;obtain ⟨y,hy⟩ := g.2 x.val
  exact ⟨P.at' k y,by rw [h.comm,hy,Q.fixes]⟩
end Preserves
end Grade

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## A total degree on filtered diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM
variable {G : Diagram.Shape} (C : Block G)
structure Partition where
  cut : ∀ i, ℕ → Module.End ℂ (C.X i).E
  idem : ∀ i k v, cut i k (cut i k v) = cut i k v
  up : ∀ i k v, (C.X i).d (cut i k v) = cut i (k+1) ((C.X i).d v)
  zero : ∀ i v, cut i 0 ((C.X i).d v) = 0
  step : ∀ i j e k v,(C.map i j e).f (cut i k v) = cut j (k+1) ((C.map i j e).f v)
  null : ∀ i j e v,cut j 0 ((C.map i j e).f v) = 0

namespace Partition
variable {C} (P : Partition C)
def project (k) := C.layers.diag C.layers (fun i => P.cut i k)
theorem eval (k v i) : P.project k v i = P.cut i k (v i) := rfl
def grade : Grade C.total where
  part := P.project
  idem k v := funext fun i => P.idem i k (v i)
  succ k v := by
    funext j
    change C.d (P.project k v) j + C.h (P.project k v) j = P.cut j (k+1) (C.d v j + C.h v j)
    simp only [Block.vert,Block.horiz,map_add,map_smul,map_sum]
    refine congrArg₂ (· + ·) (congrArg (G.sign j • ·) (P.up _ _ _)) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    exact congrArg (G.weight i j e • ·) (P.step _ _ _ _ _)
  zero v := by
    funext j
    change P.cut j 0 (C.d v j + C.h v j) = 0
    simp only [Block.vert,Block.horiz,map_add,map_smul,map_sum,P.zero,P.null,smul_zero,Finset.sum_const_zero,add_zero]
theorem preserves {D : Block G} (Q : Partition D) (p : C.Morphism D)
    (h : ∀ i k v,Q.cut i k ((p.map i).f v) = (p.map i).f (P.cut i k v)) : P.grade.Preserves Q.grade p.total :=
  fun k v => funext fun i => h i k (v i)
end Partition

namespace Series
variable {V W : ℕ → Type} [∀n,AddCommGroup (V n)] [∀n,Module ℂ (V n)]
    [∀n,AddCommGroup (W n)] [∀n,Module ℂ (W n)]
def cut (l k : ℕ) : Module.End ℂ (∀n,V n) where
  toFun x n := if n+l=k then x n else 0
  map_add' _ _ := by funext n;by_cases e : n+l=k <;> simp [e]
  map_smul' _ _ := by funext n;by_cases e : n+l=k <;> simp [e]
theorem eval (l k) (x : ∀n,V n) (n) : cut l k x n = if n+l=k then x n else 0 := rfl
theorem idem (l k) (x : ∀n,V n) : cut l k (cut l k x) = cut l k x := by
  funext n;by_cases e : n+l=k <;> simp [eval,e]
theorem step (l k) (y : ∀n,V n) : cut (l+1) (k+1) y = cut l k y := by
  funext n;simp only [eval,← Nat.add_assoc,Nat.add_right_cancel_iff]
theorem null (l) (y : ∀n,V n) : cut (l+1) 0 y = 0 := by
  funext n;rw [eval,ite_eq_right (by omega)];rfl
variable (f : (∀n,V n) →ₗ[ℂ] (∀n,W n))
theorem diagonal (h : ∀ u v n,u n=v n → f u n=f v n) (l k y) : f (cut l k y) = cut l k (f y) := by
  funext n
  by_cases e : n+l=k
  · rw [eval,ite_eq_left e]; exact h _ _ _ (ite_eq_left e)
  rw [eval,ite_eq_right e,h _ 0 n (ite_eq_right e),map_zero];rfl
theorem nil (h : ∀ u,f u 0=0) (l u) : cut l 0 (f u) = 0 := by
  funext n;cases n with
  | zero => simp [eval,h]
  | succ n => rw [eval,ite_eq_right (by omega)];rfl
theorem up (h : ∀ u,f u 0=0) (g : ∀ u v n,u n=v n → f u (n+1)=f v (n+1)) (l k y) :
    f (cut l k y) = cut l (k+1) (f y) := by
  funext n;cases n with
  | zero => simp [eval,h]
  | succ n =>
    by_cases e : n+l=k
    · rw [eval,ite_eq_left (by omega)]; exact g _ _ _ (ite_eq_left e)
    rw [eval,ite_eq_right (by omega),g _ 0 n (ite_eq_right e),map_zero];rfl
end Series

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Homogeneous forms and homogeneous cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
namespace Rings
variable (S : Rings K G)
abbrev split : Partition S.block where
  cut i k := Series.cut (V := DeRham.Omega K (S.R i)) (G.level i) k
  idem i k v := Series.idem (V := DeRham.Omega K (S.R i)) _ _ v
  up i k v := Series.up (V := DeRham.Omega K (S.R i)) (W := DeRham.Omega K (S.R i)) (differential K (S.R i)) (fun _ => rfl)
    (fun _ _ n h => congrArg (DeRham.d K (S.R i) n) h) _ _ v
  zero i v := by
    change Series.cut (V := DeRham.Omega K (S.R i)) (G.level i) 0 ((AlgebraicBundleRelative.differential K (S.R i)) v) = 0
    exact Series.nil (V := DeRham.Omega K (S.R i)) (W := DeRham.Omega K (S.R i)) (AlgebraicBundleRelative.differential K (S.R i)) (fun _ => rfl) (G.level i) v
  step i j e k v := by
    rw [G.order _ _ e,Series.step]
    exact Series.diagonal (V := DeRham.Omega K (S.R i)) (W := DeRham.Omega K (S.R j)) (morph (S.map i j e)).f (fun _ _ n h => congrArg (DeRham.pull _ n) h) _ _ _
  null i j e v := by rw [G.order _ _ e,Series.null]
abbrev grade := S.split.grade
abbrev H (k) := S.grade.H k
theorem part (k v i n) : S.grade.part k v i n = if n+G.level i=k then v i n else 0 := rfl
end Rings

namespace Site
variable {D : Diagram.System G} (F : Site D) (p : D.Cancel)
abbrev split : Partition (F.block p) where
  cut i k := Series.cut (G.level i) k
  idem i k v := Series.idem _ _ v
  up i k v := Series.up (F.sets i).d (fun _ => rfl) (by
    intro u w n h
    funext σ
    change ∑ j : Fin (n+2),Cycles.Chains.sign j * u n _ = ∑ j : Fin (n+2),Cycles.Chains.sign j * w n _
    rw [h]) _ _ v
  zero i v := Series.nil (F.sets i).d (fun _ => rfl) (G.level i) v
  step i j e k v := by
    rw [G.order _ _ e,Series.step]
    exact Series.diagonal (F.arrow i j e).f (fun _ _ _ h => funext fun _ => congrFun h _) _ _ _
  null i j e v := by rw [G.order _ _ e,Series.null]
abbrev grade := (F.split p).grade
abbrev H (k) := (F.grade p).H k
theorem part (k v i n) : (F.grade p).part k v i n = if n+G.level i=k then v i n else 0 := rfl
theorem preserve : ((full D).grade p).Preserves (F.grade p) (F.restrict p).total :=
  Partition.preserves _ _ _ (fun i k v =>
    (Series.diagonal ((F.restrict p).map i).f (fun _ _ _ h => funext fun _ => congrFun h _) _ k v).symm)
end Site
namespace Rings
variable (S : Rings K G) (E : S.Presentation)
theorem preserve : S.abs.grade.Preserves ((S.tame E).grade S.square) (S.integrate E).total :=
  Partition.preserves _ _ _ (fun i k v =>
    (Series.diagonal ((S.integrate E).map i).f (fun _ _ n h =>
      funext fun σ => congrArg (fun y => AlgebraicBundleCompare.read (E i) univ n y σ) h) (G.level i) k v).symm)
end Rings

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Restriction of Gauss–Manin to a fixed degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleGrowth
variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} {T : Coframe.Coordinates ℂ K (Fin n)}
    {A C : System} (F : Family T A C) (P : Grade A) (Q : Grade C)
structure Respects : Prop where
  projection : P.Preserves Q F.π
  exterior : ∀ k i v,F.ω i (P.part k v) = P.part (k+1) (F.ω i v)
  multiply : ∀ r,Q.Preserves Q (F.mul r)
namespace Respects
variable {F P Q} (h : Respects F P Q) (k : ℕ)
include h
theorem witness {v u} (e : F.O.Witness v u) : F.O.Witness (P.part k v) (fun i => P.part k (u i)) := by
  unfold Sequence.Witness;rw [P.succ,e];simp only [Sequence.sum_eq,map_sum,h.exterior]
theorem deriv (i x) : F.op i (Q.mark k x) = Q.mark k (F.op i x) := by
  obtain ⟨v,u,e,rfl⟩ := F.O.exists_witness x
  let t := h.witness k e
  have ex : Q.mark k (F.O.cls e) = F.O.cls t := congrArg C.cls (Subtype.ext (h.projection k v))
  rw [ex,F.O.apply,F.O.apply]
  exact congrArg C.cls (Subtype.ext (h.projection k (u i)).symm)
theorem algebra (r x) : F.action r (Q.mark k x) = Q.mark k (F.action r x) :=
  ((h.multiply r).commutes k x).symm
theorem stable : F.operators.Stable (Q.H k) := by
  rintro (i|i) x ⟨y,rfl⟩
  · exact ⟨_,(h.algebra k _ _).symm⟩
  exact ⟨_,(h.deriv k _ _).symm⟩
abbrev operators := F.operators.submodule (Q.H k) (h.stable k)
theorem regular (g : F.Regular) : AlgebraicBundleNode.Regular (h.operators k) :=
  embedding (f := (Q.H k).subtype) (fun i v => (F.operators.act_sub _ _ i v).symm)
    Subtype.val_injective g
end Respects

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Homogeneous Kähler connection classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
namespace Rings
variable (S : Rings K G) {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n)) (h : S.Sub T)
theorem respects : Respects (S.family T h) S.abs.grade S.grade where
  projection k v := by
    funext i
    let f := (π K (S.R i)).f
    exact (Series.diagonal (V := DeRham.Omega ℂ (S.R i)) (W := DeRham.Omega K (S.R i)) f (fun _ _ j e => congrArg (forget K (S.R i) j) e) (G.level i) k (v i)).symm
  exterior k j v := by
    funext i
    let f := ω (S.R i) T j
    let l := G.level i
    change G.sign i • f (Series.cut (V := DeRham.Omega ℂ (S.R i)) l k (v i)) = Series.cut (V := DeRham.Omega ℂ (S.R i)) l (k+1) (G.sign i • f (v i))
    rw [map_smul]
    exact congrArg (G.sign i • ·) (Series.up (V := DeRham.Omega ℂ (S.R i)) (W := DeRham.Omega ℂ (S.R i)) f (fun _ => rfl)
      (fun _ _ a e => congrArg (DeRham.wedge ℂ _ a) e) l k (v i))
  multiply b k v := by
    funext i
    let f := (S.localFamily T h i).rel b
    exact (Series.diagonal (V := DeRham.Omega K (S.R i)) (W := DeRham.Omega K (S.R i)) f (fun _ _ _ e => congrArg ((algebraMap K (S.R i) b) • ·) e) (G.level i) k (v i)).symm
end Rings

end SharpPeriods.AlgebraicBundleDiagram
