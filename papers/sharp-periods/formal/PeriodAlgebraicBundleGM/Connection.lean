module

public import PeriodAlgebraicBundleNode
public import PeriodAlgebraicBundleCurve.Excision
public import PeriodSpecializationImage

@[expose] public section

/-! # The first two base degrees of a differential complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
abbrev System := AlgebraicBundleLine.Complex ℂ 0
variable {n : ℕ} {A C : System}
abbrev V (n : ℕ) (A : System) := Fin n → A.E
def expand (ω : Fin n → Module.End ℂ A.E) : V n A →ₗ[ℂ] A.E where
  toFun u := ∑ i, ω i (u i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

/-- The projection to relative forms and insertion of the coordinate differentials.
Only the first two exterior degrees are needed to define the flat connection. -/
structure Sequence (n : ℕ) (A C : System) where
  π : Map A C
  ω : Fin n → Module.End ℂ A.E
  onto : Surjective π.f
  kill : ∀ i v, π.f (ω i v) = 0
  anti : ∀ i v, A.d (ω i v) = -ω i (A.d v)
  exact : ∀ v, π.f v = 0 → ∃ u, expand ω u = v
  first : ∀ u, expand ω u = 0 → ∀ i, π.f (u i) = 0
  second : ∀ u : Fin n → V n A, expand ω (fun i => expand ω (u i)) = 0 →
    ∀ i j, π.f (u i j) = π.f (u j i)

namespace Sequence
variable (P : Sequence n A C)
abbrev sum := expand P.ω
theorem sum_eq (u : V n A) : P.sum u = ∑ i, P.ω i (u i) := rfl
theorem null (u : V n A) : P.π.f (P.sum u) = 0 := by
  simp only [sum_eq,map_sum,P.kill,Finset.sum_const_zero]
theorem derivative (u : V n A) : A.d (P.sum u) = - P.sum (fun i => A.d (u i)) := by
  simp only [sum_eq,map_sum,P.anti,Finset.sum_neg_distrib]
theorem mono {u v : V n A} (e : P.sum u = P.sum v) (i) : P.π.f (u i) = P.π.f (v i) := by
  have h := P.first (u-v) ((map_sub P.sum u v).trans (sub_eq_zero.mpr e)) i
  exact sub_eq_zero.mp ((map_sub P.π.f _ _).symm.trans h)

variable {v : A.E} {u : V n A}
def Witness (v : A.E) (u : V n A) : Prop := A.d v = P.sum u
theorem basis (h : P.Witness v u) : C.d (P.π.f v) = 0 := by
  rw [Map.chain,h,P.null]
theorem derivatives (h : P.Witness v u) : P.sum (fun i => A.d (u i)) = 0 := by
  rw [← neg_eq_zero,← P.derivative,← h,A.square]
theorem slots (h : P.Witness v u) (i : Fin n) : C.d (P.π.f (u i)) = 0 := by
  rw [Map.chain]; exact P.first _ (P.derivatives h) i
def cls (h : P.Witness v u) := C.cls ⟨P.π.f v,P.basis h⟩
def next (h : P.Witness v u) (i : Fin n) := C.cls ⟨P.π.f (u i),P.slots h i⟩
theorem exists_witness (c : C.H) : ∃ (v : A.E) (u : V n A) (h : P.Witness v u), P.cls h = c := by
  obtain ⟨z,rfl⟩ := C.onto c
  obtain ⟨v,hv⟩ := P.onto z.val
  obtain ⟨u,hu⟩ := P.exact (A.d v) (by rw [← Map.chain,hv]; exact z.property)
  exact ⟨v,u,hu.symm,congrArg _ (Subtype.ext hv)⟩

theorem invariant (h : P.Witness v u) {v' u'} (k : P.Witness v' u') (e : P.cls h = P.cls k) (i) :
    P.next h i = P.next k i := by
  obtain ⟨b,hb⟩ := (C.equality _ _).mp e
  obtain ⟨a,rfl⟩ := P.onto b
  have hx : P.π.f (v-v'-A.d a) = 0 := by
    rw [map_sub,map_sub,← Map.chain,hb]
    exact sub_self _
  obtain ⟨t,ht⟩ := P.exact _ hx
  have he : P.sum (u-u') = P.sum (-(fun j => A.d (t j))) := by
    rw [map_sub,← h,← k,map_neg,← P.derivative,ht,map_sub,map_sub,A.square,sub_zero]
  have hh := P.mono he i
  simp only [Pi.sub_apply,Pi.neg_apply,map_sub,map_neg,← Map.chain] at hh
  exact (C.equality _ _).mpr ⟨-P.π.f (t i),(map_neg _ _).trans hh.symm⟩

def deriv (i : Fin n) (c : C.H) : C.H := P.next (P.exists_witness c).choose_spec.choose_spec.choose i
theorem evaluates (h : P.Witness v u) (i) : P.deriv i (P.cls h) = P.next h i :=
  P.invariant _ h (P.exists_witness (P.cls h)).choose_spec.choose_spec.choose_spec i
end Sequence

end SharpPeriods.AlgebraicBundleGM


end

/-! ## Flat Gauss–Manin operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
variable {n : ℕ} {A C : System}
namespace Sequence
variable (P : Sequence n A C) {v : A.E} {u : V n A}
def cycle (h : P.Witness v u) : C.Z := ⟨P.π.f v,P.basis h⟩
def slot (h : P.Witness v u) (i : Fin n) : C.Z := ⟨P.π.f (u i),P.slots h i⟩
theorem formula (h : P.Witness v u) (i) (x y : C.Z) (hx : P.π.f v = x.val) (hy : P.π.f (u i) = y.val) :
    P.deriv i (C.cls x) = C.cls y := by
  have a : P.cls h = C.cls x := congrArg _ (Subtype.ext hx)
  have b : P.next h i = C.cls y := congrArg _ (Subtype.ext hy)
  rw [← a,evaluates,b]

def op (i : Fin n) : Module.End ℂ C.H where
  toFun := P.deriv i
  map_add' x y := by
    obtain ⟨v,u,h,rfl⟩ := P.exists_witness x
    obtain ⟨v',u',h',rfl⟩ := P.exists_witness y
    have e : P.Witness (v+v') (u+u') := by unfold Witness;rw [map_add,map_add,h,h']
    rw [evaluates,evaluates]
    change P.deriv i (C.cls (P.cycle h) + C.cls (P.cycle h')) = C.cls (P.slot h i) + C.cls (P.slot h' i)
    rw [← map_add,← map_add]
    exact P.formula e i _ _ (map_add _ _ _) (map_add _ _ _)
  map_smul' a x := by
    obtain ⟨v,u,h,rfl⟩ := P.exists_witness x
    have e : P.Witness (a • v) (a • u) := by unfold Witness;rw [map_smul,map_smul,h]
    rw [evaluates]
    change P.deriv i (a • C.cls (P.cycle h)) = a • C.cls (P.slot h i)
    rw [← map_smul,← map_smul]
    exact P.formula e i _ _ (map_smul _ _ _) (map_smul _ _ _)

theorem apply (i) (h : P.Witness v u) : P.op i (P.cls h) = P.next h i := P.evaluates h i

theorem commute (i j) (x) : P.op i (P.op j x) = P.op j (P.op i x) := by
  obtain ⟨v,u,h,rfl⟩ := P.exists_witness x
  choose y hy using fun i => P.exact (A.d (u i)) ((P.π.chain _).symm.trans (P.slots h i))
  have he i : P.Witness (u i) (y i) := (hy i).symm
  have hh : P.sum (fun i => P.sum (y i)) = 0 := by
    exact (congrArg P.sum (funext hy)).trans (P.derivatives h)
  rw [P.apply j h,P.apply i h]
  change P.op i (P.cls (he j)) = P.op j (P.cls (he i))
  rw [P.apply,P.apply]
  exact congrArg _ (Subtype.ext (P.second y hh j i))

variable {A' C' : System} (Q : Sequence n A' C')
structure Commutes (f : Map A A') (g : Map C C') : Prop where
  projection : ∀ x, Q.π.f (f.f x) = g.f (P.π.f x)
  exterior : ∀ i x, Q.ω i (f.f x) = f.f (P.ω i x)

variable {P Q} {f : Map A A'} {g : Map C C'} (e : P.Commutes Q f g)
include e in
theorem Commutes.witness (h : P.Witness v u) : Q.Witness (f.f v) (fun i => f.f (u i)) := by
  unfold Witness
  rw [f.chain,h]
  simp only [sum_eq,map_sum,e.exterior]
include e in
theorem Commutes.natural (i : Fin n) (x : C.H) : Q.op i (g.h x) = g.h (P.op i x) := by
  obtain ⟨v,u,h,rfl⟩ := P.exists_witness x
  rw [P.apply i h]
  change Q.deriv i (g.h (C.cls (P.cycle h))) = g.h (C.cls (P.slot h i))
  rw [Map.cls,Map.cls]
  exact Q.formula (e.witness h) i _ _ (e.projection v) (e.projection _)
end Sequence

end SharpPeriods.AlgebraicBundleGM


end

/-! ## Leibniz rule over an affine coordinate ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
variable {n : ℕ} {A C : System}
variable {B : Type} [CommRing B] [Algebra ℂ B]
    (D : Coframe.Coordinates ℂ B (Fin n))
abbrev Act (B : Type) [CommRing B] [Algebra ℂ B] (C : System) := B →ₐ[ℂ] Module.End ℂ C.E
abbrev diff (i : Fin n) := (D.frame i).op

structure Family (A C : System) extends Sequence n A C where
  act : Act B A
  rel : Act B C
  project : ∀ b v, π.f (act b v) = rel b (π.f v)
  wedge : ∀ b i v, act b (ω i v) = ω i (act b v)
  product : ∀ b v, A.d (act b v) = expand ω (fun i => act (diff D i b) v) + act b (A.d v)

namespace Family
variable {D} (F : Family D A C)
abbrev O := F.toSequence
abbrev op := F.O.op

theorem chain (b : B) (v) : C.d (F.rel b v) = F.rel b (C.d v) := by
  obtain ⟨a,rfl⟩ := F.onto v
  rw [← F.project,Map.chain,F.product,map_add,F.O.null,zero_add,F.project,Map.chain]
def mul (b : B) : Map C C := ⟨F.rel b,F.chain b⟩

def action : B →ₐ[ℂ] Module.End ℂ C.H where
  toFun b := (F.mul b).h
  map_one' := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := C.onto x
    exact congrArg C.cls (Subtype.ext (DFunLike.congr_fun (map_one F.rel) v.val))
  map_mul' b t := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := C.onto x
    exact congrArg C.cls (Subtype.ext (DFunLike.congr_fun (map_mul F.rel b t) v.val))
  map_zero' := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := C.onto x
    have e : (F.mul 0).z v = 0 := Subtype.ext (DFunLike.congr_fun (map_zero F.rel) v.val)
    rw [Map.cls,e,map_zero];rfl
  map_add' b t := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := C.onto x
    have e : (F.mul (b+t)).z v = (F.mul b).z v + (F.mul t).z v :=
      Subtype.ext (DFunLike.congr_fun (map_add F.rel b t) v.val)
    rw [Map.cls,e,map_add];rfl
  commutes' c := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := C.onto x
    have e : (F.mul (algebraMap ℂ B c)).z v = c • v := Subtype.ext (DFunLike.congr_fun (F.rel.commutes c) v.val)
    rw [Map.cls,e,map_smul];rfl
abbrev module' : Module B C.H := Module.compHom _ F.action.toRingHom

theorem sum_act (b : B) (u : V n A) : F.act b (F.O.sum u) = F.O.sum (fun i => F.act b (u i)) := by
  simp only [Sequence.sum_eq,map_sum,F.wedge]
theorem leibniz (i : Fin n) (b : B) (c : C.H) :
    F.op i (F.action b c) = F.action (diff D i b) c + F.action b (F.op i c) := by
  obtain ⟨v,u,h,rfl⟩ := F.O.exists_witness c
  let t := fun j => F.act (diff D j b) v
  let s := fun j => F.act b (u j)
  have g : F.O.Witness (F.act b v) (t+s) := by
    unfold Sequence.Witness;rw [F.product,h,F.sum_act,map_add]
  rw [Sequence.apply]
  change F.O.deriv i ((F.mul b).h (C.cls (F.O.cycle h))) =
    (F.mul _).h (C.cls (F.O.cycle h)) + (F.mul b).h (C.cls (F.O.slot h i))
  rw [Map.cls,Map.cls,Map.cls,← map_add]
  apply F.O.formula g i _ _ (F.project b v)
  exact (map_add F.π.f _ _).trans (congrArg₂ (·+·) (F.project _ v) (F.project b _))

def operators : Weyl ℂ n C.H where
  x i := F.action (D.x i)
  d := F.op
  xx i j := (Commute.all (D.x i) (D.x j)).map F.action
  dd i j := LinearMap.ext (F.O.commute i j)
  dx i j := by
    by_cases e : i=j
    · rw [ite_eq_left e]
      apply LinearMap.ext;intro v
      change F.op i (F.action (D.x j) v) - F.action (D.x j) (F.op i v) = v
      rw [F.leibniz,add_sub_cancel_right,diff,D.dual,ite_eq_left e,map_one]; rfl
    rw [ite_eq_right e]
    apply LinearMap.ext;intro v
    change F.op i (F.action (D.x j) v) - F.action (D.x j) (F.op i v) = 0
    rw [F.leibniz,add_sub_cancel_right,diff,D.dual,ite_eq_right e,map_zero];rfl
end Family

end SharpPeriods.AlgebraicBundleGM


end

/-! ## Naturality of the Weyl action and exactness -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
variable {n : ℕ} {A C : System}
variable {B : Type} [CommRing B] [Algebra ℂ B]
    (D : Coframe.Coordinates ℂ B (Fin n))
namespace Family
variable {D} {A' C' : System} (F : Family D A C) (G : Family D A' C')
structure Relates (f : A.E →ₗ[ℂ] A'.E) (g : C.E →ₗ[ℂ] C'.E) (l : C.H →ₗ[ℂ] C'.H) : Prop where
  algebra : ∀ b v, G.rel b (g v) = g (F.rel b v)
  projection : ∀ v, G.π.f (f v) = g (F.π.f v)
  equation : ∀ v u, F.O.Witness v u → G.O.Witness (f v) (fun i => f (u i))
  value : ∀ (v : C.Z) (w : C'.Z), w.val = g v.val → C'.cls w = l (C.cls v)

variable {F G} {f : A.E →ₗ[ℂ] A'.E} {g : C.E →ₗ[ℂ] C'.E} {l : C.H →ₗ[ℂ] C'.H}
    (h : F.Relates G f g l)
namespace Relates
include h
theorem maps (b : B) (v : C.H) : G.action b (l v) = l (F.action b v) := by
  obtain ⟨x,u,hu,rfl⟩ := F.O.exists_witness v
  have ht := h.equation x u hu
  have hh : G.O.cls ht = l (F.O.cls hu) := h.value _ _ (h.projection x)
  rw [← hh]
  change (G.mul b).h (C'.cls (G.O.cycle ht)) = l ((F.mul b).h (C.cls (F.O.cycle hu)))
  rw [Map.cls,Map.cls]
  apply h.value
  exact (congrArg (G.rel b) (h.projection x)).trans (h.algebra b _)

theorem horizontal (i) (v : C.H) : G.op i (l v) = l (F.op i v) := by
  obtain ⟨x,u,hu,rfl⟩ := F.O.exists_witness v
  have ht := h.equation x u hu
  have hh : G.O.cls ht = l (F.O.cls hu) := h.value _ _ (h.projection x)
  rw [← hh,Sequence.apply,Sequence.apply]
  exact h.value _ _ (h.projection _)

theorem linear : AlgebraicBundlePush.Linear F.operators G.operators l := by
  rintro (i|i)
  · exact h.maps (D.x i)
  exact h.horizontal i
end Relates

variable (F G)
structure Compatible (p : Map A A') (q : Map C C') : Prop extends F.O.Commutes G.O p q where
  algebra : ∀ b v, G.act b (p.f v) = p.f (F.act b v)

variable {F G} {p : Map A A'} {q : Map C C'} (e : F.Compatible G p q)
include e in
theorem Compatible.rel (b) (v) : G.rel b (q.f v) = q.f (F.rel b v) := by
  obtain ⟨w,rfl⟩ := F.onto v
  rw [← e.projection,← G.project,e.algebra,e.projection,F.project]
include e in
theorem Compatible.relates : F.Relates G p.f q.f q.h where
  algebra := e.rel
  projection := e.projection
  equation _ _ := e.toCommutes.witness
  value _ _ eq := congrArg _ (Subtype.ext eq)

variable (F)
def Regular := AlgebraicBundleNode.Regular F.operators
end Family

variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [Module ℂ M] [Module ℂ N] [Module ℂ L] {P : Weyl ℂ n M} {Q : Weyl ℂ n N} {T : Weyl ℂ n L}
  {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] L}

theorem extension (p : AlgebraicBundlePush.Linear P Q f) (q : AlgebraicBundlePush.Linear Q T g)
    (e : f.range = g.ker) (h : Regular P) (k : Regular T) : Regular Q :=
  ⟨SpecializationImage.extension f g p q e.ge h.criterion k.criterion,
    AlgebraicBundlePush.extension p q e h.holonomic k.holonomic⟩

theorem embedding (p : AlgebraicBundlePush.Linear P Q f) (e : Injective f) (h : Regular Q) : Regular P :=
  ⟨SpecializationImage.submodule f p e h.criterion,AlgebraicBundlePush.injective p e h.holonomic⟩

end SharpPeriods.AlgebraicBundleGM


end

/-! ## Exterior leading terms detected by contraction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
variable {n : ℕ} {A C : System}
variable (p : Map A C) (w : Fin n → Module.End ℂ A.E)
structure Contractions where
  ins : Fin n → Module.End ℂ A.E
  kill : ∀ i v, p.f (w i v) = 0
  contraction : ∀ i j v, ins i (w j v) = (if i=j then v else 0) - w j (ins i v)

namespace Contractions
variable {p w} (T : Contractions p w)
theorem evaluate (i) (u : V n A) : T.ins i (expand w u) = u i - expand w (fun j => T.ins i (u j)) := by
  change T.ins i (∑ j, w j (u j)) = u i - ∑ j, w j (T.ins i (u j))
  simp [map_sum,T.contraction,Finset.sum_sub_distrib]
include T in
theorem null (u : V n A) : p.f (expand w u) = 0 := by
  change p.f (∑ j,w j (u j)) = 0
  simp only [map_sum,T.kill,Finset.sum_const_zero]
theorem spot (i) (u) : p.f (T.ins i (expand w u)) = p.f (u i) := by
  rw [T.evaluate,map_sub,T.null,sub_zero]
include T in
theorem first (u : V n A) (h : expand w u = 0) (i) : p.f (u i) = 0 := by
  rw [← T.spot,h,map_zero,map_zero]
include T in
theorem second (u : Fin n → V n A) (h : expand w (fun i => expand w (u i)) = 0) (i j) :
    p.f (u i j) = p.f (u j i) := by
  have e := T.evaluate i (fun b => expand w (u b))
  rw [h,map_zero] at e
  have ht := congrArg (fun v => p.f (T.ins j v)) (sub_eq_zero.mp e.symm)
  simpa only [T.spot] using ht
end Contractions

end SharpPeriods.AlgebraicBundleGM
