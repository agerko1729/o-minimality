module

public import PeriodCoframe.Diagram
public import PeriodSpread.Theorem

@[expose] public section

/-!
# Exactness and uniqueness modulo two base differentials
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Forgetting the differentials of base constants
-/

section Restrict

open Cartan
open scoped Classical

variable (K L R : Type) [Field K] [Field L] [CommRing R] [Algebra K L] [Algebra K R] [Algebra L R]
  [IsScalarTower K L R] (n : ℕ)

theorem projection_rule : DeRham.Rule K (DeRham.symbol L (A := R) (n := n)) where
  equal v _ _ := DeRham.symbol_equal L v
  base v i a h := DeRham.symbol_base L v i (algebraMap K L a) (h.trans (IsScalarTower.algebraMap_apply K L R a))
  sum := DeRham.symbol_sum L
  mul := DeRham.symbol_mul L

def project : DeRham.Omega K R n →ₗ[R] DeRham.Omega L R n := (projection_rule K L R n).descend

theorem project_symbol (v : DeRham.Word R n) : project K L R n (DeRham.symbol K v) = DeRham.symbol L v :=
  (projection_rule K L R n).on_symbol v

def reduce : Series K R →ₗ[R] Series L R where
  toFun w n := project K L R n (w n)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a w := funext fun n => (project K L R n).map_smul a (w n)

variable {K L R n} {H I : Type}

theorem vertical_raise (u : H⊕I → R) (w : Form (H⊕I) R) :
    vertical (raise u w) = raise (u ∘ Sum.inr) (vertical w) := by
  funext t
  induction t generalizing w with
  | nil => rfl
  | cons i v ih =>
    change vertical (ins (.inr i) (raise u w)) v = ins i (raise _ (vertical w)) v
    rw [lower,lower,map_sub,map_smul,Pi.sub_apply,Pi.sub_apply,ih,vertical_ins]
    rfl

theorem vertical_word (D : Frame (H⊕I) R) (v : DeRham.Word R n) : vertical (word D v) = word (rel D) v := by
  induction n with
  | zero => funext t; cases t <;> rfl
  | succ n ih => rw [word_succ,word_succ,vertical_raise,ih]; rfl

namespace Coordinates

variable (P : Coordinates K R (H⊕I)) (Q : Coordinates L R I) (h : rel P.frame = Q.frame)

include h in
theorem project_encode (z : DeRham.Omega K R n) :
    Q.encode n (project K L R n z) = vertical (P.encode n z) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,map_smul,project_symbol,encode_symbol,vertical_word,h]

include h in
theorem reduce_bundle (z : Series K R) : Q.bundle (reduce K L R z) = vertical (P.bundle z) := by
  funext t
  change Q.encode t.length (project K L R _ _) t = P.bundle z (t.map Sum.inr)
  rw [project_encode P Q h,P.bundle_at z _ (List.length_map ..)]
  rfl

end Coordinates

end Restrict

/-!
## The first filtration by base differentials
-/

section Base

open Cartan
open scoped Classical

variable {H I R : Type} [CommRing R]

theorem skew_raise (u : I → R) {w : Form I R} (h : Skew w) : Skew (raise u w) := by
  intro a v i j
  induction a generalizing w with
  | nil =>
    change ins j (ins i (raise u w)) v = -ins i (ins j (raise u w)) v
    simp only [lower,map_sub,map_smul,h.swap i j,map_neg,Pi.sub_apply,Pi.neg_apply]
    abel
  | cons t a ih =>
    change ins t (raise u w) (a ++ i::j::v) = -ins t (raise u w) (a ++ j::i::v)
    rw [lower,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,h a v i j,smul_neg,ih (h.ins t)]
    abel

def baseWedge (b : H) : Form (H⊕I) R →ₗ[R] Form (H⊕I) R := raise (fun i => if i = .inl b then 1 else 0)

theorem wedge_vertical (b : H) (w : Form (H⊕I) R) : vertical (baseWedge b w) = 0 := by
  rw [baseWedge,vertical_raise]
  have h : ((fun i => if i = .inl b then 1 else 0) ∘ Sum.inr : I → R) = 0 := by ext; simp
  rw [h,map_zero,LinearMap.zero_apply]

theorem wedge_first (a b : H) (w : Form (H⊕I) R) :
    first a (baseWedge b w) = if a = b then vertical w else 0 := by
  unfold first baseWedge
  rw [LinearMap.comp_apply,lower,map_sub,map_smul]
  change _ - vertical (baseWedge b (ins (.inl a) w)) = _
  rw [wedge_vertical,sub_zero]
  by_cases h : a=b <;> simp [h]

theorem no_base {w : Form (H⊕I) R} (h : Skew w) (hv : vertical w = 0) (hb : ∀ i : H, ins (.inl i) w = 0) :
    w = 0 := by
  funext t
  induction t generalizing w with
  | nil => exact congrFun hv []
  | cons j t ih =>
    cases j with
    | inl i => exact congrFun (hb i) t
    | inr i =>
      refine ih (h.ins (.inr i)) ?_ (fun b => ?_)
      · rw [vertical_ins,hv,map_zero]
      · rw [h.swap,hb,map_zero,neg_zero]

theorem skew_double {w : Form I R} (h : Skew w) (hu : IsUnit (2:R)) (i : I) : ins i (ins i w) = 0 :=
  funext fun t => h.repeated hu i (i::t) List.mem_cons_self

theorem finite_span (hu : IsUnit (2:R)) (s : Finset H)
    {w : Form (H⊕I) R} (h : Skew w) (hv : vertical w = 0) (hb : ∀ i : H, i ∉ s → ins (.inl i) w = 0) :
    ∃ f : H → Form (H⊕I) R, (∀ i, Skew (f i)) ∧ ∑ i ∈ s, baseWedge i (f i) = w := by
  induction s using Finset.induction generalizing w with
  | empty => exact ⟨0,fun _ => (forms _ _).zero_mem,(no_base h hv (fun i => hb i (by simp))).symm⟩
  | @insert a s ha ih =>
    let v := ins (.inl a) w
    let r := w - baseWedge a v
    have hr : Skew r := (forms (H⊕I) R).sub_mem (show w ∈ forms _ _ from h) (show baseWedge a v ∈ forms _ _ from skew_raise _ (h.ins _))
    have he : vertical r = 0 := by unfold r; rw [map_sub,hv,wedge_vertical,sub_zero]
    have hz (i : H) (hi : i ∉ s) : ins (.inl i) r = 0 := by
      unfold r baseWedge
      rw [map_sub,lower]
      by_cases g : i = a
      · subst i
        rw [ite_eq_left rfl,one_smul,show ins (.inl a) v = 0 from skew_double h hu _,map_zero,sub_zero,sub_self]
      · have hb' := hb i (by simp [g,hi])
        have e : ins (.inl i) v = 0 := by unfold v; rw [h.swap,hb',map_zero,neg_zero]
        simp [g,hb',e]
    obtain ⟨f,hf,hg⟩ := ih hr he hz
    refine ⟨Function.update f a v,fun i => ?_,?_⟩
    · by_cases e : i=a
      · subst i; rw [Function.update_self]; exact h.ins _
      · rw [Function.update_of_ne e]; exact hf i
    rw [Finset.sum_insert ha,Function.update_self]
    have heq : (∑ i ∈ s, baseWedge i (Function.update f a v i)) = r :=
      (Finset.sum_congr rfl (fun i hi => congrArg _ (Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ hi)) _ _))).trans hg
    rw [heq]
    exact add_sub_cancel _ _

end Base

/-!
## Relative and absolute complexes of a smooth chart diagram
-/

section Family

open Spread SharpPeriods.Lattice
open scoped Classical

variable {K L J H : Type} [Field K] [Field L] [Algebra K L] [Fintype J] [Fintype H] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]

omit [Fintype H] in
theorem Coordinates.raise_base {S I : Type} [CommRing S] [Algebra K S]
    (P : Coordinates K S (H⊕I)) (b : H) : raise (Cartan.grad P.frame (P.x (.inl b))) = baseWedge b := by
  unfold baseWedge
  congr 1
  funext i
  by_cases h : i = .inl b <;> simp [Cartan.grad,P.dual,h]

def Diagram.absolute (T : Diagram L B R) : Diagram K B R where
  map g := (T.map g).restrictScalars K
  comp h g := AlgHom.ext fun x => AlgHom.congr_fun (T.comp h g) x

def relativePart (w : Terms K R) : Terms L R := fun j => reduce K L (R j) (w j)

def dx (x : L) (w : Terms K R) : Terms K R := fun j => insert (algebraMap L (R j) x) (w j)

def algebraic (T : Family L B R) : Diagram L B R := ⟨T.map,T.comp⟩

def Ordinary (T : Family L B R) := ∀ j, (T.patch j).logarithmic = ∅

namespace Ordinary

variable {T : Family L B R} (o : Ordinary T) (Q : Coordinates K L H)

def model {D : Calculus L H} (h : Commuting D) : Model T.I (algebraic T) (T.absolute h).adapted.rel where
  coframe j := relative (T.patch j) (o j)
  frame _ := rfl
  ring _ := rfl

def absolute : Model (Cartan.total H T.I) ((algebraic T).absolute (K := K)) (T.data Q.commuting) where
  coframe j := Q.absolute (T.patch j) (o j)
  frame _ := rfl
  ring _ := rfl

theorem reduce (w : Terms K R) : (o.model Q.commuting).code (relativePart w) = Cartan.base ((o.absolute Q).code w) :=
  funext fun j => (Q.absolute (T.patch j) (o j)).reduce_bundle (relative (T.patch j) (o j)) rfl (w j)

theorem direction (b : H) (w : Terms K R) (j : J) :
    (o.absolute Q).code (dx (Q.x b) w) j = baseWedge b ((o.absolute Q).code w j) := by
  let P := Q.absolute (T.patch j) (o j)
  change P.bundle (insert (P.x (.inl b)) (w j)) = baseWedge b (P.bundle (w j))
  rw [P.bundle_insert,P.raise_base]

variable [CharZero L]

include o Q in
theorem natural (w : Terms K R) :
    relativePart ((algebraic T).absolute.delta w) = (algebraic T).delta (relativePart w) := by
  apply (o.model Q.commuting).injective
  rw [o.reduce,(o.absolute Q).delta,(o.model Q.commuting).delta,o.reduce]
  exact (T.absolute Q.commuting).adapted.base_diff _

include o Q in
theorem zero_dx (b : H) (w : Terms K R) : relativePart (L := L) (dx (Q.x b) w) = 0 := by
  apply (o.model Q.commuting).injective
  rw [o.reduce,map_zero]
  funext j
  exact (congrArg Cartan.vertical (o.direction Q b w j)).trans (wedge_vertical _ _)

variable [CharZero K]

include o Q in
theorem lifts (w : Terms L R) : ∃ z : Terms K R, relativePart z = w := by
  let U := o.model Q.commuting
  let V := o.absolute Q
  let x := Cartan.up (H := H) (U.code w)
  refine ⟨V.back x,U.injective ?_⟩
  rw [o.reduce Q,V.code_back (U.alternates w).up,Cartan.base_up]

end Ordinary

end Family

/-!
## Exactness and uniqueness modulo two base differentials
-/

section Split

open Spread SharpPeriods.Lattice
open scoped Classical

variable {K L J H : Type} [Field K] [Field L] [Algebra K L] [Fintype J] [Fintype H] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra L (R j)] [∀ j, IsScalarTower K L (R j)]

def wedge (p : H → L) (v : H → Terms K R) := ∑ b, dx (p b) (v b)

namespace Ordinary

variable {T : Family L B R} (o : Ordinary T) (Q : Coordinates K L H)

theorem code_wedge (v : H → Terms K R) (j : J) :
    (o.absolute Q).code (wedge Q.x v) j = ∑ b, baseWedge b ((o.absolute Q).code (v b) j) := by
  simp only [wedge,map_sum,Finset.sum_apply,o.direction]

theorem component (v : H → Terms K R) (b : H) :
    Cartan.one b ((o.absolute Q).code (wedge Q.x v)) = (o.model Q.commuting).code (relativePart (v b)) := by
  rw [o.reduce Q]
  funext j
  change Cartan.first b ((o.absolute Q).code (wedge Q.x v) j) = _
  rw [code_wedge,map_sum]
  simp only [wedge_first,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

variable [CharZero L]

include o in
theorem zero_wedge (v : H → Terms K R) : relativePart (L := L) (wedge Q.x v) = 0 := by
  apply (o.model Q.commuting).injective
  rw [o.reduce Q,map_zero]
  funext j
  change Cartan.vertical ((o.absolute Q).code (wedge Q.x v) j) = 0
  simp only [code_wedge,map_sum,wedge_vertical,Finset.sum_const_zero]

include o in
theorem unique {v u : H → Terms K R} (he : wedge Q.x v = wedge Q.x u) (b : H) :
    relativePart (L := L) (v b) = relativePart (u b) := by
  apply (o.model Q.commuting).injective
  rw [← o.component,← o.component,he]

variable [CharZero K]

include o in
theorem kernel (w : Terms K R) : relativePart (L := L) w = 0 ↔ ∃ v : H → Terms K R, wedge Q.x v = w := by
  constructor
  · intro h
    let U := o.absolute Q
    have he : Cartan.base (U.code w) = 0 := by rw [← o.reduce Q,h,map_zero]
    have hj (j : J) := finite_span (Cartan.unit_two K (R j)) Finset.univ (U.alternates w j)
      (congrFun he j) (fun i hi => (hi (Finset.mem_univ i)).elim)
    choose f hf hh using hj
    let F : H → Cartan.Cochains (Cartan.total H T.I) R := fun b j => f j b
    have hF (b : H) : U.code (U.back (F b)) = F b := U.code_back fun j => hf j b
    refine ⟨fun b => U.back (F b),U.injective (funext fun j => ?_)⟩
    rw [o.code_wedge Q]
    change (∑ b, baseWedge b (U.code (U.back (F b)) j)) = _
    simp only [hF]
    exact hh j
  · rintro ⟨v,rfl⟩; exact o.zero_wedge Q v

include o in
theorem decomposition (w : Terms K R) (h : (algebraic T).Closed (relativePart w)) :
    ∃ v : H → Terms K R, (algebraic T).absolute.delta w = wedge Q.x v := by
  obtain ⟨v,hv⟩ := (o.kernel Q _).mp ((o.natural Q w).trans h)
  exact ⟨v,hv.symm⟩

end Ordinary

end Split

end
end SharpPeriods.Coframe
