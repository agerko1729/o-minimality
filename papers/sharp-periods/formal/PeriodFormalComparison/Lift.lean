module

public import PeriodCoframe.Filtration

@[expose] public section

/-!
# The first component of the lifted exterior derivative
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Exterior pullback along a tuple of cross-derivatives
-/

section Grads

open Cartan Spread SharpPeriods.Coframe
open scoped Classical

variable {K A R : Type} [Field K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  (f : A →ₐ[K] R) (I : Type)

structure Tangents where
  tangent : I → Cross f.toRingHom
  base : ∀ i c, (tangent i).op (algebraMap K A c) = 0

namespace Tangents

variable {f I} (P : Tangents f I) {n : ℕ}

def coord (a : A) := fun i => (P.tangent i).op a

theorem lin (a b : A) : P.coord (a+b) = P.coord a + P.coord b := funext fun i => map_add (P.tangent i).op _ _

theorem product (a b : A) : P.coord (a*b) = f a • P.coord b + f b • P.coord a := by
  funext i
  change (P.tangent i).op (a*b) = f a * (P.tangent i).op b + f b * (P.tangent i).op a
  rw [(P.tangent i).product,mul_comm (f b),add_comm]
  rfl

def word (v : DeRham.Word A n) : Form I R := stack n (P.coord ∘ v)

theorem word_cons (a : A) (v : DeRham.Word A n) :
    P.word (Fin.cons a v) = raise (P.coord a) (P.word v) := rfl

theorem word_form (v : DeRham.Word A n) : P.word v ∈ Proper.forms I R n := by
  induction n with
  | zero => exact unit_form
  | succ n ih =>
    have he := ih (Fin.tail v)
    change raise (P.coord (v 0)) (P.word (Fin.tail v)) ∈ _
    exact ⟨skew_raise _ he.1,fun t ht => lower_only _ _ _ (fun u hu => he.2 _ (by omega))⟩

theorem rule : letI := Module.compHom (Form I R) f.toRingHom
    DeRham.Rule K (P.word (n := n)) := by
  let _ := Module.compHom (Form I R) f.toRingHom
  refine ⟨fun v i j he hi => stack_equal _ i j (congrArg P.coord he) hi,fun v i c he => ?_,?_,?_⟩
  · exact stack_zero _ i (by change P.coord (v i) = 0; rw [he]; exact funext fun j => P.base j c)
  · intro v i a b
    simp only [word,Function.comp_update,lin,stack_add]
  · intro v i a b
    simp only [word,Function.comp_update,product,stack_add,stack_smul]
    rfl

def apply (n : ℕ) : DeRham.Omega K A n →+ Form I R :=
  letI := Module.compHom (Form I R) f.toRingHom
  P.rule.descend.toAddMonoidHom

theorem symbol (v : DeRham.Word A n) : P.apply n (DeRham.symbol K v) = P.word v := by
  let _ := Module.compHom (Form I R) f.toRingHom
  exact P.rule.on_symbol v

theorem scale (a : A) (x : DeRham.Omega K A n) : P.apply n (a • x) = f a • P.apply n x := by
  let _ := Module.compHom (Form I R) f.toRingHom
  exact P.rule.descend.map_smul a x

theorem wedge (a : A) (x : DeRham.Omega K A n) :
    P.apply (n+1) (DeRham.wedge K a n x) = raise (P.coord a) (P.apply n x) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K x
  simp only [DeRham.project_sum,map_sum,map_smul,scale,symbol,DeRham.wedge_apply,word_cons]

theorem form (x : DeRham.Omega K A n) : P.apply n x ∈ Proper.forms I R n := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K x
  simp only [DeRham.project_sum,map_sum,scale,symbol]
  exact Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ (P.word_form v))

end Tangents

end Grads

/-!
## Compatibility of tangent pullbacks with restrictions
-/

section Natural

open Cartan SharpPeriods.Coframe
open scoped Classical

variable {I J R S : Type} [Fintype I] [CommRing R] [CommRing S] (M : Cartan.Map I J R S)

def rotate (u : I → R) := fun j => ∑ i, M.matrix j i * M.ring (u i)

theorem rotate_raise (u : I → R) (w : Form I R) :
    M.pull (raise u w) = raise (rotate M u) (M.pull w) := by
  funext v
  induction v generalizing w with
  | nil => exact map_zero M.ring
  | cons j v ih =>
    change ins j (M.pull (raise u w)) v = ins j (raise _ (M.pull w)) v
    simp only [Map.ins_pull,lower,map_sub,Map.pull_smul,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,ih,
      smul_eq_mul,mul_sub,Finset.sum_sub_distrib,rotate,Finset.sum_mul,mul_assoc]

namespace Tangents

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra K R] [Algebra K S]
  {f : A →ₐ[K] R} {g : B →ₐ[K] S} (P : Tangents f I) (Q : Tangents g J) (p : A →ₐ[K] B)
  (he : ∀ a, M.ring (f a) = g (p a))
  (hu : ∀ a, rotate M (P.coord a) = Q.coord (p a)) {n : ℕ}

include hu in
theorem natural_word (v : DeRham.Word A n) : M.pull (P.word v) = Q.word (p ∘ v) := by
  induction n with
  | zero => exact Coordinates.pull_unit M
  | succ n ih =>
    rw [← Fin.cons_self_tail v,word_cons,DeRham.map_cons,word_cons,rotate_raise,ih,hu]

include he hu in
theorem natural (x : DeRham.Omega K A n) :
    M.pull (P.apply n x) = Q.apply n (DeRham.pull p n x) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K x
  simp only [DeRham.project_sum,map_sum,DeRham.pull_smul,DeRham.pull_symbol,scale,symbol,Map.pull_smul,
    he,natural_word M P Q p hu]

end Tangents

end Natural

/-!
## Absolute lifts corrected by the ambient vector field
-/

section Lift

open Cartan Spread SharpPeriods.Coframe
open scoped Classical

variable {H I A R K : Type} [Field K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  (f : A →ₐ[K] R) (T : Frame H A) (D : Frame (H⊕I) R)

structure Above : Prop where
  commute : Cartan.commute D
  base : ∀ i a, (D (.inr i)).op (algebraMap K R a) = 0
  lift : ∀ i a, (D (.inl i)).op (algebraMap K R a) = f ((T i).op (algebraMap K A a))

def via (i : H) : Cross f.toRingHom where
  op := f.toRingHom.toAddMonoidHom.comp (T i).op
  product a b := by change f ((T i).op (a*b)) = _; rw [(T i).product,map_add,map_mul,map_mul]; rfl

namespace Above

variable {f T D} (h : Above f T D)

def liftForm : Tangents f (H⊕I) where
  tangent := Sum.elim (fun b => (Cross.fromTarget f.toRingHom (D (.inl b))).diff (via f T b))
    (fun i => Cross.fromTarget f.toRingHom (D (.inr i)))
  base i a := by
    cases i with
    | inr j => change (D (.inr j)).op (f _) = 0; rw [f.commutes,h.base]
    | inl j => change (D (.inl j)).op (f _) - f ((T j).op _) = 0; rw [f.commutes,h.lift,sub_self]

theorem hor (i : H) (a : A) : h.liftForm.coord a (.inl i) = (D (.inl i)).op (f a) - f ((T i).op a) := rfl

theorem vert (i : I) (a : A) : h.liftForm.coord a (.inr i) = (D (.inr i)).op (f a) := rfl

theorem grad (a : A) : h.liftForm.coord a ∘ Sum.inr = Cartan.grad (rel D) (f a) := rfl

theorem vertical_word {n : ℕ} (v : DeRham.Word A n) : vertical (h.liftForm.word v) = word (rel D) (f ∘ v) := by
  induction n with
  | zero => funext t; cases t <;> rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail v,Tangents.word_cons,DeRham.map_cons,word_cons,vertical_raise,ih,h.grad]

theorem vertical {n : ℕ} (P : Coordinates K R I) (hp : P.frame = rel D) (x : DeRham.Omega K A n) :
    Cartan.vertical (h.liftForm.apply n x) = P.encode n (DeRham.pull f n x) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K x
  simp only [DeRham.project_sum,map_sum,Tangents.scale,Tangents.symbol,map_smul,DeRham.pull_smul,DeRham.pull_symbol,
    Coordinates.encode_symbol,hp,h.vertical_word]

theorem first_raise (a : A) (w : Form (H⊕I) R) (b : H) :
    first b (raise (h.liftForm.coord a) w) =
    ((D (.inl b)).op (f a) - f ((T b).op a)) • Cartan.vertical w - raise (Cartan.grad (rel D) (f a)) (first b w) := by
  simp only [first,LinearMap.comp_apply,lower,map_sub,map_smul,vertical_raise,h.hor,h.grad]

end Above

end Lift

/-!
## Transition matrices for absolute lifts of relative forms
-/

section Compatible

open Cartan
open scoped Classical

namespace Above

variable {H I J A B R S K : Type} [Fintype H] [Fintype I] [Field K] [CommRing A] [CommRing B]
  [CommRing R] [CommRing S] [Algebra K A] [Algebra K B] [Algebra K R] [Algebra K S]
  {f : A →ₐ[K] R} {g : B →ₐ[K] S} {T : Frame H A} {U : Frame H B}
  {D : Frame (H⊕I) R} {E : Frame (H⊕J) S} (h : Above f T D) (k : Above g U E)
  (M : Cartan.Map (H⊕I) (H⊕J) R S) (p : A →ₐ[K] B)
  (he : ∀ a, M.ring (f a) = g (p a)) (hd : ∀ i a, (U i).op (p a) = p ((T i).op a))
  (ha : M.Adapted) (hc : M.Closed D E)

include he hd ha hc in
theorem rotate (a : A) : FormalComparison.rotate M (h.liftForm.coord a) = k.liftForm.coord (p a) := by
  funext j
  have hz := hc.chain j (f a)
  rw [he,Fintype.sum_sum_type] at hz
  unfold FormalComparison.rotate
  rw [Fintype.sum_sum_type]
  simp only [hor,vert,map_sub,mul_sub,Finset.sum_sub_distrib,he]
  cases j with
  | inl b =>
    simp only [hor,hd]
    rw [hz]
    simp [ha.one]; abel
  | inr b =>
    rw [vert,hz]
    simp [ha.zero]

include he hd ha hc in
theorem natural {n : ℕ} (x : DeRham.Omega K A n) :
    M.pull (h.liftForm.apply n x) = k.liftForm.apply n (DeRham.pull p n x) :=
  Tangents.natural M _ _ p he (h.rotate k M p he hd ha hc) x

end Above

end Compatible

/-!
## Commuting the differential and Lie derivative with insertion
-/

section Wedge

open Cartan SharpPeriods.Coframe SharpPeriods.Lattice

variable {I R : Type} [CommRing R] (D : Frame I R)

theorem leibniz (a : R) (w : Form I R) :
    exterior D (a • w) = raise (grad D a) w + a • exterior D w := exterior_smul _ _ _

theorem raise_grad (a : R) (w : Form I R) :
    raise (grad D a) w = exterior D (a • w) - a • exterior D w := by rw [leibniz,add_sub_cancel_right]

theorem d_raise (h : commute D) (a : R) (w : Form I R) :
    exterior D (raise (grad D a) w) = -raise (grad D a) (exterior D w) := by
  rw [raise_grad,map_sub,Cartan.square h,leibniz,Cartan.square h,smul_zero,add_zero,zero_sub]

theorem act_raise (P : RingDerivative R) (h : ∀ i, Function.Commute P.op (D i).op) (a : R) (w : Form I R) :
    act P (raise (grad D a) w) = raise (grad D (P.op a)) w + raise (grad D a) (act P w) := by
  simp only [raise_grad,map_sub,acts_exterior _ h,act_smul,map_add]
  abel

theorem grad_sub (a b : R) : grad D (a-b) = grad D a - grad D b := funext fun i => map_sub (D i).op _ _

namespace Above

variable {H A K : Type} [Field K] [CommRing A] [Algebra K A] [Algebra K R]
  {f : A →ₐ[K] R} {T : Frame H A} {F : Frame (H⊕I) R} (h : Above f T F)

theorem first_word (b : H) (a : A) (w : Form (H⊕I) R) (hw : exterior (rel F) (Cartan.vertical w) = 0) :
    first b (exterior F (raise (h.liftForm.coord a) w)) =
      raise (Cartan.grad (rel F) (f ((T b).op a))) (Cartan.vertical w) +
        raise (Cartan.grad (rel F) (f a)) (first b (exterior F w)) := by
  have hc : Cartan.commute (rel F) := fun i j => h.commute (.inr i) (.inr j)
  have hb : ∀ i, Function.Commute (F (.inl b)).op ((rel F) i).op := fun i => h.commute (.inl b) (.inr i)
  rw [first_exterior,vertical_raise,h.grad,h.first_raise,act_raise _ _ hb,map_sub,leibniz,hw,smul_zero,add_zero,
    d_raise _ hc,sub_neg_eq_add,grad_sub,map_sub,LinearMap.sub_apply,first_exterior,map_sub]
  abel

theorem first_scale (b : H) (a : A) (w : Form (H⊕I) R) :
    first b (exterior F (f a • w)) = f ((T b).op a) • Cartan.vertical w + f a • first b (exterior F w) +
      first b (raise (h.liftForm.coord a) w) := by
  rw [first_exterior,map_smul (first b),map_smul Cartan.vertical,act_smul,leibniz,first_exterior,smul_sub,h.first_raise,sub_smul]
  abel

end Above

end Wedge

/-!
## The first component of the lifted exterior derivative
-/

section Lie

open Cartan SharpPeriods.Coframe

namespace Above

variable {H I A R K : Type} [Field K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  {f : A →ₐ[K] R} {T : Frame H A} {F : Frame (H⊕I) R} (h : Above f T F) (b : H)
  (L : ∀ n, DeRham.Omega K A n →+ DeRham.Omega K A n)

structure Lie : Prop where
  unit : ∀ v, L 0 (DeRham.symbol K v) = 0
  scale : ∀ n a x, L n (a • x) = (T b).op a • x + a • L n x
  cons : ∀ n a v, L (n+1) (DeRham.symbol K (Fin.cons a v)) =
    DeRham.wedge K ((T b).op a) n (DeRham.symbol K v) + DeRham.wedge K a n (L n (DeRham.symbol K v))

variable {L} (l : Lie (T := T) b L) {n : ℕ}

include l in
theorem lie_symbol (v : DeRham.Word A n) :
    first b (exterior F (h.liftForm.word v)) = Cartan.vertical (h.liftForm.apply n (L n (DeRham.symbol K v))) := by
  induction n with
  | zero =>
    change first b (exterior F unit) = _
    rw [unit_closed,map_zero,l.unit,map_zero,map_zero]
  | succ n ih =>
    have he : exterior (rel F) (Cartan.vertical (h.liftForm.word (Fin.tail v))) = 0 := by
      rw [h.vertical_word]; exact (word_form _ (fun i j => h.commute (.inr i) (.inr j)) _).2
    rw [← Fin.cons_self_tail v,Tangents.word_cons,h.first_word _ _ _ he,ih,l.cons]
    simp only [map_add,Tangents.wedge,Tangents.symbol,vertical_raise,h.grad]

include l in
theorem lie (z : DeRham.Omega K A n) :
    first b (exterior F (h.liftForm.apply n z)) =
      Cartan.vertical (h.liftForm.apply n (L n z)) + first b (h.liftForm.apply (n+1) (DeRham.d K A n z)) := by
  obtain ⟨w,rfl⟩ := DeRham.symbol_surj K z
  simp only [DeRham.project_sum,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Tangents.scale,Tangents.symbol,h.first_scale,h.lie_symbol b l,l.scale]
  simp only [map_add,Tangents.scale,Tangents.symbol,map_smul,DeRham.d_term,Tangents.word_cons]

end Above

end Lie

end
end SharpPeriods.FormalComparison
