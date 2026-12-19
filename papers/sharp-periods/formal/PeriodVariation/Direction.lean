module

public import PeriodConnecting.Scalars
public import PeriodHartshorne.Reduction
public import PeriodFormalConnection.Cartan
public import PeriodConnecting.Wedge

@[expose] public section

/-! # Scalar functionals which descend to relative forms -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.Homotopy
open scoped Classical
namespace SharpPeriods.Variation

variable (K : Type) {A E : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing E]
    (p : A →+* E) (n : ℕ)

structure Functional where
  map : Omega K A n →+ E
  scale : ∀ a v, map (a • v) = p a * map v

theorem pair_raise (a b : A) (x : Omega K A n.pred) :
    wedge K a n (raise K b n x) = -wedge K b n (raise K a n x) := by
  cases n with
  | zero => simp [raise]
  | succ n => exact eq_neg_of_add_eq_zero_left (basic_pair a b x)

theorem first_word (v : Word A n) (i : Fin n) :
    ∃ x, symbol K v = raise K (v i) n x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have he : symbol K v = wedge K (v 0) n (symbol K (Fin.tail v)) := by
      rw [wedge_apply,Fin.cons_self_tail]
    cases i using Fin.cases with
    | zero => exact ⟨_,he⟩
    | succ i =>
      obtain ⟨x,hx⟩ := ih (Fin.tail v) i
      refine ⟨-raise K (v 0) n x,?_⟩
      rw [he,hx,pair_raise,map_neg]
      rfl

namespace Functional

variable {K n p} (F : Functional K p n) (L : Type) [CommRing L] [Algebra L A]

def Relative := ∀ a : L, ∀ x, F.map (raise K (algebraMap L A a) n x) = 0

theorem rules (h : F.Relative L) : letI := Module.compHom E p
    Rule L (fun v => F.map (symbol K v)) := by
  let _ := Module.compHom E p
  refine ⟨fun v i j he hij => ?_,fun v i a he => ?_,fun v i a b => ?_,fun v i a b => ?_⟩
  · rw [symbol_equal K _ he hij,map_zero]
  · obtain ⟨x,hx⟩ := first_word K n v i
    rw [hx,he,h]
  · rw [symbol_sum,map_add]
  rw [symbol_mul,map_add,F.scale,F.scale]
  rfl

def relative (h : F.Relative L) : Functional L p n :=
  letI := Module.compHom E p
  ⟨(F.rules L h).descend.toAddMonoidHom,(F.rules L h).descend.map_smul⟩

theorem on_symbol (h : F.Relative L) (v : Word A n) :
    (F.relative L h).map (symbol L v) = F.map (symbol K v) := by
  let _ := Module.compHom E p
  exact (F.rules L h).on_symbol v

variable {L} {u : K →+* L} (q : RelativeBase.Lift u A A) (hq : q.map = RingHom.id A)

include hq in
theorem factors (h : F.Relative L) (x : Omega K A n) : (F.relative L h).map (q.pull n x) = F.map x := by
  induction x using Homotopy.induction with
  | h a v =>
    rw [q.pull_smul,scale,scale,q.pull_symbol,on_symbol,hq]
    rfl
  | hadd x y hx hy => simp only [map_add,hx,hy]

variable {I : Ideal A} (hp : ∀ a ∈ I, p a = 0)

include hp in
theorem zero_of_power {v : Omega K A n} (hv : v ∈ Adic.power I _ 1) : F.map v = 0 := by
  refine Submodule.smul_induction_on hv (fun a ha w _ => ?_) (fun u v hu hv => ?_)
  · rw [scale,hp _ (by simpa using ha),zero_mul]
  rw [map_add,hu,hv,add_zero]

include hq hp in
theorem null (h : F.Relative L) (ha : I ≤ I.comap q.map) {x : Completed K I n}
    (hx : q.forward ha n x = 0) {v : Omega K A n} (hv : Adic.Lifts I 1 x v) : F.map v = 0 := by
  have he := q.lifts ha hv
  rw [hx] at he
  rw [← F.factors q hq h]
  exact (F.relative L h).zero_of_power hp he.null

end Functional
end SharpPeriods.Variation


end

/-! # Reading absolute forms when the tangent of the base has rank at most one -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.Homotopy
open scoped Classical
namespace SharpPeriods.Variation

variable {K A E : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing E]
    {n : ℕ} (S : Sample K A E (n+1)) (t : A)

def front : Functional K S.point n where
  map := S.read.comp (wedge K t n).toAddMonoidHom
  scale a x := by
    change S.read (wedge K t n (a • x)) = _
    rw [map_smul,Sample.read_scale]
    rfl

theorem front_apply (v : Omega K A n) : (front S t).map v = S.read (wedge K t n v) := rfl

theorem front_word (v : Word A n) :
    (front S t).map (symbol K v) = Matrix.detRowAlternating (Fin.cons (S.tangent t) (S.tangent ∘ v)) := by
  rw [front_apply,wedge_apply,Sample.read_symbol,Sample.det]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem front_scale {a : A} {c : E} (h : S.tangent a = c • S.tangent t) (x : Omega K A n) :
    (front S a).map x = c * (front S t).map x := by
  have hw (v : Word A n) : (front S a).map (symbol K v) = c * (front S t).map (symbol K v) := by
    rw [front_word,front_word,h]
    have he (w : Fin (n+1) → E) : (Fin.cons w (S.tangent ∘ v) : Fin (n+1) → Fin (n+1) → E) = update (Fin.cons (S.tangent t) (S.tangent ∘ v)) 0 w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [he,AlternatingMap.map_update_smul,← he,smul_eq_mul]
  induction x using Homotopy.induction with
  | h b v => rw [Functional.scale,Functional.scale,hw,mul_left_comm]
  | hadd x y hx hy => simp only [map_add,hx,hy,mul_add]

variable (F : Tangent K A A) (hp : F.point = AlgHom.id K A)

def residual : Functional K S.point (n+1) where
  map := S.read - (front S t).map.comp (F.interior (n+1))
  scale a v := by
    change S.read (a • v) - (front S t).map (F.interior (n+1) (a • v)) =
      S.point a * (S.read v - (front S t).map (F.interior (n+1) v))
    rw [Sample.read_scale,Tangent.interior_scale,hp,AlgHom.id_apply,Functional.scale,mul_sub]

variable (L : Type) [CommRing L] [Algebra L A]

def Direction := ∀ a : L, S.tangent (algebraMap L A a) = S.point (F.rate (algebraMap L A a)) • S.tangent t

variable {S t F L} (h : Direction S t F L)

include h in
theorem Direction.front : (Variation.front S t).Relative L := by
  intro a x
  rw [front_apply,pair_raise,map_neg,← front_apply,front_scale S t (h a),front_apply,raise_square,map_zero,mul_zero,neg_zero]

include h in
theorem Direction.residual : (Variation.residual S t F hp).Relative L := by
  intro a x
  change (Variation.residual S t F hp).map (wedge K (algebraMap L A a) n x) = 0
  let b := algebraMap L A a
  have he (v : Word A n) : (Variation.residual S t F hp).map (wedge K b n (symbol K v)) = 0 := by
    change (Variation.front S b).map (symbol K v) -
      (Variation.front S t).map (F.interior (n+1) (wedge K b n (symbol K v))) = 0
    rw [front_scale S t (h a),wedge_apply,Tangent.contract_word,hp,AlgHom.id_apply,pull_id]
    rw [map_sub,Functional.scale,h.front a,sub_zero,sub_self]
  induction x using Homotopy.induction with
  | h c w => rw [map_smul,Functional.scale,he,mul_zero]
  | hadd x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

end SharpPeriods.Variation


end

/-! # Testing completed forms in one base direction -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.Homotopy SharpPeriods.FormalConnection
open scoped Classical
namespace SharpPeriods.Variation

variable {K L A E : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing E]
    [CommRing L] [Algebra L A] {u : K →+* L} (q : RelativeBase.Lift u A A) (hq : q.map = RingHom.id A)
    {I : Ideal A} (ha : I ≤ I.comap q.map) {n : ℕ}

include hq in
theorem degree_zero (S : Sample K A E 0) (hs : S.Along I) (x : Completed K I 0)
    (hx : q.forward ha 0 x = 0) : S.evaluate hs x = 0 := by
  let T : Functional K S.point 0 := ⟨S.read,S.read_scale⟩
  have h : T.Relative L := by intro a w;rw [raise,LinearMap.zero_apply,map_zero]
  have he := Adic.lifts I 1 x
  rw [S.compute hs le_rfl he]
  exact T.null q hq hs h ha hx he

variable {S : Sample K A E (n+1)} {t : A} {F : Tangent K A A}
    (h : Direction S t F L) (hp : F.point = AlgHom.id K A) (hf : I ≤ I.comap F.point) (hs : S.Along I)

include h hq hp in
theorem Direction.evaluate (x : Completed K I (n+1)) (y : Completed K I n)
    (hx : q.forward ha (n+1) x = 0) (hy : q.forward ha n (F.complete hf (n+1) x) = q.forward ha n y) :
    S.evaluate hs x = S.evaluate hs (insertD K I t n y) := by
  let a := Adic.approx I 1 x
  let b := Adic.approx I 1 y
  have hv : Adic.Lifts I 1 x a := Adic.lifts I 1 x
  have hw : Adic.Lifts I 1 y b := Adic.lifts I 1 y
  have hi : S.read a - (Variation.front S t).map (F.interior (n+1) a) = 0 :=
    (Variation.residual S t F hp).null q hq hs (h.residual hp) ha hx hv
  let z : Completed K I n := F.complete hf (n+1) x
  let c : Omega K A n := F.interior (n+1) a
  have hz : q.forward ha n (z-y) = 0 := by rw [map_sub,hy,sub_self]
  have hc : Adic.Lifts I 1 z c := F.read hf hv
  have he := (Variation.front S t).null q hq hs h.front ha hz (hc.sub hw)
  rw [map_sub,sub_eq_zero] at he
  rw [S.compute hs le_rfl hv,S.compute hs le_rfl (insert_reads t hw)]
  exact (sub_eq_zero.mp hi).trans he

end SharpPeriods.Variation
