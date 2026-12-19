module

public import PeriodConnecting.Scalars
public import PeriodFormalConnection.Cartan

@[expose] public section

/-! # Contraction of an absolute differential of a base function -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.Homotopy
open scoped Classical
namespace SharpPeriods.FormalConnection

variable (K : Type) {A : Type} [CommRing K] [CommRing A] [Algebra K A] (I : Ideal A) (a : A) (n : ℕ)

theorem wedge_respects : Adic.Respects I I 0 (wedge K a n).toAddMonoidHom := Adic.linear I (wedge K a n)

def insertD : Completed K I n →+ Completed K I (n+1) := (wedge_respects K I a n).extend

variable {K I n}

theorem insert_reads {r : ℕ} {x : Completed K I n} {v : Omega K A n} (h : Adic.Lifts I r x v) :
    Adic.Lifts I r (insertD K I a n x) (wedge K a n v) := (wedge_respects K I a n).lifting h

variable {L B : Type} [CommRing L] [CommRing B] [Algebra L B] {u : K →+* L}
    (q : RelativeBase.Lift u A B) (F : Tangent K A A) {J : Ideal B}
    (hq : I ≤ J.comap q.map) (hf : I ≤ I.comap F.point) (hp : F.point = AlgHom.id K A)
    (c : L) (he : q.map a = algebraMap L B c)

include he in
theorem project_wedge (v : Omega K A n) : q.pull (n+1) (wedge K a n v) = 0 := by
  rw [q.wedge_map,he,wedge_base,LinearMap.zero_apply]

include he in
theorem project_raise (v : Omega K A n.pred) : q.pull n (raise K a n v) = 0 := by
  cases n with
  | zero => simp [raise]
  | succ n => exact project_wedge _ q _ he _

include he hp in
theorem project_contract (v : Omega K A n) :
    q.pull n (F.interior (n+1) (wedge K a n v)) = q.map (F.rate a) • q.pull n v := by
  induction v using Homotopy.induction with
  | h b w =>
    rw [map_smul,wedge_apply,F.interior_scale,F.contract_word,hp,AlgHom.id_apply,AlgHom.id_apply,pull_id]
    change q.pull n (b • (F.rate a • symbol K w - raise K a n (F.interior n (symbol K w)))) = _
    rw [q.pull_smul,map_sub,q.pull_smul,project_raise _ q _ he,sub_zero,q.pull_smul,smul_comm]
  | hadd x y hx hy => simp only [map_add,hx,hy,smul_add]

include he in
theorem projection (x : Completed K I n) : q.forward hq (n+1) (insertD K I a n x) = 0 := by
  refine Adic.ext (fun r => ⟨0,?_,Adic.zero _ _⟩)
  have hm := q.lifts hq (insert_reads a (Adic.lifts I r x))
  rwa [project_wedge _ q _ he] at hm

include he hp in
theorem contraction (x : Completed K I n) :
    q.forward hq n (F.complete hf (n+1) (insertD K I a n x)) = q.map (F.rate a) • q.forward hq n x := by
  refine Adic.ext (fun r => ?_)
  have hm := Adic.lifts I r x
  refine ⟨_,q.lifts hq (F.read hf (insert_reads a hm)),?_⟩
  rw [project_contract _ q F hp _ he]
  exact (q.lifts hq hm).smul _

end SharpPeriods.FormalConnection
