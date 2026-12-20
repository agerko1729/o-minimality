module

public import PeriodRationalSections.Analytic

@[expose] public section

/-!
# Expressing the interpolation coefficients by their universal property
-/

namespace SharpPeriods.RationalSections

open Set Function Filter RationalEtale RationalFunctions

set_option autoImplicit false

noncomputable section

/-!
## Polynomial tests and finite coordinate quantifiers
-/

section rPred

open scoped Classical
open SharpLN.LN
open Boxes (Leaves initial suffix initial_append suffix_append)
open Volumes (Copy)
open Stokes.Description (Tuple Described)
open AffineRings (CPoly decode encode)
open CurveComparison (plane number)
open Converse (Def)
variable {n m k : ℕ}

abbrev D (P : RealSpace k → Prop) := Def Leaves {x | P x}
namespace D
variable {P Q : RealSpace k → Prop}
theorem iff' (h : D P) (he : ∀ x, P x ↔ Q x) : D Q :=
  (funext (fun x => propext (he x))) ▸ h
theorem signs (h : Described P) : D P := Def.signs Leaves h.choose_spec
theorem both (h : D P) (g : D Q) : D (fun x => P x ∧ Q x) := h.inter g
theorem imp (h : D P) (g : D Q) : D (fun x => P x → Q x) := Def.implies h g
theorem neg (h : D P) : D (fun x => ¬P x) := h.compl
theorem pull {f : RealSpace n → RealSpace k} (h : D P) (hf : Tuple f) : D (fun x => P (f x)) :=
  Sphere.preimage h hf
theorem ex {p : RealSpace n → RealSpace m → Prop}
    (h : D (fun z : RealSpace (n+m) => p (initial z) (suffix z))) : D (fun x => ∃ y, p x y) := by
  have hv := Def.exists_append h
  simpa only [D,mem_ofPred_eq,initial_append,suffix_append] using hv

theorem forall' {p : RealSpace n → RealSpace m → Prop}
    (h : D (fun z : RealSpace (n+m) => p (initial z) (suffix z))) : D (fun x => ∀ y, p x y) := by
  simpa only [not_exists,not_not] using (ex (p := fun x y => ¬p x y) h.neg).neg

theorem complex {p : RealSpace n → V m → Prop}
    (h : D (fun z : RealSpace (n+(m+m)) => p (initial z) (decode (suffix z)))) :
    D (fun x => ∃ y, p x y) := by
  refine (ex (p := fun x y => p x (decode y)) h).iff' (fun x => ⟨fun ⟨y,hy⟩ => ⟨_,hy⟩,?_⟩)
  rintro ⟨y,hy⟩; exact ⟨encode y,by rwa [AffineRings.decode_encode]⟩
end D

theorem cnumber : CPoly number := CPoly.coord (0 : Fin 1)

theorem cplane {f : RealSpace k → ℂ} (hf : CPoly f) : Tuple (plane ∘ f) :=
  tuple (n := 1) (g := fun x _ => f x) (fun _ => hf)

theorem csummand {I : Type} {f : I → RealSpace k → ℂ} (hf : ∀ i, CPoly (f i)) (s : Finset I) :
    CPoly (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa using CPoly.const (m := k) 0
  | insert i s he ih => simpa only [Finset.sum_insert he] using (hf i).add ih

theorem ceval {u : RealSpace k → V n} (h : ∀ i, CPoly (fun z => u z i)) (p : Poly n) :
    CPoly (fun x => MvPolynomial.eval (u x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using CPoly.const (m := k) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (h j)

end rPred

/-!
## Expressing the interpolation coefficients by their universal property
-/

section rDef

open scoped Classical
open SharpLN.LN
open Boxes (Leaves initial suffix initial_append suffix_append)
open Volumes (Copy)
open Stokes.Description (Tuple Described)
open AffineRings (Affine CPoly decode encode)
open CurveComparison (plane number)
open Converse (Def)
variable {n k : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (E : Affine R) (f : Pt R → ℂ) {t : Fin n → R} (T : Table t)

def Graph : Set (RealSpace (2+E.dim)) := {w | ∃ x, E.store x = suffix w ∧ f x = number (initial w)}
abbrev Defined := Def Leaves (Graph E f)

variable {E f}
theorem Defined.represents (hf : Defined E f) {u : RealSpace k → V n} {v : RealSpace k → V T.m}
    (hu : ∀ i, CPoly (fun x => u x i)) (hv : ∀ i, CPoly (fun x => v x i)) :
    D (fun y => ∀ x, coords t x = u y → T.expansion (v y) x = f x) := by
  let test (y : RealSpace k) (w : RealSpace (2+E.dim)) := w ∈ Graph E f →
    (∀ i, E.value (t i) (suffix w) = u y i) → (∑ j, v y j * E.value (T.b j) (suffix w)) = number (initial w)
  have h : D (fun z : RealSpace (k+(2+E.dim)) => test (initial z) (suffix z)) := by
    let l := Copy.left k (2+E.dim)
    let r := Copy.right k (2+E.dim)
    let a := (Copy.right 2 E.dim).comp r
    let b := (Copy.left 2 E.dim).comp r
    have hx := D.signs (Described.all (fun i => ((E.polynomial (t i)).copy a).eqv ((hu i).copy l)))
    have he := D.signs ((csummand (fun j => ((hv j).copy l).mul ((E.polynomial (T.b j)).copy a))
      Finset.univ).eqv (cnumber.copy b))
    exact D.imp (Def.copy hf r) (hx.imp he)
  refine (D.forall' (p := test) h).iff' fun y => ⟨?_,?_⟩
  · intro h x hx
    let w := Fin.append (plane (f x)) (E.store x)
    have hg : w ∈ Graph E f := ⟨x,by simp [w],by simp [w]⟩
    have he : ∀ i, E.value (t i) (suffix w) = u y i := fun i => by
      rw [show suffix w = E.store x from suffix_append ..,E.value_store]
      exact congrFun hx i
    simpa only [w,initial_append,suffix_append,E.value_store,CurveComparison.number_plane,Table.expansion] using h w hg he
  rintro h w ⟨x,hx,he⟩ hs
  simp only [← hx,E.value_store] at hs ⊢
  exact (h x (funext hs)).trans he

theorem Defined.coeff (hf : Defined E f) (i : Fin T.m) :
    Def Leaves (RationalFunctions.Graph (principal T.H) (fun y => T.coeff f y i)) := by
  let y : RealSpace (2+(n+n)) → V n := fun w => decode (suffix w)
  let a : RealSpace (2+(n+n)) → ℂ := fun w => number (initial w)
  have hy (j) : CPoly (fun w => y w j) := (CPoly.coord j).copy (Copy.right 2 (n+n))
  have ha : CPoly a := cnumber.copy (Copy.left 2 (n+n))
  let p := fun w (v : V T.m) => a w = v i ∧ ∀ x, coords t x = y w → T.expansion v x = f x
  have h : D (fun w => ∃ v, p w v) := by
    apply D.complex
    let l := Copy.left (2+(n+n)) (T.m+T.m)
    let r := Copy.right (2+(n+n)) (T.m+T.m)
    exact (D.signs ((ha.copy l).eqv ((CPoly.coord i).copy r))).both
      (hf.represents T (fun j => (hy j).copy l) (fun j => (CPoly.coord j).copy r))
  have hH := D.signs ((ceval hy T.H).eqv (CPoly.const 0)).neg
  refine (hH.both h).iff' fun w => and_congr_right fun hw => ?_
  constructor
  · rintro ⟨v,hv,he⟩
    rw [T.unique f hw he] at hv
    exact (CurveComparison.plane_number _).symm.trans (congrArg plane hv)
  intro he
  exact ⟨T.coeff f (y w),congrArg number he,fun x hx => T.represents f hw x hx⟩

end rDef

end
end SharpPeriods.RationalSections
