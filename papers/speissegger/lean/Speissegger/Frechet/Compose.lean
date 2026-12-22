module

public import Speissegger.Frechet.Graph

@[expose] public section

/-! # First-order composition at a common point and a common reference parameter -/

noncomputable section
open Set Dulac Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Hilbert16.Assembly
set_option autoImplicit false

abbrev Trip (A : Type) := (A × Ends) × (Pair × ℝ)
abbrev Relation (A : Type) := A → ℝ → Plane → Plane → ℝ → ℝ → Prop

variable {A : Type}

def trips (B : Set A) (O : Set Plane) := {w : Trip A | w.1 ∈ domain B O ∧ w.2.1 ∈ square}

def restricted (B : Set A) (O : Set Plane) (P : Relation A) :=
  {w ∈ trips B O | P w.1.1 w.2.2 w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2}

def compose (K : Set (A × Plane)) (P Q : Relation A) : Relation A :=
  fun a e x y s t => ∃ w : Plane × ℝ, (a,w.1) ∈ K ∧ P a e x w.1 s w.2 ∧ Q a e w.1 y w.2 t

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Plane → Plane} {O : Set Plane} {P Q : Relation A} {K : Set (A × Plane)}

theorem Rules.trips (h : Rules V B O) : Definable sourceAtoms (trips B O) := by
  let p := DefMap.var (T := sourceAtoms) (X := Trip A)
  exact (p.fst.test h.domain).inter (def_square p.snd.fst)

structure Named (B : Set A) (O : Set Plane) (P : Relation A) : Prop where
  le : ∀ {a e x y s t}, P a e x y s t → s ≤ t
  named : Definable sourceAtoms (restricted B O P)

theorem Named.either (h : Named B O P) (k : Named B O Q) :
    Named B O (fun a e x y s t => P a e x y s t ∨ Q a e x y s t) := by
  refine ⟨fun hp => hp.elim h.le k.le,?_⟩
  convert h.named.union k.named using 1
  ext w
  exact and_or_left

theorem Named.inlet (h : Named B O P) (hk : Definable sourceAtoms K) :
    Named B O (fun a e x y s t => (a,x) ∈ K ∧ P a e x y s t) := by
  refine ⟨fun hp => h.le hp.2,?_⟩
  let p := DefMap.var (T := sourceAtoms) (X := Trip A)
  convert ((p.fst.fst.pair p.fst.snd.fst).test hk).inter h.named using 1
  ext w
  exact and_left_comm

theorem Named.compose (h : Named B O P) (k : Named B O Q) (hk : Definable sourceAtoms K)
    (hs : ∀ a ∈ B, sliceAt K a ⊆ O) : Named B O (compose K P Q) := by
  constructor
  · rintro a e x y s t ⟨w,_,hp,hq⟩
    exact (h.le hp).trans (k.le hq)
  let z := DefMap.var (T := sourceAtoms) (X := Trip A × (Plane × ℝ))
  let a := z.fst.fst.fst
  let x := z.fst.fst.snd.fst
  let y := z.fst.fst.snd.snd
  let s := z.fst.snd.fst.fst
  let t := z.fst.snd.fst.snd
  let e := z.fst.snd.snd
  let hp := (a.pair (x.pair z.snd.fst)).pair ((s.pair z.snd.snd).pair e)
  let hq := (a.pair (z.snd.fst.pair y)).pair ((z.snd.snd.pair t).pair e)
  have hd := (((a.pair z.snd.fst).test hk).inter ((hp.test h.named).inter (hq.test k.named))).ex
  convert hd using 1
  refine Set.ext fun ⟨⟨a,x,y⟩,⟨s,t⟩,e⟩ => ?_
  constructor
  · rintro ⟨⟨⟨ha,hx,hy⟩,h₀,h₁⟩,w,hw,hp,hq⟩
    have hz := hs a ha hw
    have hr : w.2 ∈ I := ⟨h₀.1.trans (h.le hp),(k.le hq).trans h₁.2⟩
    exact ⟨w,hw,⟨⟨⟨ha,hx,hz⟩,h₀,hr⟩,hp⟩,⟨⟨⟨ha,hz,hy⟩,hr,h₁⟩,hq⟩⟩
  rintro ⟨w,hw,⟨⟨⟨ha,hx,_⟩,h₀,_⟩,hp⟩,⟨⟨⟨_,_,hy⟩,_,h₁⟩,hq⟩⟩
  exact ⟨⟨⟨ha,hx,hy⟩,h₀,h₁⟩,w,hw,hp,hq⟩

theorem Rules.named_identity (h : Rules V B O) :
    Named B O (fun _ _ x y s t => x = y ∧ s = t) := by
  let p := DefMap.var (T := sourceAtoms) (X := Trip A)
  exact ⟨fun hm => hm.2.le,
    h.trips.inter ((def_eq p.fst.snd.fst p.fst.snd.snd).inter (def_eq p.snd.fst.fst p.snd.fst.snd))⟩

end Speissegger.Frechet
