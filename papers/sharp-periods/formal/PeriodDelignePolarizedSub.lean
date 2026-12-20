module

public import PeriodDeligneEffective

@[expose] public section

/-! # Recognizing Hodge components by opposed filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSub
open Hodge Hodge.Decomposition RationalHodge PureDegeneration
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {F:ℤ→Submodule ℂ V} {G:ℤ→Submodule ℂ U} (A:Polarized u k G) (f:V→ₗ[ℂ]U)


abbrev index (i:Fin (A.depth+1)) : ℤ := A.shift+i.val
theorem level (j:ℕ) (h:j≤A.depth+1) :
    MixedStrictness.level A.depth A.shift (A.shift+(j:ℤ))=j := by
  unfold MixedStrictness.level
  omega
theorem component (i:Fin (A.depth+1)) :
    G (index A i) ⊓ (G (k-index A i)).comap (conjugate u)=A.H.H i := (A.pieces i).symm

end SharpPeriods.DelignePolarizedSub


end

/-! ## An opposed subspace decomposes into the inherited Hodge components -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSub
open Hodge Hodge.Decomposition RationalHodge PureDegeneration
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {F:ℤ→Submodule ℂ V} {G:ℤ→Submodule ℂ U} (A:Polarized u k G) (f:V→ₗ[ℂ]U)

structure Embeds (A:Polarized u k G) (f:V→ₗ[ℂ]U) (v:Full L) (F:ℤ→Submodule ℂ V) : Prop where
  pure : Opposed v k F
  injective : Injective f
  rational : MapsTo f L (fractions P)
  filtered : ∀p,F p≤(G p).comap f

namespace Embeds
variable {f} {A} (s:Embeds A f v F)
include s
theorem real (x:V) : conjugate u (f x)=f (conjugate v x) := natural v u f s.rational x

theorem reflects (p:ℤ) : F p=(G p).comap f := by
  apply le_antisymm (s.filtered p)
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ F p ⊔ (F (k+1-p)).comap (conjugate v) from (s.pure p).sup_eq_top.symm ▸ Submodule.mem_top)
  have h : f z ∈ G p := by
    have : z∈(G p).comap f := by simpa using ((G p).comap f).sub_mem hx (s.filtered p hy)
    exact this
  have g : conjugate u (f z)∈G (k+1-p) := by rw [s.real];exact s.filtered _ hz
  have z0 := Submodule.disjoint_def.mp (A.opposed p).disjoint (f z) h g
  rw [s.injective (z0.trans (map_zero f).symm),add_zero]
  exact hy

theorem blocks (i:Fin (A.depth+1)) :
    (A.H.H i).comap f=F (index A i) ⊓ (F (k-index A i)).comap (conjugate v) := by
  rw [←component,s.reflects,s.reflects]
  ext x
  change (f x∈G _ ∧ conjugate u (f x)∈G _) ↔ (f x∈G _ ∧ f (conjugate v x)∈G _)
  rw [s.real]

theorem apply (p:ℤ) : F p = (A.H.pure.tail (MixedStrictness.level A.depth A.shift p)).comap f := by
  rw [s.reflects,A.steps]

theorem split (i:Fin (A.depth+1)) :
    (A.H.pure.tail i.val).comap f ≤ (A.H.H i).comap f ⊔ (A.H.pure.tail (i.val+1)).comap f := by
  let p := index A i
  have a : F p=(A.H.pure.tail i.val).comap f := by rw [s.apply,show p=A.shift+i.val from rfl,level _ _ i.isLt.le]
  have b : F (p+1)=(A.H.pure.tail (i.val+1)).comap f := by
    rw [s.apply,show p+1=A.shift+↑(i.val+1) by unfold p index;omega,level _ _ i.isLt]
  have c : F (p+1)≤F p := by
    rw [a,b]
    exact Submodule.comap_mono (iSup_le fun j => iSup_le fun h =>
      le_iSup₂ (f:=fun t (_:i.val≤t.val) => A.H.H t) j (by omega))
  rw [←a,←b,s.blocks]
  intro x hx
  have d := (s.pure (p+1)).sup_eq_top
  rw [show (k:ℤ)+1-(p+1)=k-p by omega,sup_comm] at d
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (show x∈_ from d.symm ▸ Submodule.mem_top)
  exact Submodule.mem_sup.mpr ⟨y,⟨by simpa using (F p).sub_mem hx (c hz),hy⟩,z,hz,rfl⟩

theorem tail (j:ℕ) (h:j≤A.depth+1) :
    (A.H.pure.tail j).comap f=⨆(i:Fin (A.depth+1)) (_ : j ≤ i.val),(A.H.H i).comap f := by
  apply le_antisymm
  · induction h using Nat.decreasingInduction with
    | self =>
      rw [MixedStrictness.tail_last,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr s.injective]
      exact bot_le
    | of_succ j h ih =>
      let i : Fin (A.depth+1) := ⟨j,h⟩
      refine (s.split i).trans (sup_le (le_iSup₂ (f:=fun t (_:j≤t.val) => (A.H.H t).comap f) i le_rfl)
        (ih.trans (iSup_le fun t => iSup_le fun w => ?_)))
      exact le_iSup₂ (f:=fun t (_:j≤t.val) => (A.H.H t).comap f) t (by omega)
  exact iSup_le fun t => iSup_le fun w => Submodule.comap_mono (le_iSup₂ (f:=fun t (_:j≤t.val) => A.H.H t) t w)
end Embeds

end SharpPeriods.DelignePolarizedSub


end

/-! ## Restricting the bilinear polarization and clearing denominators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSub
open Hodge Hodge.Decomposition RationalHodge PureDegeneration
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {F:ℤ→Submodule ℂ V} {G:ℤ→Submodule ℂ U} (A:Polarized u k G) (f:V→ₗ[ℂ]U)

namespace Embeds
variable {f A} (s:Embeds A f v F)

def form : LinearMap.BilinForm ℂ V := LinearMap.BilinForm.comp A.H.B f f

include s in
theorem rational_form (x:V) (hx:x∈L) (y:V) (hy:y∈L) :
    ∃q:ℚ,form (f:=f) (A:=A) x y=(q:ℂ) :=
  A.rational (f x) (s.rational hx) (f y) (s.rational hy)

def structureOf (n:ℕ) (hn:0<n) : HodgeStructure V A.depth where
  conjugate := conjugate v
  invol := involution v
  B := (n:ℂ) • form (f:=f) (A:=A)
  real x y := by
    change star ((n:ℂ) * A.H.B (f x) (f y))=(n:ℂ)*A.H.B (f (conjugate v x)) (f (conjugate v y))
    rw [star_mul,A.H.real,A.real,s.real,s.real,star_natCast,mul_comm]
  symmetric x y := by
    change (n:ℂ) * A.H.B (f x) (f y)=_ * ((n:ℂ)*A.H.B (f y) (f x))
    rw [A.H.symmetric,mul_left_comm]
  H i := (A.H.H i).comap f
  spans := by
    have d := s.tail 0 (by omega)
    rw [MixedStrictness.tail_first,Submodule.comap_top] at d
    simpa using d.symm
  conjugation i x hx := by
    change f (conjugate v x)∈A.H.H i.rev
    rw [←s.real,←A.real]
    exact A.H.conjugation i _ hx
  pairs i j e x hx y hy := by
    change (n:ℂ)*A.H.B (f x) (f y)=0
    rw [A.H.pairs i j e _ hx _ hy,mul_zero]
  positive i x hx h := by
    change 0< _ * ((n:ℂ) * A.H.B (f x) (f (conjugate v x)))
    rw [mul_left_comm,←s.real,←A.real]
    exact mul_pos (by exact_mod_cast hn) (A.H.positive _ _ hx (fun e => h (s.injective (e.trans (map_zero f).symm))))

def conclude (n:ℕ) (hn:0<n) (h:IntegralForm L (form (f:=f) (A:=A)) n) : Polarized v k F where
  depth := A.depth
  shift := A.shift
  weight := A.weight
  H := s.structureOf n hn
  real := rfl
  integral x hx y hy := by
    change (n:ℂ) * form (A:=A) (f:=f) x y∈ZC
    rw [←nsmul_eq_mul]
    exact h x hx y hy
  steps p := (s.apply p).trans (s.tail _ (by unfold MixedStrictness.level;omega))

include s in
theorem polarized : ∃(B:Polarized v k F) (n:ℕ),0<n ∧
    B.depth=A.depth ∧ B.shift=A.shift ∧ ∀x y,B.H.B x y=n • A.H.B (f x) (f y) := by
  obtain ⟨n,hn,h⟩ := denominator v _ s.rational_form
  exact ⟨s.conclude n hn h,n,hn,rfl,rfl,fun _ _ => (nsmul_eq_mul ..).symm⟩
end Embeds

end SharpPeriods.DelignePolarizedSub


end

/-! ## Polarizations for rational Hodge substructures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePolarizedSub
open Hodge Hodge.Decomposition RationalHodge PureDegeneration
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {F:ℤ→Submodule ℂ V} {G:ℤ→Submodule ℂ U} (A:Polarized u k G) (f:V→ₗ[ℂ]U)

structure Claims : Prop where
  inherits : ∀ {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ} {F:ℤ→Submodule ℂ V} {G:ℤ→Submodule ℂ U}
    (A:Polarized u k G) (f:V→ₗ[ℂ]U), Opposed v k F → Injective f → MapsTo f L (fractions P) →
    (∀p,F p≤(G p).comap f) → (∀p,F p=(G p).comap f) ∧ ∃(B:Polarized v k F) (n:ℕ),0<n ∧
      B.depth=A.depth ∧ B.shift=A.shift ∧ ∀x y,B.H.B x y=n • A.H.B (f x) (f y)
theorem verified : Claims := by
  refine ⟨fun A f o i r h => ?_⟩
  have s := Embeds.mk (A:=A) (f:=f) o i r h
  exact ⟨s.reflects,s.polarized⟩

end SharpPeriods.DelignePolarizedSub
