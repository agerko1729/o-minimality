module

public import PeriodMixedProducts.Subspaces

@[expose] public section

/-!
# Opposition and boundedness for a finite collection of mixed filtrations
-/

noncomputable section

namespace SharpPeriods.MixedProducts

open Set Function Module DeligneGeometry
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}

open KashiwaraGlue (Flag Bounded)
open FiltrationDegree (reverse)
abbrev Flags (V : ι → Type) [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)] := (i : ι) → Flag ℂ (V i)
def flag (F : Flags V) (k : ℤ) := layers (fun i => F i k)

theorem bounded (F : Flags V) (s : ∀i,Bounded (F i)) : Bounded (flag F) := by
  refine ⟨fun _ _ a _ b i => (s i).mono a (b i),?_,?_⟩
  · choose p e using fun i => (s i).first
    obtain ⟨a,h⟩ := Finite.bddBelow_range p
    exact ⟨a,bottom _ fun i => bot_unique (((s i).mono (h (mem_range_self i))).trans_eq (e i))⟩
  choose p e using fun i => (s i).last
  obtain ⟨a,h⟩ := Finite.bddAbove_range p
  exact ⟨a,top _ fun i => top_unique ((e i).ge.trans ((s i).mono (h (mem_range_self i))))⟩

omit [Fintype ι] in
theorem opposed (X : ∀i,Deligne.Flags (V i)) (W : Flags V) (Y : Deligne.Flags (space V))
    (e : ∀s p,Y.flag s p=layers (fun i => (X i).flag s p))
    (k : ℤ) (a : ∀i,Opposed (X i) (W i) k) : Opposed Y (flag W) k := by
  constructor
  · intro s p
    rw [e,e]
    unfold flag
    rw [←meet,←meet,←join,←join]
    exact fun _ hx i => (a i).spans s p (hx i)
  intro s p x b y c r
  rw [e] at b c
  exact fun i => (a i).disjoint s p (x i) ⟨b.1 i,b.2 i⟩ (y i) ⟨c.1 i,c.2 i⟩ (r i)

variable (M : ∀i,Mixed (L i))
def W := flag (fun i => (M i).W)
def F := flag (fun i => (M i).F)
theorem W_range : Bounded (W M) := bounded _ fun i => (ofMixed (M i)).bounded
theorem F_range : Bounded (reverse (F M)) := bounded (fun i => reverse (M i).F)
  (fun i => FiltrationDegree.reverse_bounded _ (M i).down (M i).ends)

omit [Fintype ι] in
theorem down : Antitone (F M) := fun _ _ h _ v i => (M i).down h (v i)

include M in
theorem all : Full (lattice L) := full (fun i => (M i).full)
def hodge := (Deligne.Conjugation.lattice (all M)).flags (F M) (down M)

theorem conjugates (x : space V) (i : ι) : conjugate (all M) x i=conjugate (M i).full (x i) :=
  (RationalHodge.natural (all M) (M i).full (component i) (fun _ p => RationalHodge.integral _ (p i)) x).symm

theorem split (s : Bool) (p : ℤ) : (hodge M).flag s p=layers (fun i => (M i).flags.flag s p) := by
  cases s
  · rfl
  ext x
  change (∀i,conjugate (all M) x i∈(M i).F p) ↔ ∀i,conjugate (M i).full (x i)∈(M i).F p
  simp only [conjugates M]

def mixed : Mixed (lattice L) where
  full := all M
  W := W M
  F := F M
  up := (W_range M).mono
  down := down M
  bounds := ⟨(W_range M).first,(W_range M).last⟩
  ends := by
    obtain ⟨_,⟨a,h⟩,⟨b,t⟩⟩ := F_range M
    exact ⟨⟨-b,t⟩,⟨-a,h⟩⟩
  rational k := defined _ (fun i => (M i).full) (fun i => (M i).rational k)
  opposed k := opposed (fun i => (M i).flags) _ _ (split M) k (fun i => (M i).opposed k)


end SharpPeriods.MixedProducts
