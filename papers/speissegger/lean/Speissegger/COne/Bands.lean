module

public import Speissegger.COne.Enumeration
public import DulacOmin.ReturnChain

@[expose] public section

/-!
# Covering a finite-height family by smooth graph pieces

Each piece is a singleton (or empty), an everywhere transverse
graph, or an everywhere tangent graph. The number of pieces
is uniform and the domains and functions are definable.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

def path (f : ℝ → ℝ) (t : ℝ) : Plane := (t,f t)
def vector (f : ℝ → ℝ) (t : ℝ) : Plane := (1,deriv f t)
def testDet (X : Plane → Plane) (f : ℝ → ℝ) (t : ℝ) := det (X (path f t)) (vector f t)

structure Smooth (f : ℝ → ℝ) (U : Set ℝ) : Prop where
  interval : U.OrdConnected
  diff : ∀ t ∈ U, DifferentiableAt ℝ f t
  cont : ContinuousOn (deriv f) U

theorem Smooth.derivative {f : ℝ → ℝ} {U : Set ℝ} (h : Smooth f U) (t) (ht : t ∈ U) :
    HasDerivAt (path f) (vector f t) t := (hasDerivAt_id' t).prodMk (h.diff t ht).hasDerivAt

theorem Smooth.transverse {X : Plane → Plane} {f : ℝ → ℝ} {U : Set ℝ}
    (h : Smooth f U) (ht : ∀ t ∈ U, testDet X f t ≠ 0) :
    Geometry.TransversePiece X (path f '' U) :=
  ⟨U,path f,vector f,rfl,h.interval,h.derivative,continuousOn_const.prodMk h.cont,ht⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {S : Set (A × Plane)} {V : A × Plane → Plane} {F : A × ℝ → ℝ}

def determinant (V : A × Plane → Plane) (F : A × ℝ → ℝ) (p : A × ℝ) :=
  testDet (fun z => V (p.1,z)) (fun t => F (p.1,t)) p.2

theorem determinant_definable (hV : DefMap L univ V) (hF : DefMap L univ F) :
    DefMap L univ (determinant V F) := by
  let p := DefMap.var (T := L) (X := A × ℝ)
  let v := (p.fst.pair (p.snd.pair hF)).map hV
  exact (v.fst.smul (dF_definable hF)).sub (v.snd.smul (DefMap.const (1:ℝ)))

def Shape (X : Plane → Plane) (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  U.Subsingleton ∨ (Smooth f U ∧ ((∀ t ∈ U, testDet X f t ≠ 0) ∨ (∀ t ∈ U, testDet X f t = 0)))

structure Bands (L : Set Atom) (V : A × Plane → Plane) (S : Set (A × Plane)) where
  Index : Type
  [finite : Finite Index]
  F : Index → A × ℝ → ℝ
  U : Index → Set (A × ℝ)
  defValue : ∀ i, DefMap L univ (F i)
  defDomain : ∀ i, Definable L (U i)
  cover : ∀ a x y, (a,x,y) ∈ S ↔ ∃ i, (a,x) ∈ U i ∧ F i (a,x) = y
  shape : ∀ i a, Shape (fun z => V (a,z)) (fun t => F i (a,t)) (sliceAt (U i) a)

attribute [instance] Bands.finite

def Bands.arc (D : Bands L V S) (i : D.Index) (a : A) :=
  path (fun t => D.F i (a,t)) '' sliceAt (D.U i) a

theorem Bands.subset (D : Bands L V S) (i : D.Index) (a : A) : D.arc i a ⊆ sliceAt S a := by
  rintro _ ⟨t,ht,rfl⟩
  exact (D.cover a t _).mpr ⟨i,ht,rfl⟩

theorem Bands.union (D : Bands L V S) (a : A) : sliceAt S a = ⋃ i, D.arc i a := by
  apply Subset.antisymm _ (iUnion_subset fun i => D.subset i a)
  rintro ⟨x,y⟩ h
  obtain ⟨i,hi,he⟩ := (D.cover a x y).mp h
  exact mem_iUnion_of_mem i ⟨x,hi,Prod.ext rfl he⟩

theorem bands (ht : Tests L) (hV : DefMap L univ V) (hS : Definable L S)
    (hf : ∀ p, (sliceAt (heights S) p).Finite) : Nonempty (Bands L V S) := by
  classical
  obtain ⟨E⟩ := enumeration ht hS hf
  let Y := fun i p => E.y i p
  let G := fun i => {p : A × ℝ | (p.1,p.2,Y i p) ∈ S}
  let H := fun i => diffSet (Y i) ∩ diffSet (dF (Y i))
  let K := fun i => {p : A × ℝ | determinant V (Y i) p = 0}
  let R := fun (i : E.Index) (j : Option Bool) => G i ∩
    match j with
    | none => (H i)ᶜ
    | some false => H i ∩ (K i)ᶜ
    | some true => H i ∩ K i
  have hr (i j) : Definable L (R i j) := by
    let p := DefMap.var (T := L) (X := A × ℝ)
    have hg := (p.fst.pair (p.snd.pair (E.defined i))).test hS
    have hh := (diffSet_definable (E.defined i)).inter (diffSet_definable (dF_definable (E.defined i)))
    have hk := (determinant_definable hV (E.defined i)).test .origin
    rcases j with _ | (_ | _)
    · exact hg.inter hh.compl
    · exact hg.inter (hh.inter hk.compl)
    exact hg.inter (hh.inter hk)
  let B := fun i j => (pieces ht (hr i j)).some
  let inst (i j) : Finite (B i j).Index := (B i j).finite
  let J := Σ i : E.Index, Σ j : Option Bool, (B i j).Index
  let F := fun k : J => Y k.1
  let U := fun k : J => (B k.1 k.2.1).piece k.2.2
  have hU (i j k) : (B i j).piece k ⊆ R i j := fun _ h => ((B i j).cover _).mpr ⟨k,h⟩
  refine ⟨⟨J,F,U,fun k => E.defined _,fun k => (B k.1 k.2.1).definable k.2.2,?_,?_⟩⟩
  · intro a x y
    constructor
    · intro h
      obtain ⟨i,he⟩ := E.covers a x y h
      have hg : (a,x) ∈ G i := by change (a,x,E.y i (a,x)) ∈ S; rw [he]; exact h
      obtain ⟨j,hj⟩ : ∃ j, (a,x) ∈ R i j := by
        by_cases hh : (a,x) ∈ H i
        · by_cases hk : (a,x) ∈ K i
          · exact ⟨some true,hg,hh,hk⟩
          exact ⟨some false,hg,hh,hk⟩
        exact ⟨none,hg,hh⟩
      obtain ⟨k,hk⟩ := ((B i j).cover _).mp hj
      exact ⟨⟨i,j,k⟩,hk,he⟩
    rintro ⟨⟨i,j,k⟩,hx,rfl⟩
    exact (hU i j k hx).1
  rintro ⟨i,j,k⟩ a
  let I := sliceAt ((B i j).piece k) a
  have hc : IsPreconnected I := (B i j).conn k a
  have hm (t : ℝ) (h : t ∈ I) : (a,t) ∈ R i j := hU i j k h
  have hsm (hh : ∀ t ∈ I, (a,t) ∈ H i) : Smooth (fun t => Y i (a,t)) I :=
    ⟨hc.ordConnected,fun t h => (hh t h).1,fun t h =>
      (show DifferentiableAt ℝ (fun x => dF (Y i) (a,x)) t from (hh t h).2).continuousAt.continuousWithinAt⟩
  rcases j with _ | (_ | _)
  · have hi : I.Finite := ((diffSet_cofinite ht (E.defined i) a).union
        (diffSet_cofinite ht (dF_definable (E.defined i)) a)).subset (by
          intro t h; exact not_and_or.mp (hm t h).2)
    exact .inl (hi.countable.isTotallyDisconnected _ Subset.rfl hc)
  · exact .inr ⟨hsm (fun t h => (hm t h).2.1),.inl (fun t h => (hm t h).2.2)⟩
  exact .inr ⟨hsm (fun t h => (hm t h).2.1),.inr (fun t h => (hm t h).2.2)⟩

end Speissegger.COne
