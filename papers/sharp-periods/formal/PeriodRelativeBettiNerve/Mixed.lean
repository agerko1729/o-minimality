module

public import PeriodRelativeBettiNerve.Split
public import PeriodRelativeBettiComplex.Double

@[expose] public section

/-!
# Čech descent from a smaller proper cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set

variable {X Y K : TopCat.{0}} (R : Y → X → Prop) (S : Y → K → Prop)

abbrev iter (n : ℕ) : (TopCat.of (Tuple S n)) → X → Prop := fun y x => R y.1.1 x

def swap (m n : ℕ) : Tuple (iter R S m) n ≃ₜ Tuple (iter S R n) m where
  toFun z := ⟨(⟨(z.1.1.1.1,z.1.2),z.2⟩,z.1.1.1.2),z.1.1.2⟩
  invFun z := ⟨(⟨(z.1.1.1.1,z.1.2),z.2⟩,z.1.1.1.2),z.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def start (n : ℕ) : Tuple (iter R S 0) n ≃ₜ Tuple R n :=
  (swap R S 0 n).trans (Tuple.empty _)

def omitFirst (m : ℕ) (i : Fin (m+1)) : (nerve (iter R S (m+1))).Hom (nerve (iter R S m)) where
  app _ := ⟨fun z => ⟨(Tuple.act S i.succAbove z.1.1,z.1.2),z.2⟩,by fun_prop⟩
  natural _ _ _ := rfl

abbrev mixed : Double where
  row m := nerve (iter R S m)
  face := omitFirst R S
  law _ i j h _ z := Subtype.ext (Prod.ext (Tuple.law S i j h z.1.1) rfl)

/-- An auxiliary cover mapping to the given one splits the rows in
positive degree. Only the columns have to be proper. -/
theorem refineNerve (f : C(K,X)) (hf : ∀ y k, S y k → R y (f k))
    (hc : ∀ n, (nerve (iter S R n)).Exact) : (nerve R).Exact := by
  let D := mixed R S
  have ha (n) : (D.col n).Exact :=
    (Object.move (E := nerve (iter S R n)) (fun m => swap R S m n) (fun _ _ _ => rfl)).mpr (hc n)
  have hb (m) : (D.row (m+1)).Exact := by
    let g : C(Tuple S (m+1),X) := ⟨fun z => f (z.1.2 0),by fun_prop⟩
    exact splitNerve _ g fun z => hf _ _ (z.2 0)
  exact (Object.move (D := D.row 0) (start R S) (fun _ _ _ => rfl)).mp (D.base ha hb)

theorem compactNerve [CompactSpace K] (f : C(K,X)) (hf : ∀ y k, S y k → R y (f k))
    (hc : IsClosed {z : Y × K | S z.1 z.2}) (hs : ∀ y, ∃ k, S y k)
    (hd : ∀ n m y, Deforms (Tuple.base (iter S R n) m ⁻¹' {y})) : (nerve R).Exact := by
  apply refineNerve R S f hf
  intro n
  exact properNerve _ (hc.preimage (show Continuous
    (fun z : Tuple R n × K => (z.1.1.1,z.2)) by fun_prop)) (fun y => hs y.1.1) (fun y m => hd n m y)

theorem localNerve (h : ∀ W, IsOpen W → ∀ y ∈ W, ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ W ∧
    (nerve (pre R U)).Exact) : (nerve R).Exact := by
  let p := projection R
  apply p.entire (p.global ?_ _ isOpen_univ)
  intro k W hw y hy
  obtain ⟨U,ho,hu,hv,he⟩ := h W hw y hy
  refine ⟨U,ho,hu,hv,?_⟩
  intro z hz ha
  obtain ⟨b,hb,hc,he⟩ := (restricted R U).mp he k z hz ha
  exact ⟨b,hb,p.mono hv hc,he⟩

end SharpPeriods.Hyperdescent
