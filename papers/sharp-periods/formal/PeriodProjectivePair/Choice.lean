module

public import PeriodProjectivePair.Products
public import PeriodProjectivePair.ChartMaps

@[expose] public section

/-!
# Changing a finite family of projective embeddings in the same coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul Algebra Coherent

variable {K ι J : Type} [Field K] [LinearOrder ι] {R : J → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (p : ∀ j, ι → R j)

/-- All members will use the same new homogeneous coordinates.
The coefficients and the labeling are common even if the rings
and dimensions differ. -/
structure Common (K : Type) [Field K] [∀ j, Algebra K (R j)] (p : ∀ j, ι → R j) where
  Index : Type
  finite : Fintype Index
  owner : Index → ι
  d : ℕ
  form : Index → Poly ι K
  homogeneous : ∀ b, form b ∈ forms ι K d
  divides : ∀ b, X (owner b) ∣ form b
  covers : ∀ j i, Ideal.span {x : Ring K (p j) i | ∃ b, owner b = i ∧ value (p j) i (form b) = x} = ⊤
  standard : ∀ j b, Good K (value (p j) (owner b) (form b))

attribute [instance] Common.finite

abbrev Common.cover {p : ∀ j, ι → R j} (D : Common K p) (j : J) : Cover K (p j) :=
  ⟨D.Index,D.finite,D.owner,D.d,D.form,D.homogeneous,D.divides,D.covers j,D.standard j⟩

def generic (j : J) : Map K (X : ι → Poly ι K) (p j) := ⟨aeval (p j),aeval_X _⟩

theorem pad_all (i : ι) (f : Poly ι K) :
    ∃ n : ℕ, ∀ d > n, ∃ r ∈ forms ι K d, X i ∣ r ∧ ∀ j, value (p j) i r = value (p j) i f := by
  let a : ι → Poly ι K := X
  obtain ⟨n,hn⟩ := pad a i (value a i f)
  refine ⟨n,fun d hd => ?_⟩
  obtain ⟨u,hu,hv,hw⟩ := hn d hd
  refine ⟨u,hu,hv,fun j => ?_⟩
  rw [← (generic p j).eval,← (generic p j).eval,hw]

theorem common_exists [Fintype J] [Fintype ι] (h : ∀ j, SmoothProj.Smooth K (p j)) :
    Nonempty (Common K p) := by
  classical
  have he (i : ι) : ∃ s : Finset (Poly ι K), Ideal.span (s : Set (Poly ι K)) = ⊤ ∧
      ∀ r ∈ s, ∀ j, Good K (value (p j) i r) := by
    apply common_opens (fun j => value (p j) i) (fun j x => ?_) (fun j => h j i)
    obtain ⟨_,q,_,he⟩ := represent (p j) i x
    exact ⟨q,he⟩
  choose s hs hf using he
  let B := Σ i, ↥(s i)
  choose n hn using fun b : B => pad_all p b.1 b.2.val
  let d := Finset.univ.sup n + 1
  have hd (b : B) : n b < d := Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ b))
  choose q hq hu hv using fun b : B => hn b d (hd b)
  refine ⟨⟨B,inferInstance,Sigma.fst,d,q,hq,hu,?_,?_⟩⟩
  · intro j i
    let I := Ideal.span {x : Ring K (p j) i | ∃ b : B, b.1 = i ∧ value (p j) i (q b) = x}
    have hh : Ideal.span (s i : Set (Poly ι K)) ≤ I.comap (value (p j) i) := by
      apply Ideal.span_le.mpr
      intro x hx
      change value (p j) i x ∈ I
      exact Ideal.subset_span ⟨⟨i,⟨x,hx⟩⟩,rfl,hv ⟨i,⟨x,hx⟩⟩ j⟩
    rw [hs] at hh
    have ht : value (p j) i 1 ∈ I := hh (show (1:Poly ι K) ∈ ⊤ from trivial)
    rw [map_one] at ht
    exact (Ideal.eq_top_iff_one _).mpr ht
  · intro j b
    rw [hv]
    exact hf b.1 _ b.2.prop j

namespace Common

variable [Fintype ι] {p} (C : Common K p)
abbrev Size := Fin (Fintype.card (C.Index × ι))
abbrev coords (j : J) : C.Size → R j := (C.cover j).new

def changed {i j : J} (A : Map K (p i) (p j)) : Map K (C.coords i) (C.coords j) :=
  ⟨A.hom,fun t => A.homogeneous ((C.cover i).formula t)⟩

end Common

end SharpPeriods.SmoothProj.Pair
