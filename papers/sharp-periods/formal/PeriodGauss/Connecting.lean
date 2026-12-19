module

public import PeriodGauss.Cohomology

@[expose] public section

/-!
# An integrable Gauss–Manin connection on relative cohomology
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Connecting maps for the absolute de Rham complex
-/

section Absolute

open SharpPeriods.Lattice Descent

variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] (D : Calculus K ι)

/-- Components in base differential degree zero, one and two.
Only the entries with two distinct indices are needed. -/
abbrev Truncated (ι M : Type*) := M × (ι → M) × (ι → ι → M)

/-- In a splitting by base differential degree the absolute
differential modulo degree three has this form. -/
structure Splitting (M : Type*) [AddCommGroup M] [Module K M] where
  d : M →ₗ[K] M
  first : ι → M →+ M
  second : ι → ι → M →+ M
  product : ∀ i (a : K) x, first i (a • x) = D.diff i a • x + a • first i x

namespace Splitting

variable {D} (B : Splitting D M)

def differential (t : Truncated ι M) : Truncated ι M :=
  (B.d t.1,fun i => B.first i t.1 - B.d (t.2.1 i),
    fun i j => B.second i j t.1 + B.first i (t.2.1 j) - B.first j (t.2.1 i) + B.d (t.2.2 i j))

def Complex := ∀ u, B.differential (B.differential u) = 0

variable {B} (h : B.Complex)

include h in
theorem Complex.square (x : M) : B.d (B.d x) = 0 := congrArg Prod.fst (h (x,0,0))

include h in
theorem Complex.chain (i : ι) (x : M) : B.first i (B.d x) = B.d (B.first i x) := by
  have he := congrArg (fun t => t.2.1 i) (h (x,0,0))
  simpa only [differential,Prod.snd_zero,Prod.fst_zero,Pi.zero_apply,map_zero,sub_zero,sub_eq_zero] using he

include h in
theorem Complex.homotopy (i j : ι) (x : M) :
    B.first i (B.first j x) - B.first j (B.first i x) = -(B.second i j (B.d x) + B.d (B.second i j x)) := by
  have he := congrArg (fun t => t.2.2 i j) (h (x,0,0))
  simp only [differential,Prod.snd_zero,Pi.zero_apply,map_zero,add_zero,sub_zero] at he
  apply eq_neg_of_add_eq_zero_left
  convert he using 1
  abel

theorem complex_of_square (hd : ∀ x, B.d (B.d x) = 0) (hc : ∀ i x, B.first i (B.d x) = B.d (B.first i x))
    (hb : ∀ i j x, B.first i (B.first j x) - B.first j (B.first i x) =
      -(B.second i j (B.d x) + B.d (B.second i j x))) : B.Complex := by
  intro u
  apply Prod.ext
  · exact hd _
  apply Prod.ext
  · funext i
    simp only [differential,Prod.snd_zero,Prod.fst_zero,Pi.zero_apply,map_sub,hd,hc,sub_zero,sub_self]
  funext i j
  simp only [differential,Prod.snd_zero,Pi.zero_apply,map_sub,map_add,hd,hc,add_zero]
  calc
    _ = (B.first i (B.first j u.1) - B.first j (B.first i u.1)) +
      (B.second i j (B.d u.1) + B.d (B.second i j u.1)) := by abel
    _ = 0 := by rw [hb,neg_add_cancel]

end Splitting

end Absolute

/-!
## An integrable Gauss–Manin connection on relative cohomology
-/

section Connecting

open SharpPeriods.Lattice Descent

variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] {D : Calculus K ι}

def relative (d : M →ₗ[K] M) (hd : ∀ x, d (d x) = 0) (V : Submodule K M) : Groups K M where
  closed := V ⊓ d.ker
  exact := V ⊓ d.range
  le := by rintro _ ⟨hx,y,rfl⟩; exact ⟨hx,hd y⟩

namespace Splitting.Complex

variable {B : Splitting D M} (h : B.Complex) (V : Submodule K M)

abbrev groups := relative B.d h.square V

variable (hv : ∀ i, MapsTo (B.first i) V V)

def lift : Lift (h.groups V) D where
  op := B.first
  product := B.product
  closed i x hx := ⟨hv i hx.1,by change B.d (B.first i x) = 0; rw [← h.chain,show B.d x = 0 from hx.2,map_zero]⟩
  exact i x hx := by
    obtain ⟨y,hy⟩ := hx.2
    exact ⟨hv i hx.1,B.first i y,(h.chain i y).symm.trans (congrArg _ hy)⟩
  commutator i j x hx := by
    refine ⟨V.sub_mem (hv i (hv j hx.1)) (hv j (hv i hx.1)),-B.second i j x,?_⟩
    rw [h.homotopy,show B.d x = 0 from hx.2,map_zero,zero_add,map_neg]

def connection := (h.lift V hv).connection

/-- The class obtained from the first layer of the absolute
differential is independent of the choice of lift of a cocycle. -/
theorem connecting {x : M} (hx : x ∈ (h.groups V).closed) (y : ι → M) (z : ι → ι → M) (i : ι)
    (hy : B.d (y i) ∈ V) :
    (h.connection V hv).op i ((h.groups V).quotient x) = (h.groups V).quotient ((B.differential (x,y,z)).2.1 i) := by
  let C := h.groups V
  have he : B.d (y i) ∈ C.exact := ⟨hy,y i,rfl⟩
  have hz := (C.class_zero (C.le he)).mpr he
  change (h.lift V hv).act i (C.quotient x) = C.quotient (B.first i x - B.d (y i))
  rw [(h.lift V hv).act_eq hx,map_sub,hz,sub_zero]
  rfl

end Splitting.Complex

end Connecting

end
end SharpPeriods.Gauss
