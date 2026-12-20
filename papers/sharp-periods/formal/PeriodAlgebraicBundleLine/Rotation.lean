module

public import PeriodAlgebraicBundleLine.Rays

@[expose] public section

/-! # Rotated coordinates and a sample on each strip -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

namespace Cut
variable {s : Finset ℂ} (A : Cut s)
def turn : ℂ := 1-(A.slope:ℂ)*Complex.I

theorem turn_ne : A.turn ≠ 0 := fun h => by have := congrArg Complex.re h; simp [turn] at this

theorem re (z : ℂ) : (A.turn*z).re = projection A.slope z := by
  change _ = z.re + A.slope*z.im
  simp [turn,Complex.mul_re]

theorem inj : InjOn (fun z => (A.turn*z).re) s := by simp only [re]; exact A.good

theorem direction {z w : ℂ} (h : projection A.slope z = projection A.slope w) :
    (A.turn*z).im < (A.turn*w).im ↔ z.im < w.im := by
  have ht : (A.turn*w).im - (A.turn*z).im = (1+A.slope^2)*(w.im-z.im) := by
    change z.re + A.slope*z.im = w.re+A.slope*w.im at h
    have e : z.re = w.re + A.slope*(w.im-z.im) := by linarith
    simp [turn,Complex.mul_im,e]
    ring
  rw [← sub_pos,ht,mul_pos_iff_of_pos_left (by positivity),sub_pos]

theorem below : A.U false = {z | ∀ p ∈ s, (A.turn*z).re = (A.turn*p).re → (A.turn*z).im < (A.turn*p).im} := by
  ext z
  rw [U,side_mem]
  simp only [mem_ofPred_eq,re]
  exact ⟨fun h p hp e => (A.direction e).mpr (neg_lt_neg_iff.mp (h ⟨p,hp⟩ e)),
    fun h w e => neg_lt_neg ((A.direction e).mp (h w w.property e))⟩

theorem above : A.U true = {z | ∀ p ∈ s, (A.turn*z).re = (A.turn*p).re → (A.turn*p).im < (A.turn*z).im} := by
  ext z
  rw [U,side_mem]
  simp only [mem_ofPred_eq,re]
  exact ⟨fun h p hp e => (A.direction e.symm).mpr (h ⟨p,hp⟩ e),
    fun h w e => (A.direction e.symm).mp (h w w.property e)⟩

def value (i : Fin (s.card+1)) := projection A.slope (A.point i)
def sample (i : Fin (s.card+1)) := (A.value i : ℂ) / A.turn

theorem at_sample (i) : projection A.slope (A.sample i) = A.value i := by
  rw [← re,sample,mul_div_cancel₀ _ A.turn_ne,Complex.ofReal_re]

theorem in_strip (i) : A.sample i ∈ A.W i := by
  rw [W,strip_mem,at_sample,value]
  exact (strip_mem _ _ _).mp (A.contains i)

theorem sample_mem (i) : A.sample i ∈ A.U true ∩ A.U false := A.both i (A.in_strip i)

theorem sample_joined (z : ℂ) (hz : z ∈ A.U true ∩ A.U false) :
    ∃ i, JoinedIn (A.U true ∩ A.U false) z (A.sample i) := by
  rw [A.inter] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact ⟨i,((A.convex i).isPathConnected ⟨_,hi⟩ |>.joinedIn z hi _ (A.in_strip i)).mono (A.both i)⟩

theorem distinct : Injective A.value := by
  intro i j h
  have eq : A.sample i = A.sample j := by simp only [sample,h]
  exact A.disjoint (eq ▸ A.in_strip i) (A.in_strip j)

theorem separate {i j : Fin (s.card+1)} (h : A.value i < A.value j) :
    ∃ p ∈ s, A.value i < (A.turn*p).re ∧ (A.turn*p).re < A.value j := by
  by_contra! ha
  have hh : A.sample j ∈ A.W i := by
    rw [W,strip_mem,at_sample]
    intro w
    have hi := (strip_mem _ _ _).mp (A.in_strip i) w
    rw [at_sample] at hi
    have hj := (AlgebraicBundleLine.both _ _ _).mp (A.sample_mem j) w
    rw [at_sample] at hj
    have hw := ha w w.property
    rw [re] at hw
    split at hi <;> split <;> grind
  exact h.ne (congrArg _ (A.disjoint hh (A.in_strip j)))

end Cut

end SharpPeriods.AlgebraicBundleLine
