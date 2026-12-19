module

public import PeriodCoherent.Sections

@[expose] public section

/-!
# Homogeneous rows and uniform denominators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M]

abbrev vars (ι A : Type*) [CommRing A] : ι → Poly ι A := X

namespace Pieces

variable (W : Pieces ι A M) (c : ℤ)

def numerators (k : ℕ) : Submodule A (Row ι M) :=
  Submodule.pi Set.univ (fun S => W.piece (weightAt c k S))

def sections : Submodule A (Cochains M (vars ι A)) :=
  Submodule.pi Set.univ (W.localPiece c)

omit [IsScalarTower A (Poly ι A) M] in
theorem mem_num (k : ℕ) (x : Row ι M) :
    x ∈ W.numerators c k ↔ ∀ S, x S ∈ W.piece (weightAt c k S) := by simp [numerators]

theorem mem_sec (x : Cochains M (vars ι A)) :
    x ∈ W.sections c ↔ ∀ S, x S ∈ W.localPiece c S := by simp [sections]

theorem decode_mem {k : ℕ} {x : Row ι M} (hx : x ∈ W.numerators c k) :
    decode M (vars ι A) k x ∈ W.sections c :=
  (W.mem_sec c _).mpr fun S => (W.mem_local c S).mpr ⟨k,x S,hx S (Set.mem_univ S),rfl⟩

omit [IsScalarTower A (Poly ι A) M] in
theorem advance_mem {k : ℕ} {x : Row ι M} (hx : x ∈ W.numerators c k) (t : ℕ) :
    advance (vars ι A) t x ∈ W.numerators c (k+t) :=
  (W.mem_num c _ _).mpr fun S => W.raise c S (hx S (Set.mem_univ S)) t

variable [Fintype ι]

theorem numerator {v : Cochains M (vars ι A)} (hv : v ∈ W.sections c) :
    ∃ k x, x ∈ W.numerators c k ∧ decode M (vars ι A) k x = v := by
  choose n hn using fun S => W.represent c S (hv S (Set.mem_univ S))
  obtain ⟨k,hk⟩ := uniform_nat n
  choose x hx he using fun S => hn S k (hk S)
  exact ⟨k,x,(W.mem_num _ _ _).mpr hx,funext he⟩

variable [LinearOrder ι]

theorem lift_cycle {v : Cochains M (vars ι A)} (hv : v ∈ W.sections c) (hz : boundary M (vars ι A) v = 0) :
    ∃ k x, x ∈ W.numerators c k ∧ decode M (vars ι A) k x = v ∧ differential (vars ι A) k x = 0 := by
  obtain ⟨n,y,hy,he⟩ := W.numerator c hv
  have hd : decode M (vars ι A) n (differential (vars ι A) n y) = 0 := by
    rw [← decode_commutes,he,hz]
  obtain ⟨k,hk⟩ := torsion _ hd
  exact ⟨n+k,advance _ k y,W.advance_mem c hy k,(decode_advance _ n k y).trans he,
    (differential_advance _ n k y).trans hk⟩

end Pieces

end SharpPeriods.Coherent
