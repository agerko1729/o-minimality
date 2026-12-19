module

public import PeriodProjectivePair.Choice
public import PeriodSmoothProjective.Intersections
public import PeriodFiltered.Pair

@[expose] public section

/-!
# Gauss–Manin systems of compatible projective diagrams without prescribed frames
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul SharpPeriods.Lattice

namespace Common

variable {K ι : Type} [Field K] [LinearOrder ι] [Fintype ι] {s : ℕ} {R : Fin s → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {p : ∀ j, ι → R j} (C : Common K p)

abbrev Rings (j : Filtered.Product (Fin s) (Face C.Size)) := ↥(Proj.chart K (C.coords j.1) j.2)

def space (i : Fin s) : Sheaves.Space K (Filtered.part C.Rings i) := Proj.atlas K (C.coords i)

theorem quotient (i : Fin s) : (C.space i).Quotient := Proj.quotient K (C.coords i)
theorem localized (i : Fin s) : (C.space i).Localized := Proj.localized K (C.coords i)

theorem smooth (j : Filtered.Product (Fin s) (Face C.Size)) :
    ∃ P : Spread.Smooth K (C.Rings j), P.logarithmic = ∅ := by
  obtain ⟨i,b⟩ := j
  exact ⟨coframes (C.cover i).smooth b,no_log (C.cover i).smooth b⟩

def res {i j : Fin s} (g : Map K (p i) (p j)) (a : Face C.Size) :
    C.Rings ⟨i,a⟩ →ₐ[K] C.Rings ⟨j,a⟩ := (C.changed g).charts a

theorem ratios {i j : Fin s} (g : Map K (p i) (p j)) : Filtered.Coordinates (C.space i) (C.space j) (C.res g) :=
  fun a b => (C.changed g).ratios a b (Sheaves.pivot a) (Sheaves.pivot_mem a)

variable (A : Cartan.Index (Fin s)) (hr : Filtered.Reflexive A) (ho : Filtered.Later A)
  (f : ∀ {i j}, A.below i j → Map K (p i) (p j))

def embedded : Filtered.Embedded (K := K) A C.Rings where
  refl := hr
  later := ho
  space := C.space
  quotient := C.quotient
  localized := C.localized
  smooth := C.smooth
  restriction h := ⟨C.res (f h),C.ratios (f h)⟩

theorem embedded_map {i j : Fin s} (h : A.below i j) (a : Face C.Size) :
    (C.embedded A hr ho f).map h a = C.res (f h) a :=
  Filtered.equal (C.space i) (C.quotient i) _ _
    (fun b => ((C.embedded A hr ho f).ratios h a b).trans ((C.ratios (f h) a b).symm))

theorem origin {n : ℕ} {D : Calculus K (Fin n)} (hD : Spread.Commuting D) :
    Mixed.Origin ((C.embedded A hr ho f).components.family.connection hD) :=
  (C.embedded A hr ho f).origin hD

end Common

section Pair

variable {K ι : Type} [Field K] [LinearOrder ι] [Fintype ι] {R : Fin 2 → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {p : ∀ j, ι → R j}
  (C : Common K p) (f : Map K (p 0) (p 1))

def Common.pair : Filtered.SmoothPair (K := K) C.Rings where
  space := C.space
  quotient := C.quotient
  localized := C.localized
  smooth := C.smooth
  pull := C.res f
  ratios := C.ratios f

theorem Common.relative {n : ℕ} {D : Calculus K (Fin n)} (hD : Spread.Commuting D) :
    Mixed.Origin ((C.pair f).family.connection hD) := (C.pair f).origin hD

end Pair

end SharpPeriods.SmoothProj.Pair
