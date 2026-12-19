module

public import PeriodEmbeddings.LiftAtlas
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

/-!
# Compatible polynomial embeddings

At each intersection retain the generators
chosen there and those chosen on all its faces.
Nested intersections then have strictly
compatible ambient polynomial projections.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs
open scoped Classical

namespace SharpPeriods.Embeddings

variable {m : ℕ} {K : Type} [CommRing K]

structure Generators (A : Covering m K) where
  count : Index m → ℕ
  project : ∀ i, MvPolynomial (Fin (count i)) K →ₐ[K] A.ring i
  onto : ∀ i, Function.Surjective (project i)

def generators (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)] : Generators A := by
  have h (i : Index m) : ∃ n, ∃ f : MvPolynomial (Fin n) K →ₐ[K] A.ring i, Function.Surjective f := by
    obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp (inferInstance : Algebra.FiniteType K (A.ring i))
    let e := MvPolynomial.renameEquiv K (Fintype.equivFin ↥s).symm
    exact ⟨_,f.comp e.toAlgHom,hf.comp e.surjective⟩
  choose n f hf using h
  exact ⟨n,f,hf⟩

namespace Generators

variable {A : Covering m K} (P : Generators A) (i j l : Index m)

abbrev Face (i : Index m) := {t // Le t i}
abbrev Vars := Σ t : Face i, Fin (P.count t)
abbrev Ring := MvPolynomial (P.Vars i) K

def own (a : Fin (P.count i)) : P.Vars i := ⟨⟨i,le_rfl⟩,a⟩

def label (z : P.Vars i) : A.ring i := A.restrict _ i z.1.2 (P.project _ (MvPolynomial.X z.2))

def projection : P.Ring i →ₐ[K] A.ring i := MvPolynomial.aeval (P.label i)

theorem projection_own : (P.projection i).comp (MvPolynomial.rename (P.own i)) = P.project i := by
  apply MvPolynomial.algHom_ext
  intro a
  rw [AlgHom.comp_apply,MvPolynomial.rename_X,projection,MvPolynomial.aeval_X]
  simp only [label,own,A.id]
  rfl

theorem surjective : Function.Surjective (P.projection i) := by
  intro a
  obtain ⟨p,hp⟩ := P.onto i a
  exact ⟨MvPolynomial.rename (P.own i) p,(DFunLike.congr_fun (P.projection_own i) p).trans hp⟩

def raise (h : Le i j) (z : P.Vars i) : P.Vars j := ⟨⟨z.1.val,le_trans z.1.2 h⟩,z.2⟩

def polynomial (h : Le i j) : P.Ring i →ₐ[K] P.Ring j := MvPolynomial.rename (P.raise i j h)

theorem id : P.polynomial i i le_rfl = AlgHom.id K (P.Ring i) := by
  apply MvPolynomial.algHom_ext
  intro a
  rw [polynomial,MvPolynomial.rename_X]
  rfl

theorem comp (h : Le i j) (k : Le j l) :
    (P.polynomial j l k).comp (P.polynomial i j h) = P.polynomial i l (le_trans h k) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [polynomial,AlgHom.comp_apply,MvPolynomial.rename_X]
  rfl

theorem comm (h : Le i j) : (A.restrict i j h).comp (P.projection i) = (P.projection j).comp (P.polynomial i j h) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply,projection,polynomial,MvPolynomial.rename_X,MvPolynomial.aeval_X]
  exact DFunLike.congr_fun (A.comp a.1.val i j a.1.2 h) _

abbrev ambient : Covering m K where
  ring := P.Ring
  ideal i := (A.ideal i).comap (P.projection i)
  restrict := P.polynomial
  id := P.id
  comp := P.comp
  along i j h x hx := by
    change ((P.projection j).comp (P.polynomial i j h)) x ∈ A.ideal j
    rw [← P.comm]
    exact A.along i j h hx

def π : Hom P.ambient A := ⟨P.projection,P.comm,fun _ => le_rfl⟩

theorem closed : P.π.Closed := fun i => ⟨P.surjective i,rfl⟩

theorem smooth : Algebra.Smooth K (P.ambient.ring i) := by
  change Algebra.Smooth K (MvPolynomial (P.Vars i) K)
  constructor <;> infer_instance

end Generators
end SharpPeriods.Embeddings

end

/-!
## Lifting morphisms to the ambient spaces

A lift of the generators on each individual
intersection determines compatible lifts on
the full polynomial diagram.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs
open scoped Classical

namespace SharpPeriods.Embeddings.Generators

variable {m : ℕ} {K : Type} [CommRing K] {A B C : Covering m K}
    (P : Generators A) (i j : Index m) (f : Hom A B) (g : Hom C B) (hg : g.Closed)

def pick (a : Fin (P.count i)) := ((hg i).1 (f.map i (P.project i (MvPolynomial.X a)))).choose

theorem pick_eq (a : Fin (P.count i)) :
    g.map i (P.pick i f g hg a) = f.map i (P.project i (MvPolynomial.X a)) :=
  ((hg i).1 _).choose_spec

def sectionLabel (z : P.Vars i) : C.ring i := C.restrict _ i z.1.2 (P.pick _ f g hg z.2)

def sectionMap : P.Ring i →ₐ[K] C.ring i := MvPolynomial.aeval (P.sectionLabel i f g hg)

theorem section_comm (h : Le i j) :
    (C.restrict i j h).comp (P.sectionMap i f g hg) = (P.sectionMap j f g hg).comp (P.polynomial i j h) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply,sectionMap,polynomial,MvPolynomial.rename_X,MvPolynomial.aeval_X]
  exact DFunLike.congr_fun (C.comp a.1.val i j a.1.2 h) _

theorem section_π : (g.map i).comp (P.sectionMap i f g hg) = (f.map i).comp (P.projection i) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply,sectionMap,projection,MvPolynomial.aeval_X,sectionLabel,label]
  have h := DFunLike.congr_fun (g.comm _ i a.1.2) (P.pick _ f g hg a.2)
  simp only [AlgHom.comp_apply,pick_eq] at h
  exact h.symm.trans (DFunLike.congr_fun (f.comm _ i a.1.2) _)

def lift : Hom P.ambient C where
  map i := P.sectionMap i f g hg
  comm i j := P.section_comm i j f g hg
  along i x hx := by
    rw [(hg i).2]
    change ((g.map i).comp (P.sectionMap i f g hg)) x ∈ B.ideal i
    rw [section_π]
    exact f.along i hx

def change (Q : Generators A) : Hom P.ambient Q.ambient := P.lift (Hom.id A) Q.π Q.closed

theorem change_eq (Q : Generators A) (x : P.Ring i) :
    Q.projection i ((P.change Q).map i x) = P.projection i x :=
  DFunLike.congr_fun (P.section_π i (Hom.id A) Q.π Q.closed) x

theorem inverse (Q : Generators A) : ((Q.change P).comp (P.change Q)).Agrees (Hom.id _) := by
  intro i x
  change P.projection i ((Q.change P).map i ((P.change Q).map i x) - x) ∈ A.ideal i
  rw [map_sub,change_eq,change_eq,sub_self]
  exact (A.ideal i).zero_mem

section Complex

variable [Algebra ℂ K] [Algebra.FiniteType ℂ K]

instance : ∀ i, Algebra.FiniteType ℂ (P.ambient.ring i) := by
  intro i
  exact Algebra.FiniteType.trans (S := K) inferInstance (inferInstanceAs (Algebra.FiniteType K (P.Ring i)))

def coordinates : Frames P.ambient := frames _

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] {E : Layout A.cochains}
    {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family D U m} (H : A.Atlas E F)

def atlas : P.ambient.Atlas (layout P.ambient E.base P.coordinates) F :=
  (P.π.identical P.closed).atlas H P.coordinates

theorem chart_at (x : A.points i) : (P.atlas H).chart i (P.π.point i x) = H.chart i x :=
  (P.π.identical P.closed).matches H P.coordinates i x

end Complex
end SharpPeriods.Embeddings.Generators