module

public import PeriodRationalHodge.Uniform

@[expose] public section

/-!
# Rational graded polarizations on the unique algebraic realization
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricComparison HodgeBundles
open Hodge.Decomposition MixedComparison
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {D : Image P} {B : Bifiltered D.F depth} (z : Data P depth)

structure Conclusion : Prop where
  assumptions : RationalData z
  w : Weights z
  lattice : ∀ x i, Hodge.Full (Z z x i)
  rational : ∀ x i, fractions (Z z x i) = Q z x i
  real : ∀ x i, (z.2.H x i).conjugate = conjugate (lattice x i)
  along : ∀ {s t} (γ : Path s t) i,
    let f := act γ 1 γ.target w i
    Agrees f (Z z s i) (Z z t i) ∧ Agrees f (Q z s i) (Q z t i) ∧
    (∀ v, (z.2.H t i).conjugate (f v) = f ((z.2.H s i).conjugate v)) ∧
    ∀ a b, (z.2.H t i).B (f a) (f b) = (z.2.H s i).B a b
  integral : ∀ [CompactSpace S.left], ∃ a : ℕ, 0 < a ∧ ∀ x, Scaled z x a

variable {z}

theorem conclusion (w : Weights z) (r : RationalData z) : Conclusion z :=
  ⟨r,w,full w r,fraction_eq z,unique w r,fun γ i =>
    ⟨preserves_integral γ 1 γ.target w i,rationals γ 1 γ.target w i,
      intertwines γ 1 γ.target w i r,pairing γ 1 γ.target w i r⟩,uniform w r⟩

variable (D B) (d : ℤ) (m : Graded D.identify B)

def Carries (A : D.M ≅ (GeometricGlobal.image P d).M) :=
  let E := GeometricGlobal.image P d
  MixedGlobal.Carries D d B m A ∧
  ∃ B' : Bifiltered E.F depth, B'.shift = B.shift ∧ Preserves B B' A ∧
    ∃! m' : Graded E.identify B', data m' = data m ∧ Conclusion (data m')

theorem comparison (reg : AlgebraicBundle.RegularSingular D.F) (r : RationalData (data m)) :
    Conclusion (data m) ∧ ∃! A : D.M ≅ (GeometricGlobal.image P d).M, Carries D B d m A := by
  have h := conclusion (weights m) r
  obtain ⟨_,A,hA,u⟩ := MixedGlobal.canonical D d B m reg
  refine ⟨h,A,⟨hA,?_⟩,fun A' h' => u A' h'.1⟩
  obtain ⟨T,hs,ht,m',e,v⟩ := hA.2.1.2.2
  exact ⟨T,hs,ht,m',⟨e,e.symm ▸ h⟩,fun y hy => v y hy.1⟩

end SharpPeriods.RationalHodge
