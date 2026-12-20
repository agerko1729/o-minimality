module

public import PeriodDeligneProjectiveCurves
public import PeriodDeligneExceptional

@[expose] public section

/-!
# Intrinsic mixed structures on finite markings in any pure presentation
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}


abbrev Coh (A : Mark X) (k : ℕ) := Mixed (lattice (pair A) k)

structure Chart (A : Mark X) where
  Y : Space
  [pure : Pure Y]
  e : X ≅ Y
  U : Mark Y
  finite : U.Finite
  real : ∀ x,x∈A ↔ along e.hom x∈U
attribute [instance] Chart.pure

namespace Chart
variable (P : Chart A) (k : ℕ)
def iso := ofHomeomorph (Schemes.pointHomeo P.e) P.real
abbrev source := mixed P.finite k
abbrev linear := (DeligneStrata.induced P.iso k).dualMap
def result : Coh A k := DeligneTransport.identify (P.linear k).symm (P.source k)
  (DeligneTransport.back _ (DeligneStrata.agrees P.iso k))

theorem outgoing : (P.source k).Maps (P.result k) (pull k P.iso.hom) := by
  let e := (P.linear k).symm
  exact DeligneTransport.inverse e (P.result k).full
    (RationalHodge.agrees_fractions e (DeligneTransport.back _ (DeligneStrata.agrees P.iso k))) (P.source k)

theorem incoming : (P.result k).Maps (P.source k) (pull k P.iso.inv) :=
  DeligneTransport.identifies (P.linear k).symm _ _

theorem reflects {M : Coh A k} (h : (P.source k).Maps M (pull k P.iso.hom)) : M=P.result k := by
  have v := (P.linear k).surjective
  have w := P.outgoing k
  exact Mixed.independent (fun p => ((h.identifies v p).2.symm.trans (w.identifies v p).2).le)
    (fun p => ((h.identifies v p).1.symm.trans (w.identifies v p).1).le)
end Chart


end SharpPeriods.IntrinsicFibers
