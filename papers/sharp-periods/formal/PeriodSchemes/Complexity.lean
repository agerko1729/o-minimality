module

public import PeriodSchemes.Transfer
public import PeriodCech.ComplexInput

@[expose] public section

/-!
# Finite complexity of the extracted complex gluing data
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Sphere (CSpace)
open Cech (ComplexMap)
open Cycles.Size

private theorem finite_map {n p : ℕ} {S : Set (CSpace n)} {T : Set (CSpace p)}
    (P : ComplexMap S T) : ∃ b, ∀ d ≥ b, P.Bounded d := by
  obtain ⟨r,hr⟩ := Finite.exists_le (fun z : Fin P.count × Fin p => ((P.piece z.1).num z.2).totalDegree)
  obtain ⟨s,hs⟩ := Finite.exists_le (fun i => (P.piece i).den.totalDegree)
  exact ⟨P.count+r+s,fun d hd => ⟨by omega,fun i j => (hr (i,j)).trans (by omega),
    fun i => (hs i).trans (by omega)⟩⟩

namespace Frame

variable {X Y : Space} {m : ℕ} {C : Cover X m} (E : Frame C)
  {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K)
  (f : Y ⟶ X) [IsClosedImmersion f.left] {U : Set B.Ambient}

/-- Finite complexity follows from the coordinate rings, without
affineness of the intersections or assumptions on the sizes of
the coefficients. -/
theorem bounded (k : ℕ) {d : ℕ} (hg : Volumes.Signs U d) :
    ∃ b, ∀ N ≥ b, (E.complex p B f).Bounded U k N 0 := by
  let A := E.complex p B f
  choose a ha using fun i => values_constructible (E i) ⊥
  choose b hb using fun i => values_constructible (E i) (sectionCut f (C.chart i).enter).some.ideal
  choose c hc using fun i => finite_map (A.param i)
  choose l hl using fun i j => finite_map (A.change i j)
  obtain ⟨u,hu⟩ := Finite.exists_le (fun i => B.number + A.dim i + a i + b i + c i)
  obtain ⟨v,hv⟩ := Finite.exists_le (fun z : Fin m × Fin m => l z.1 z.2)
  refine ⟨d+k+m+B.number+u+v,fun N hN => ?_⟩
  have h : N ≤ height N 0 := Fits.start le_rfl
  exact ⟨Fits.start (by omega),Fits.start (by omega),Fits.start (by omega),
    fun i => Fits.start (show B.number + A.dim i ≤ N by have := hu i; omega),
    Triangulating.Low.of_signs hg (Fits.start (by omega)),
    fun i => (ha i).mono (by have := hu i; omega),fun i => (hb i).mono (by have := hu i; omega),
    fun i => hc i _ (by have := hu i; omega),fun i j => hl i j _ ((hv (i,j)).trans (by omega))⟩

end Frame
end SharpPeriods.Schemes
