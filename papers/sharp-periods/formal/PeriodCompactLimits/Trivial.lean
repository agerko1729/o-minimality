module

public import PeriodCompactLimits.Reality
public import PeriodAdmissibleGraded

@[expose] public section

/-!
# Trivial local monodromy and vanishing normalized residues
-/

noncomputable section

namespace SharpPeriods.CompactLimits

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open CompactRows (Motion High value Extends Move line Regular)
open HodgeWeights (Flag)
open BoundaryInvariance (Frame)
open Matrix
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)
  {ι : Type} [Fintype ι] (b : ι → Sect P) (B : Motion P X n)
  {e : ℕ} {he : 0<e} (Q : u.Chart he {0})



open DeligneStrata (Structure)
open DeligneSystems (Admissible Realized Identifies index)
variable (M : Structure P)

namespace Model
variable {b B M} (a : Model b B M)
include a
theorem deck : u.Y.M=1 := by
  have t (i : ι) : ∃ s,0≤s ∧ ∀ z,High z s → value u (b i) z ᵥ* u.Y.M=value u (b i) z := by
    obtain ⟨r,h⟩ := a.continuation u i
    exact CompactRows.fixed u B h
  obtain ⟨s,p,t⟩ := simultaneous t
  obtain ⟨z,h⟩ := CompactRows.mark s
  let m : Path z (z+1) :=
    { toFun := fun t => z+(t.val:ℂ)
      continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
      source' := by simp
      target' := by simp }
  have k : RelativeBetti.Monodromy.upper m := by
    intro j
    change 0<(z+(j.val:ℂ)).im
    simpa using p.trans_lt h
  let γ := BoundaryTransport.loop D u.C u.A u.Y m k
  let F := u.cover.b z
  have j (v : Vec u.C.r) : Move P γ (F (v ᵥ* u.Y.M))=F v :=
    BoundaryTransport.cohomology _ _ m k v
  have g (i : ι) : Move P γ (b i _)=b i _ := by
    have l := j (value u (b i) z)
    have w : F (value u (b i) z)=b i _ := F.apply_symm_apply _
    rw [t z h i,w] at l
    exact l
  apply ext_iff_vecMul.mpr
  intro v
  rw [vecMul_one]
  exact F.injective ((a.fixes γ g _).symm.trans (j v))

theorem residue : Q.B=0 := by
  apply ext_iff_vecMul.mpr
  intro v
  rw [vecMul_zero]
  exact (CompactRows.covered Q (show v ᵥ* u.Y.M=v by rw [a.deck u,vecMul_one])).1

theorem relative {l : ℕ} {k : ℕ → ℤ} (T : MixedFlags.System P l k) (h : MixedFlags.Accepted T D) :
    ∃ M,BoundaryTransport.R D u.C u.A u.Y T Q M := by
  have t : Q.B.vecMulLinear=0 := by rw [a.residue u Q];exact LinearMap.ext fun v => vecMul_zero v
  exact ⟨_,AdmissibleGraded.relative (BoundaryConnection.chain T D h _ _ Q) (AdmissibleGraded.simple t)⟩
end Model

end SharpPeriods.CompactLimits
