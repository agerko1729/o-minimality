module

public import PeriodPurePlane.Charts

@[expose] public section

/-! # A normalized plane curve is covered by the two standard opens -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}

variable (𝒜:ℕ→ Submodule ℂ R) [GradedRing 𝒜]
    (s:Proj.Standard ℂ p 𝒜) (h:Presentation p F) (d:F.IsHomogeneous n) (g:aeval axis F=1)

include s in
omit [GradedRing 𝒜] in
theorem homogeneous (j):p j∈𝒜 1 := by
  rw [←s]
  exact ⟨X j,isHomogeneous_X _ _,aeval_X p _⟩

include h d g in
theorem irrelevant (I:Ideal R) (i:I.IsPrime) (a:p 0∈I) (b:p 1∈I) (j:Fin 3):p j∈I:=by
  fin_cases j
  · exact a
  · exact b
  let f:=Ideal.Quotient.mkₐ ℂ I
  let u:ℂ→ₐ[ℂ] R ⧸ I:=Algebra.ofId ℂ _
  have eq:(fun k=> f (p k))=(fun k=>f (p 2)*u (axis k)):=by
    funext k
    fin_cases k
    · change f (p 0)=f (p 2)*u 0
      rw [map_zero,mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr a
    · change f (p 1)=f (p 2)*u 0
      rw [map_zero,mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr b
    change f (p 2)=f (p 2)*u 1
    rw [map_one,mul_one]
  have k:=congrArg f h.zero
  rw [post,eq,scaling d,←post,g,map_one,mul_one,←map_pow,map_zero] at k
  exact i.mem_of_pow_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp k)

include s h d g in
theorem covered : Covered 𝒜 p 0 1:=by
  have e:=SmoothProj.original_cover p 𝒜 (homogeneous 𝒜 s) h.onto
  intro z
  have hz : z ∈ ⨆ j, AlgebraicGeometry.Proj.basicOpen 𝒜 (p j) := by rw [e];trivial
  obtain ⟨j,hj⟩:= TopologicalSpace.Opens.mem_iSup.mp hz
  rw [AlgebraicGeometry.Proj.mem_basicOpen] at hj
  rw [AlgebraicGeometry.Proj.mem_basicOpen,AlgebraicGeometry.Proj.mem_basicOpen]
  by_contra! t
  exact hj (irrelevant h d g _ z.isPrime t.1 t.2 j)

def atlas {m:ℕ} (v:F.IsHomogeneous (m+1)) :
    PureDuo.Two (space 𝒜) (reciprocal v g).u (reciprocal v g).v :=
  asymmetric 𝒜 p s (by decide) (covered 𝒜 s h v g) (charts v g h)

end SharpPeriods.PurePlane
