module

public import PeriodPurePlane.Direction

@[expose] public section

/-! # Projection from an exterior point gives a monic cover for every plane equation -/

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

omit [GradedRing 𝒜] in
theorem homTilt (a b:ℂ) (u:∀j,p j∈𝒜 1) (j):tilt a b p j∈𝒜 1:=by
  fin_cases j
  · exact (𝒜 1).add_mem (u 0) ((𝒜 1).smul_mem a (u 2))
  · exact (𝒜 1).add_mem (u 1) ((𝒜 1).smul_mem b (u 2))
  exact u 2

include h in
theorem tilted (a b:ℂ) (u:ℂ) (t:u≠0):
    Presentation (tilt (-a) (-b) p) (u • transform a b F) where
  onto r:=by
    obtain ⟨G,e⟩:=h.onto r
    refine ⟨transform a b G,?_⟩
    change aeval (tilt (-a) (-b) p) (transform a b G)=r
    rw [move,undo];exact e
  equation G:=by
    rw [←move,h.equation,Algebra.smul_def,((isUnit_iff_ne_zero.mpr t).map (algebraMap ℂ Poly)).mul_left_dvd]
    constructor
    · intro v
      have k:=map_dvd (transform a b) v
      rwa [show transform a b (transform (-a) (-b) G)=G by simpa only [neg_neg] using reverse (-a) (-b) G] at k
    intro v
    have k:=map_dvd (transform (-a) (-b)) v
    rwa [reverse] at k

include h d s in
theorem normalize (hne:F≠0):
    ∃(q:V R) (G:Poly), Proj.Standard ℂ q 𝒜 ∧ Presentation q G ∧ G.IsHomogeneous n ∧ aeval axis G=1:=by
  obtain ⟨a,b,t⟩:=direction d hne
  let c:ℂ:=aeval ![a,b,1] F
  have v:=tilted h a b c⁻¹ (inv_ne_zero t)
  refine ⟨_,_,Proj.standard ℂ _ _ (homTilt 𝒜 _ _ (homogeneous 𝒜 s)) v.onto,v,
      (homogeneousSubmodule _ _ _).smul_mem _ (preserves d a b),?_⟩
  rw [map_smul,move,show tilt a b axis= ![a,b,1] by funext j;fin_cases j <;>simp [tilt,axis],smul_eq_mul]
  exact inv_mul_cancel₀ t

include h s in
theorem presented {m:ℕ} (d:F.IsHomogeneous (m+1)) (hne:F≠0) :
    ∃H:PureMonic.Data m 1,Nonempty (PureDuo.Two (space 𝒜) H.u H.v):=by
  obtain ⟨q,G,u,v,k,l⟩:=normalize 𝒜 s h d hne
  exact ⟨_,⟨atlas 𝒜 u v l k⟩⟩

end SharpPeriods.PurePlane
