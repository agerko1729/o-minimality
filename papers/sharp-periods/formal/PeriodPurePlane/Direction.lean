module

public import PeriodPurePlane.Cover

@[expose] public section

/-! # Existence of an exterior direction and an invertible linear change of coordinates -/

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

include d in
theorem direction (hF:F≠0) : ∃a b:ℂ,aeval ![a,b,1] F≠0:=by
  by_contra! t
  have k:F*X 2=0:=MvPolynomial.funext fun u=>by
    change aeval u (F*X 2)=aeval u (0:Poly)
    rw [map_mul,aeval_X,map_zero]
    by_cases e:u 2=0
    · rw [e,mul_zero]
    have v:u= ![u 2*(u 0/u 2),u 2*(u 1/u 2),u 2*1]:=by
      funext j;fin_cases j
      · exact (mul_div_cancel₀ _ e).symm
      · exact (mul_div_cancel₀ _ e).symm
      exact (mul_one _).symm
    rw [v,scaled _ _ _ _ d,t,mul_zero,zero_mul]
  exact mul_ne_zero hF (X_ne_zero _) k

def tilt (a b:ℂ) (u:V A) : V A:= ![u 0+a • u 2,u 1+b • u 2,u 2]

theorem undo (a b:ℂ) (u:V A):tilt a b (tilt (-a) (-b) u)=u:=by
  funext k;fin_cases k
  · change u 0+(-a) • u 2 + a • u 2=u 0
    rw [neg_smul,add_assoc,neg_add_cancel,add_zero]
  · change u 1+(-b) • u 2 + b • u 2=u 1
    rw [neg_smul,add_assoc,neg_add_cancel,add_zero]
  rfl

abbrev transform (a b:ℂ) : Poly→ₐ[ℂ] Poly:=aeval (tilt a b (X:V Poly))

theorem move (a b:ℂ) (u:V A) (G:Poly) : aeval u (transform a b G)=aeval (tilt a b u) G:=by
  rw [post]
  congr 2
  funext j;fin_cases j <;>simp [tilt]

theorem reverse (a b:ℂ) (G:Poly):transform (-a) (-b) (transform a b G)=G := by
  rw [move,undo];simp

def rotate (a b:ℂ):Poly≃ₐ[ℂ]Poly:=
  AlgEquiv.ofAlgHom (transform a b) (transform (-a) (-b))
    (AlgHom.ext fun G=>by simpa only [neg_neg,AlgHom.comp_apply,AlgHom.id_apply] using reverse (-a) (-b) G)
    (AlgHom.ext fun G=>reverse _ _ _)

include d in
theorem preserves (a b:ℂ):(transform a b F).IsHomogeneous n:=by
  have v:∀j,(tilt a b (X:V Poly) j).IsHomogeneous 1:=by
    let S:=homogeneousSubmodule (Fin 3) ℂ 1
    have x (i):X i∈S:=isHomogeneous_X _ _
    intro j;fin_cases j
    · exact S.add_mem (x 0) (S.smul_mem a (x 2))
    · exact S.add_mem (x 1) (S.smul_mem b (x 2))
    exact x 2
  simpa only [one_mul] using d.aeval _ v

end SharpPeriods.PurePlane
