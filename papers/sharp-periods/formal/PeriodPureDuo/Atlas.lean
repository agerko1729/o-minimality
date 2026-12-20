module

public import PeriodPureDuo.Rows

@[expose] public section

/-! # Scheme-theoretic coordinates on a cover by two affine opens -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureDuo
open PureAtlas (names_w names_e names_j coordinates coordinates_eq fromPoint square absolute)
open Schemes

open PureSpan
variable {X Y : Space} {S:Type} [CommRing S] [Algebra ℂ S] {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]

/-- An affine presentation by two opens with the given transition
homomorphisms. All range conditions use scheme points. -/
structure Two (X : Space) (f : R →ₐ[ℂ] L) (g : S →ₐ[ℂ] L) where
  l : affine R ⟶ X
  r : affine S ⟶ X
  o : affine L ⟶ X
  [lo : IsOpenImmersion l.left]
  [ro : IsOpenImmersion r.left]
  [oo : IsOpenImmersion o.left]
  covered : ∀x : X.left, x ∈ range l.left ∨ x ∈ range r.left
  joint : range o.left = range l.left ∩ range r.left
  wl : specMap f ≫ l = o
  wr : specMap g ≫ r = o

attribute [instance] Two.lo Two.ro Two.oo

namespace Two
variable {f : R →ₐ[ℂ] L} {g : S →ₐ[ℂ] L} (A : Two X f g)
def cover : Cover X 2 where
  chart := ![⟨.of R,A.l⟩,⟨.of S,A.r⟩]
  covers x := (A.covered x).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)

theorem w_range : range A.l.left = A.cover.sectionAt (names west) := by
  ext x
  rw [names_w]
  change _ ↔ x ∈ A.cover.sectionAt {0}
  rw [Cover.mem_section]
  simp [cover,Chart.support]
  rfl

theorem e_range : range A.r.left = A.cover.sectionAt (names east) := by
  ext x
  rw [names_e]
  change _ ↔ x ∈ A.cover.sectionAt {1}
  rw [Cover.mem_section]
  simp [cover,Chart.support]
  rfl

theorem j_range : range A.o.left = A.cover.sectionAt (names PureSpan.joint) := by
  rw [A.joint,names_j]
  ext x
  change _ ↔ x ∈ A.cover.sectionAt {0,1}
  rw [Cover.mem_section]
  simp [cover,Chart.support]
  rfl

def ofIso (e : X ≅ Y) : Two Y f g where
  l := A.l ≫ e.hom
  r := A.r ≫ e.hom
  o := A.o ≫ e.hom
  lo := inferInstanceAs (IsOpenImmersion (A.l.left ≫ e.hom.left))
  ro := inferInstanceAs (IsOpenImmersion (A.r.left ≫ e.hom.left))
  oo := inferInstanceAs (IsOpenImmersion (A.o.left ≫ e.hom.left))
  covered x := by
    obtain ⟨y,rfl⟩ := e.hom.left.surjective x
    rcases A.covered y with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact Or.inl ⟨w,rfl⟩
    exact Or.inr ⟨w,rfl⟩
  joint := by
    change range (e.hom.left ∘ A.o.left) = range (e.hom.left ∘ A.l.left) ∩ range (e.hom.left ∘ A.r.left)
    rw [range_comp,range_comp,range_comp,A.joint,image_inter e.hom.left.isEmbedding.injective]
  wl := by rw [←Category.assoc,A.wl]
  wr := by rw [←Category.assoc,A.wr]


variable {b:Y⟶X} (p:X⟶affine ℂ) [IsEmpty Y.left] (U:Regions A.cover b)
def charts : Charts (U.covering p) f g := by
  let w := coordinates (U west) A.l (by simp [Schemes.relative]) A.w_range
  let e := coordinates (U east) A.r (by simp [Schemes.relative]) A.e_range
  let j := coordinates (U PureSpan.joint) A.o (by simp [Schemes.relative]) A.j_range
  have hw : specMap w.toAlgHom ≫ (U west).into = A.l := coordinates_eq ..
  have he : specMap e.toAlgHom ≫ (U east).into = A.r := coordinates_eq ..
  have hj : specMap j.toAlgHom ≫ (U PureSpan.joint).into = A.o := coordinates_eq ..
  refine ⟨fromPoint U p _ w,fromPoint U p _ e,fromPoint U p _ j,?_,?_,absolute U p⟩
  · have eq := DFunLike.congr_fun (square U w j wj_le f (by rw [hw,hj,A.wl]))
    let _ := (U.covering p).alg west
    exact AlgHom.ext fun a => eq a
  have eq := DFunLike.congr_fun (square U e j ej_le g (by rw [he,hj,A.wr]))
  let _ := (U.covering p).alg east
  exact AlgHom.ext fun a => eq a

end Two
namespace Two
variable {f:R→ₐ[ℂ] L} {g:S→ₐ[ℂ] L} (A:Two X f g)

def opens : Scheme.OpenCover X.left where
  I₀ := Fin 2
  X i := (affine (A.cover.chart i).ring).left
  f i := (A.cover.chart i).enter.left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨A.cover.covers,fun _=>inferInstance⟩

include A in
theorem smooth (n:ℕ) [SmoothOfRelativeDimension n (affine R).hom] [SmoothOfRelativeDimension n (affine S).hom] :
    SmoothOfRelativeDimension n X.hom := by
  have : ∀i,IsAffine (A.opens.X i) := fun _ => inferInstanceAs (IsAffine (Spec (.of _)))
  refine HasRingHomProperty.of_source_openCover (P:=@SmoothOfRelativeDimension n)
    A.opens fun b => ?_
  apply (HasRingHomProperty.iff_of_isAffine (P:=@SmoothOfRelativeDimension n)).mp
  change Fin 2 at b
  change SmoothOfRelativeDimension n ((A.cover.chart b).enter.left ≫ X.hom)
  rw [Over.w]
  fin_cases b
  · exact inferInstanceAs (SmoothOfRelativeDimension n (affine R).hom)
  exact inferInstanceAs (SmoothOfRelativeDimension n (affine S).hom)

end Two
end SharpPeriods.PureDuo
