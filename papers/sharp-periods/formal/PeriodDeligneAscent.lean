module

public import PeriodDeligneFiberSystems

@[expose] public section

/-! # Admissibility pulls back along any rational identification of geometric fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAscent
open CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneStrata (Structure)
open DeligneSystems (Admissible Identifies index)
open MixedInverseImage (Rational)
open BoundaryMaps (Matches)
open MixedLanguage (extract)
open PerverseMorphisms (Flags)
open scoped Schemes
variable {S T : Space} [Smooth S.hom] [Smooth T.hom] {P:Pair S} {Q:Pair T}
    {f:T⟶S} {C:GeometricComparison.Compatible P Q f} {M:Structure P} {N:Structure Q}
    (a:SaitoDescent.Maps C M N) (r:Rational C) {d l:ℕ}
include a r in
theorem lift {v w:ℤ} {D:PerversePeriods.Realization P v} (E:PerversePeriods.Realization Q w)
    {U:MixedFlags.System P l (index d)} (t:Identifies M d l U) (hd:MixedFlags.Accepted U D) :
    ∃V:MixedFlags.System Q l (index d),Identifies N d l V ∧ MixedFlags.Accepted V E := by
  let B:=MixedFlags.moduleFlags U D hd
  obtain ⟨_,⟨_,g,_⟩,_⟩ := MixedInverseImage.comparison C D.image E.image D.regular E.regular
  obtain ⟨Z,hZ,_,p,hp,_⟩ := (g B.steps).2 B.graded
  have hz : MixedStrictness.Indexed E.image Z (index d) :=
    ⟨U.increasing,fun j=>by rw [MixedStrictness.weightOf,hZ.shift];exact B.indexed.2 j⟩
  let A:Flags E l (index d):=⟨B.depth,Z,p,hp.2.1 r B.rational,hz⟩
  have hh : extract D B=U := MixedLanguage.recover U D hd
  have he : Matches C U (extract E A) := by
    rw [←hh]
    exact ⟨fun p x=>hZ.G p x,fun j x=>hZ.W j x⟩
  unfold Matches at he
  rw [t.1,t.2.1] at he
  refine ⟨extract E A,⟨?_,?_,?_,?_⟩,MixedLanguage.accept E A⟩
  · exact funext fun j=>funext fun x => (he.2 j x).trans ((a.steps _).1 x).symm
  · exact funext fun j=>funext fun x => (he.1 j x).trans ((a.steps _).2 x).symm
  · exact (congrArg MixedFlags.System.n hh).trans t.2.2.1
  exact hZ.shift.trans ((congrArg MixedFlags.System.a hh).trans t.2.2.2)

include a r in
theorem pull (u:Admissible M d l) : Admissible N d l := by
  obtain ⟨U,t,b⟩:=u
  let D:=PerversePeriods.canonical P 0
  obtain ⟨hd,hb⟩:=b _ D
  obtain ⟨V,k,_⟩:=lift a r (PerversePeriods.canonical Q 0) t hd
  refine ⟨V,k,fun _ E=>?_⟩
  obtain ⟨R,s,hg⟩:=lift a r E t hd
  have j : MixedFlags.Accepted V E := by
    unfold MixedFlags.Accepted at hg ⊢
    rw [s.1,s.2.1] at hg
    rw [k.1,k.2.1]
    exact hg
  exact ⟨j,BoundaryMaps.ascends C hd j (a.flags t k) hb⟩

def Claims:=∀{S T:Space} [Smooth S.hom] [Smooth T.hom] {P:Pair S} {Q:Pair T}
    {f:T⟶S} {C:GeometricComparison.Compatible P Q f} {M:Structure P} {N:Structure Q},
    SaitoDescent.Maps C M N → Rational C → ∀ {d l:ℕ},Admissible M d l → Admissible N d l
theorem verified:Claims:=@pull

end SharpPeriods.DeligneAscent
