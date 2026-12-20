module

public import PeriodDeligneSubflags
public import PeriodDeligneIntegralSystem
public import PeriodSaitoSubvariation

@[expose] public section

/-! # Recovering the original weight filtration in every integer degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubquotient
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

open DeligneStrata (Variation Structure F W)
open DeligneMorphism (Parallel)
open MixedFlags (rank)
variable {M:Structure P} {N:Structure Q}

open DeligneDescentFlags (Maps)
open DeligneSystems (Realized Admissible Span Identifies index)
open DeligneIntegralSystem (recover)
open DeligneSubflags (Sub)
variable {d l:ℕ}

variable (T:MixedFlags.System P l (index d)) (u:Identifies M d l T)
include u in
theorem span : Span M d l := by
  have b (x) : T.W 0 x=⊥ := T.graded.first x
  have t (x) : T.W (Fin.last l) x=⊤ := T.graded.last x
  rw [u.1] at b t
  exact ⟨b,t⟩

include u in
theorem original (x:Schemes.Point S) (n:ℤ) : SaitoDegree.original T x n=(M x).W n := by
  change (⨆(j:Fin l) (_:index d j.val≤n),T.W j.succ x)=_
  rw [u.1]
  have a (j:Fin l) : DeligneSystems.weights M d l j.succ x=(M x).W (index d j.val) := by
    change (M x).W (index d (j.val+1)-1)=_
    rw [show index d (j.val+1)-1=index d j.val by unfold index; omega]
  simp only [a]
  apply le_antisymm
  · exact iSup_le fun j => iSup_le fun p => (M x).up p
  have s := span T u
  by_cases p:n<d
  · exact ((M x).up (show n ≤ index d 0-1 by unfold index;omega)).trans ((s.1 x).le.trans bot_le)
  by_cases e:l=0
  · subst l
    exact le_top.trans ((s.2 x).ge.trans ((s.1 x).le.trans bot_le))
  let j : Fin l := ⟨min (n-d).toNat (l-1),by omega⟩
  have r : index d j.val≤n := by dsimp [index,j];omega
  apply le_iSup₂_of_le j r
  by_cases b:n ≤ index d j.val
  · exact (M x).up b
  rw [show index d j.val=index d l-1 by dsimp [index,j] at b ⊢;omega,s.2]
  exact le_top
include u in
theorem adapts {c m:ℕ} (U:MixedFlags.System Q m (index c)) (w:Identifies N c m U) (s:Maps f M N) :
    SaitoSubvariation.Maps f T U where
  rational x := (s x).rational
  weight x i := by rw [original T u,original U w];exact (s x).weight i
  hodge x j := by rw [u.2.1,w.2.1];exact (s x).hodge j

end SharpPeriods.DeligneSubquotient


end

/-! ## Transfer of both boundary conditions between identified systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubquotient
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

open DeligneStrata (Variation Structure F W)
open DeligneMorphism (Parallel)
open MixedFlags (rank)
variable {M:Structure P} {N:Structure Q}

open DeligneDescentFlags (Maps)
open DeligneSystems (Realized Admissible Span Identifies index)
open DeligneIntegralSystem (recover)
open DeligneSubflags (Sub)
variable {d l:ℕ}

theorem realizes (s:Admissible M d l) : Realized M d l := by
  obtain ⟨T,u,t⟩ := s
  exact ⟨T,u,fun a D => (t a D).1⟩

variable {c m:ℕ} (h:Maps f M N)
include h in
theorem pushes (s:f.Onto) (t:Admissible M d l) (v:Realized N c m) : Admissible N c m := by
  obtain ⟨T,u,a⟩ := t
  obtain ⟨U,w,b⟩ := v
  let D := PerversePeriods.canonical P 0
  refine ⟨U,w,fun j E => ⟨b j E,?_⟩⟩
  exact (SaitoSubvariation.both f T U (a 0 D).1 (b j E) (adapts f T u U w h)).2 s (a 0 D).2

include h in
theorem pulls (s:DeligneInjection.Into f) (t:Realized M d l) (v:Admissible N c m) : Admissible M d l := by
  obtain ⟨T,u,a⟩ := t
  obtain ⟨U,w,b⟩ := v
  let E := PerversePeriods.canonical Q 0
  refine ⟨T,u,fun j D => ⟨a j D,?_⟩⟩
  exact (SaitoSubvariation.both f T U (a j D) (b 0 E).1 (adapts f T u U w h)).1 s (b 0 E).2

end SharpPeriods.DeligneSubquotient


end

/-! ## The subquotient theorem for admissible mixed period systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSubquotient
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

open DeligneStrata (Variation Structure F W)
open DeligneMorphism (Parallel)
open MixedFlags (rank)
variable {M:Structure P} {N:Structure Q}

open DeligneDescentFlags (Maps)
open DeligneSystems (Realized Admissible Span Identifies index)
open DeligneIntegralSystem (recover)
open DeligneSubflags (Sub)
variable {d l:ℕ}

abbrev Has (M:Structure P) (d l:ℕ) := Variation M ∧ Realized M d l
abbrev Both (M:Structure P) (d l:ℕ) := Variation M ∧ Admissible M d l
variable {f}
theorem quotient (v:DeligneDescentFlags.Quotient f M N) (a:P.degree≤Q.degree) (s:Has M d l) : Has N d l := by
  obtain ⟨h,b⟩ := s
  have g := v.variation h a
  obtain ⟨w,t⟩ := recover h b
  exact ⟨g,DeligneGradedImage.realizes g ⟨v.bot _ w.1,v.top _ w.2⟩ (DeligneGradedImage.push f h g v.maps v.onto t)⟩
theorem sub (v:Sub f M N) (a:Q.degree≤P.degree) (s:Has N d l) : Has M d l := by
  obtain ⟨g,b⟩ := s
  have h := v.variation g a
  obtain ⟨w,t⟩ := recover g b
  exact ⟨h,DeligneGradedImage.realizes h ⟨v.bot _ w.1,v.top _ w.2⟩ (DeligneGradedImage.pull f h g v.maps v.into t)⟩
theorem quotientBoth (v:DeligneDescentFlags.Quotient f M N) (a:P.degree≤Q.degree) (s:Both M d l) : Both N d l := by
  obtain ⟨h,t⟩ := quotient v a ⟨s.1,realizes s.2⟩
  exact ⟨h,pushes f v.maps v.onto s.2 t⟩
theorem subBoth (v:Sub f M N) (a:Q.degree≤P.degree) (s:Both N d l) : Both M d l := by
  obtain ⟨h,t⟩ := sub v a ⟨s.1,realizes s.2⟩
  exact ⟨h,pulls f v.maps v.into t s.2⟩

structure Claims : Prop where
  quotient : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S} {f:BoundaryProjection.Map P Q}
    {M:Structure P} {N:Structure Q} {d l:ℕ},DeligneDescentFlags.Quotient f M N → P.degree≤Q.degree →
      (Has M d l → Has N d l) ∧ (Both M d l → Both N d l)
  sub : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S} {f:BoundaryProjection.Map P Q}
    {M:Structure P} {N:Structure Q} {d l:ℕ},Sub f M N → Q.degree≤P.degree →
      (Has N d l → Has M d l) ∧ (Both N d l → Both M d l)
theorem verified : Claims := ⟨fun v a => ⟨quotient v a,quotientBoth v a⟩,fun v a => ⟨sub v a,subBoth v a⟩⟩

end SharpPeriods.DeligneSubquotient
