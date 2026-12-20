module

public import PeriodDeligneGradedMap
public import PeriodDeligneDescentFlags
public import PeriodDeligneProportional

@[expose] public section

/-! # Orthogonal projection commutes with parallel transport -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedImage
open DeligneGradedMap (Descends Perp Restricts)
open DeligneMinimal (Proportional)
open FiniteHodge (Bil)

section
variable {V U E T:Type} [AddCommGroup V] [AddCommGroup U] [AddCommGroup E] [AddCommGroup T]
  [Module ℂ V] [Module ℂ U] [Module ℂ E] [Module ℂ T]
  {A:Bil V} {B:Bil U} {C:Bil E} {D:Bil T} {f:V→ₗ[ℂ]U} {g:E→ₗ[ℂ]T}
  (m:V≃ₗ[ℂ]E) (n:U≃ₗ[ℂ]T) (q:∀x,g (m x)=n (f x))
include q in
theorem forward (s:Proportional A C m) (h:Descends A B f) (k:Descends C D g) : Proportional B D n := by
  obtain ⟨a,ha,ea⟩ := h.pairing
  obtain ⟨b,hb,eb⟩ := k.pairing
  obtain ⟨c,hc,ec⟩ := s
  have u (x) (p:Perp A f x) : Perp C g (m x) := by
    intro y hy
    obtain ⟨y,rfl⟩ := m.surjective y
    have e : f y=0 := n.injective ((q y).symm.trans (hy.trans (map_zero n).symm))
    rw [ec,p y e,mul_zero]
  refine ⟨b*c/a,div_ne_zero (mul_ne_zero hb hc) ha,fun x y => ?_⟩
  obtain ⟨x,hx,rfl⟩ := h.hits x
  obtain ⟨y,hy,rfl⟩ := h.hits y
  rw [←q,←q,eb _ _ (u x hx) (u y hy),ec,ea _ _ hx hy,←mul_assoc,←mul_assoc,div_mul_cancel₀ _ ha]
include q in
theorem backward (s:Proportional B D n) (h:Restricts A B f) (k:Restricts C D g) : Proportional A C m := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  obtain ⟨c,hc,ec⟩ := s
  refine ⟨b*c/a,div_ne_zero (mul_ne_zero hb hc) ha,fun x y => ?_⟩
  rw [eb,q,q,ec,ea,←mul_assoc,←mul_assoc,div_mul_cancel₀ _ ha]
end
end SharpPeriods.DeligneGradedImage


end

/-! ## Transport on the relative integral grades -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedImage
open DeligneGradedMap (Descends Perp Restricts)
open DeligneMinimal (Proportional)
open FiniteHodge (Bil)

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

open DeligneSystems (slot depth act At space Layers Span)
open DeligneDescentFlags (Maps)
variable {d l:ℕ} (h:Variation M) (g:Variation N)

def Lines (v:Variation M) (d l:ℕ) := ∃C:Layers M d l,DeligneProportional.Line v C
variable (u:Maps f M N)
abbrev project (x:Schemes.Point S) (j:Fin l) : space M d x j→ₗ[ℂ]space N d x j :=
  DeligneGradedMap.map (u x) (slot d l j.castSucc) (slot d l j.succ)
theorem commute {x y:Schemes.Point S} (γ:Path x y) (j:Fin l) (v:space M d x j) :
    project f u y j (act h γ j v)=act g γ j (project f u x j v) := by
  obtain ⟨v,rfl⟩ := (RationalHodge.low _ _).mkQ_surjective v
  let a := RationalHodge.restrict (DeligneSystems.travel (P:=P) γ) (DeligneSystems.moves (d:=d) h γ j.succ)
  let b := RationalHodge.restrict (DeligneSystems.travel (P:=Q) γ) (DeligneSystems.moves (d:=d) g γ j.succ)
  let t := fun z => DeligneGradedMap.step (u z) (slot d l j.succ)
  have e : t y (a v)=b (t x v) := Subtype.ext (f.move γ v.val)
  exact congrArg (DeligneGradedMap.pr (N y) (slot d l j.castSucc) (slot d l j.succ)) e

theorem low (j:Fin l) : slot d l j.castSucc=(depth d l j:ℤ)-1 := by
  unfold slot depth DeligneSystems.index;rw [Nat.cast_add];rfl
theorem high (j:Fin l) : slot d l j.succ=depth d l j := by
  change (d:ℤ)+(j.val+1:ℕ)-1=↑(d+j.val);omega

include u in
theorem push (v:f.Onto) (s:Lines h d l) : Lines g d l := by
  obtain ⟨C,e⟩ := s
  have a (x) (j:Fin l) : ∃D:At N d l x j,Descends (C x j).H.B D.H.B (project (d:=d) f u x j) :=
    DeligneGradedMap.descends (u x) _ _ _ (low (d:=d) j) (high (d:=d) j) (C x j) (v x) (g.effective x)
  choose D b using a
  exact ⟨D,fun j x y γ => forward _ _ (commute f h g u γ j) (e _ _ _ γ) (b x j) (b y j)⟩
include u in
theorem pull (v:∀x,Injective (f.field x)) (s:Lines g d l) : Lines h d l := by
  obtain ⟨D,e⟩ := s
  have a (x) (j:Fin l) : ∃C:At M d l x j,Restricts C.H.B (D x j).H.B (project (d:=d) f u x j) :=
    DeligneGradedMap.restricts (u x) _ _ _ (low (d:=d) j) (high (d:=d) j) (D x j) (v x) (h.effective x)
  choose C b using a
  exact ⟨C,fun j x y γ => backward _ _ (commute f h g u γ j) (e _ _ _ γ) (b x j) (b y j)⟩

end SharpPeriods.DeligneGradedImage


end

/-! ## Normalization and integration in any regular realization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedImage
open DeligneGradedMap (Descends Perp Restricts)
open DeligneMinimal (Proportional)
open FiniteHodge (Bil)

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

open DeligneSystems (slot depth act At space Layers Span)
open DeligneDescentFlags (Maps)
variable {d l:ℕ} (h:Variation M) (g:Variation N)

theorem realizes (s:Span M d l) (v:Lines h d l) : DeligneSystems.Realized M d l :=
  DeligneProportional.realizes h v.choose s v.choose_spec

structure Claims : Prop where
  lines : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S} (f:BoundaryProjection.Map P Q)
    {M:Structure P} {N:Structure Q} {d l:ℕ} (h:Variation M) (g:Variation N),Maps f M N →
      (f.Onto → Lines h d l → Lines g d l) ∧
      ((∀x,Injective (f.field x)) → Lines g d l → Lines h d l)
  realize : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P} {d l:ℕ} (h:Variation M),
    Span M d l → Lines h d l → DeligneSystems.Realized M d l
theorem verified : Claims := ⟨fun f _ _ _ _ h g s => ⟨push f h g s,pull f h g s⟩,@realizes⟩

end SharpPeriods.DeligneGradedImage
