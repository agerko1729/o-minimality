module

public import PeriodRelativeBettiBaseChange.Scalar
public import PeriodRelativeBettiBaseChange.Full
public import PeriodRelativeBettiBaseChange.Generic
public import PeriodRelativeBettiPerverse.Strata

@[expose] public section

/-!
# On smooth strata the original proper direct images restrict to the shifted Betti systems
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes Set Topology
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Node S) (u : T ⟶ S)

abbrev originalQ : Perverse.D ℚ (Image.space T) := (pullQ u).mapDerivedCategory.obj (Perverse.imageQ A.p A.i)
abbrev originalC : Perverse.D ℂ (Image.space T) := (pullC u).mapDerivedCategory.obj (Perverse.imageC A.p A.i)

def baseQ (h : Computes A u) : originalQ A u ≅ Perverse.imageQ (A.change u).p (A.change u).i :=
  Lift.full (pullQ u) (model A) ≪≫ DerivedCategory.Plus.ι.mapIso (@asIso _ _ _ _ _ (derived_iso A u h))

def baseC (h : Computes A u) : originalC A u ≅ Perverse.imageC (A.change u).p (A.change u).i :=
  Lift.full (pullC u) (Rational.schemeC A.p A.i) ≪≫ DerivedCategory.Plus.ι.mapIso (@asIso _ _ _ _ _ (complex_iso A u h))

def Identifies (n d : ℕ) :=
  ∃ (a : Perverse.Range (originalQ A u) n) (b : Perverse.Range (originalC A u) n),
    (∀ k : ℕ, Nonempty (a.image d ((k:ℤ)+d) ≅ (Perverse.place ℚ (Image.space T) d).obj (LocalSystem.localSystem (A.change u).space k)) ∧
      Nonempty (b.image d ((k:ℤ)+d) ≅ (Perverse.place ℂ (Image.space T) d).obj ((A.change u).space.rule k).sheaf) ∧
      Nonempty ((Perverse.derivedExtension (Image.space T)).obj (a.image d ((k:ℤ)+d)) ≅ b.image d ((k:ℤ)+d))) ∧
    (∀ j : ℤ, j < d ∨ (n : ℤ) + d ≤ j → IsZero (a.image d j) ∧ IsZero (b.image d j))

theorem identifies (h : Computes A u) {n d : ℕ}
    (ha : Perverse.Identifies (A.change u).p (A.change u).i n d) : Identifies A u n d := by
  obtain ⟨_,q,c,hg,_⟩ := ha
  refine ⟨PerverseLift.carry (baseQ A u h) q,PerverseLift.carry (baseC A u h) c,?_,
    fun _ hj => ⟨Perverse.Range.vanish _ _ _ hj,Perverse.Range.vanish _ _ _ hj⟩⟩
  intro k
  obtain ⟨⟨e⟩,⟨w⟩,⟨f⟩⟩ := hg k
  let t := PerverseLift.lift (baseQ A u h) q d (k+d)
  let v := PerverseLift.lift (baseC A u h) c d (k+d)
  exact ⟨⟨t ≪≫ e⟩,⟨v ≪≫ w⟩,⟨(Perverse.derivedExtension _).mapIso t ≪≫ f ≪≫ v.symm⟩⟩

variable {I : Type} [Finite I] (P : I → Node S)

omit [Finite I] in
theorem generic_computes (hu : ∀ x, Schemes.origin (along u x) ∈ generic P) (i : I) : Computes (P i) u :=
  fun n x => (generic_iso u P i n x (hu x)).2

theorem generic_both : ∃ D : Set S.left, IsOpen D ∧ Dense D ∧ ∀ (V : Space) [LocallyOfFiniteType V.hom]
    [CompactSpace V.left] (g : V ⟶ S), (∀ x,Schemes.origin (along g x) ∈ D) → ∀ i,
      IsIso (derived (P i) g) ∧ IsIso (derivedC (P i) g) :=
  ⟨generic P,generic_open P,generic_dense P,fun _ _ _ g hg i => both _ _ (generic_computes g P hg i)⟩

def Conclusion := ∃ (n : ℕ) (D : Geometric.Partition S univ), ∀ V ∈ D.pieces,
    ∃ d, SmoothOfRelativeDimension d V.space.hom ∧ ∀ i, Identifies (P i) V.enter n d ∧
      ∀ (B : Space) [LocallyOfFiniteType B.hom] [CompactSpace B.left] (v : B ⟶ S), range v.left ⊆ V.support →
        ∀ e, Identifies (P i) v n e

theorem strata [CompactSpace S.left] [∀ i, IsProper (P i).p.left] : Conclusion P := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨n,hb⟩ := Degrees.finite_bound
    (fun i k => ∀ x,Subsingleton (Schemes.betti (P i).p (P i).i x k)) (fun i => by
      obtain ⟨a,ha⟩ := Degrees.bound (P i).p (P i).i
      exact ⟨a,fun k h x => ha x k h⟩)
  have hn (i) : Perverse.BoundedBy (P i).p (P i).i n := fun x k hk => hb i k hk x
  obtain ⟨D,hD⟩ := Perverse.partition ⊤ (Geometric.Selectable.many Finset.univ fun i _ => Geometric.selectable (P i).p (P i).i)
  refine ⟨n,D,fun V hV => ?_⟩
  obtain ⟨⟨d,hd⟩,h⟩ := hD V hV
  refine ⟨d,hd,fun i => ?_⟩
  have hc := h i (Finset.mem_univ i)
  exact ⟨identifies _ _ (proper_computes _ _) (Perverse.change _ _ (hn i) _ hc Subset.rfl _),
    fun _ _ _ v hv e => identifies _ v (proper_computes _ v) (Perverse.change _ _ (hn i) v hc hv e)⟩

end SharpPeriods.RelativeBetti.BaseChange
