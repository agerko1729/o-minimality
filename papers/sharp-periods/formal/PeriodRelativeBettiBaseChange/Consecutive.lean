module

public import PeriodRelativeBettiBaseChange.Sequence
public import PeriodRelativeBettiBaseChange.Bounded
public import PeriodRelativeBettiExact.Strata

@[expose] public section

/-!
# A single algebraic stratification and an exact comparison for all original proper arrows
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes Set
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

namespace OriginalLES

variable {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
    (u : T ⟶ S) (A : Triple S) (h : ComputesAll u A) {l : (A.change u).Stable}
    {d : ℤ} (D : (A.change u).System l d) (j : Degree)

abbrev extend := Perverse.derivedExtension (Image.space T)

def compareDR := (extend (T := T)).mapIso (identify u A h l d j) ≪≫ (D j).comparison

def Compared (w : PerverseMorphisms.arrow (D j) (D j.next)) :=
  (compareDR u A h D j).hom ≫ (shiftFunctor _ d).map (PerverseMorphisms.deRham w) =
    (extend (T := T)).map (step u A h l d j) ≫ (compareDR u A h D j.next).hom

private theorem equivalent {C B : Type*} [Category* C] [Category* B] (F : C ⥤ B)
    {a b c d : C} {U V : B} (p : a ≅ b) (q : c ≅ d) (r : F.obj b ≅ U) (s : F.obj d ≅ V)
    (u : a ⟶ c) (v : b ⟶ d) (w : U ⟶ V) (eq : u ≫ q.hom = p.hom ≫ v) :
    (F.mapIso p ≪≫ r).hom ≫ w = F.map u ≫ (F.mapIso q ≪≫ s).hom ↔ r.hom ≫ w = F.map v ≫ s.hom := by
  change (F.map p.hom ≫ r.hom) ≫ w = F.map u ≫ F.map q.hom ≫ s.hom ↔ _
  rw [Category.assoc,← F.map_comp_assoc,eq,F.map_comp_assoc,cancel_epi]

theorem determines (w : PerverseMorphisms.arrow (D j) (D j.next)) : Compared u A h D j w ↔ w = D.step j := by
  have e : Compared u A h D j w ↔ PerverseMorphisms.Compares (D j) (D j.next) w ((A.change u).operation j).perverse :=
    equivalent extend _ _ _ _ _ _ _ (shift_step u A h l d j)
  exact ⟨fun hw => D.unique j w (e.mp hw),fun hw => e.mpr (hw.symm ▸ D.compares j)⟩

def Realizes (n m : ℕ) :=
  (∀ i,Identifies (A.node i) u n m) ∧ (A.change u).Gives n m ∧
  ∃ (g : ComputesAll u A) (t : (A.change u).Stable), Nonempty ((A.change u).System t m) ∧
    ∀ (E : (A.change u).System t m) j (v : PerverseMorphisms.arrow (E j) (E j.next)),
      Compared u A g E j v ↔ v = E.step j

theorem gives (g : ComputesAll u A) {n m : ℕ} (s : (A.change u).Gives n m) : Realizes u A n m := by
  obtain ⟨t,ht,_⟩ := s.2
  refine ⟨fun i => identifies _ _ (g i) ?_,s,g,t,ht,fun E j v => determines u A g E j v⟩
  rw [← A.change_node u i]
  exact s.1 i

variable {I : Type} [Finite I] (P : I → Triple S)

def Common := ∃ (n : ℕ) (D : Geometric.Partition S univ),
    (∀ i j,Bounded ((P i).node j) n) ∧ ∀ V ∈ D.pieces, ∃ d,SmoothOfRelativeDimension d V.space.hom ∧
    (∀ i, Realizes V.enter (P i) n d) ∧
    ∀ (B : Space) [Smooth B.hom] [CompactSpace B.left] (v : B ⟶ S), range v.left ⊆ V.support →
      ∀ e i, Realizes v (P i) n e

theorem common [CompactSpace S.left] [∀ i,IsProper (P i).p.left] : Common P := by
  obtain ⟨n,V,hb,hr⟩ := LongExact.simultaneous P
  refine ⟨n,V,fun i j => ?_,fun W hw => ?_⟩
  · let _ := proper_node (P i) j
    exact bounded_by _ (hb i j)
  obtain ⟨d,hd,hv,ht⟩ := hr W hw
  exact ⟨d,hd,fun i => gives _ _ (all_proper _ _) (hv i),
    fun _ _ _ v h e i => gives v _ (all_proper _ _) (ht _ v h e i)⟩

end OriginalLES

end SharpPeriods.RelativeBetti.BaseChange
