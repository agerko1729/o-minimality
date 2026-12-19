module

public import PeriodLocalPeriods.Continuation
public import PeriodSchemePeriods.TruePaths
public import PeriodSchemePeriods.Atoms

@[expose] public section

/-!
# Chartwise continuation and the union of the period graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

/-! ## Restriction of transported period values to an affine base change -/

section Restriction

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  {U : Patch S} (A : Atlas p f U) (z : A.Classes k)
  {T : Type} [TopologicalSpace T] {ι : Type} (u : C(T,U.parameter))
  (l : T → ι) (v : T → ℂ)

abbrev Atlas.localValues : Values (U.projection p) (U.mark p f) k :=
  A.regions.period (U.projection p) A.layout z

theorem Atlas.restrict (L : Values p f k) (he : ∀ x, L (U.base (u x)) = A.value z (u x))
    (h : Continued (U.map.comp u) l L v) :
    Continued u l (A.localValues z) v := by
  intro x
  let e (x) := compare p f U (u x) k
  obtain ⟨c,hc⟩ := h x
  refine ⟨(e x).symm c,fun y γ hγ => ?_⟩
  obtain ⟨d,hd,hv⟩ := hc y γ hγ
  refine ⟨(e y).symm d,?_,?_⟩
  · apply (travel p f U _ k (γ.map u.continuous) _ _).mpr
    change Travels p f k (γ.map (U.map.comp u).continuous) (e x ((e x).symm c)) (e y ((e y).symm d))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact hd
  change A.value z (u y) d = _
  rw [← he y]
  exact hv

end Restriction

/-! ## Continuous lifts from chart incidence to the scheme parameters -/

section Incidence

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open SharpLN.LN Boxes Cycles.Transport
namespace Atlas

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S} (A : Atlas p f U)
  {b : ℕ} {D : Set (RealSpace b)} (u : C(D,Point S))

/-- The incidence of the real parameter and the affine
coordinates of its image on a patch. -/
def incidence : Set (RealSpace (b+A.slots)) :=
  {z | ∃ h : initial z ∈ D, ∃ t, atSlot t A.coordinates = suffix z ∧ U.base t = u ⟨initial z,h⟩}

theorem append_mem (x : D) (t : U.parameter) (h : U.base t = u x) :
    Fin.append x.val (atSlot t A.coordinates) ∈ A.incidence u := by
  change ∃ h', ∃ t', _ = suffix _ ∧ _ = _
  simp only [initial_append,suffix_append]
  exact ⟨x.2,t,rfl,h⟩

theorem used : Used A.coordinates (A.incidence u) :=
  fun _ ⟨_,t,ht,_⟩ => ⟨t,ht⟩

def fst : C(A.incidence u,D) :=
  ⟨fun z => ⟨initial z.val,z.2.choose⟩,((continuous_pi (fun _ => continuous_apply _)).comp continuous_subtype_val).subtype_mk _⟩

def snd : C(A.incidence u,U.parameter) := ⟨(A.used u).point,(A.used u).continuous⟩

theorem square : U.map.comp (A.snd u) = u.comp (A.fst u) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨h,t,ht,he⟩ := z.2
  have hh := (coordinates_embedding A.coordinates).injective ((A.used u).slot z |>.trans ht.symm)
  change U.base ((A.used u).point z) = _
  rw [hh]
  exact he

variable [LocallyOfFiniteType S.hom] {k : ℕ} {ι : Type} (z : A.Classes k)
  (l : RealSpace b → ι) (v : RealSpace b → ℂ) (L : Values p f k)

theorem continued (he : ∀ t, L (U.base t) = A.value z t)
    (hv : Continued u (l ∘ Subtype.val) L (v ∘ Subtype.val)) :
    (A.regions.pairing (U.projection p) A.layout z).Continuation (A.incidence u) (l ∘ initial) (v ∘ initial) := by
  apply (A.regions.continued_iff (U.projection p) A.layout z (A.used u) _ _).mp
  have hw := hv.pull (A.fst u)
  rw [← A.square u] at hw
  exact A.restrict z (A.snd u) _ _ L (fun x => he _) hw

end Atlas

end Incidence

/-! ## A parameterized period with chartwise semialgebraic tests -/

section Branch

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open SharpLN.LN SharpLN.SmoothSA Boxes Cycles Cycles.Transport

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} {k : ℕ}
  (A : Sections p f k I) (b m : ℕ)

/-- The domain is parameterized in a real coordinate space. Only
the incidence with each affine chart and the branch labels are
tested. Neither the scalar nor its homology classes are tested. -/
structure Branch where
  Label : Type
  label : RealSpace b → Label
  domain : Set (RealSpace b)
  base : C(domain,Point S)
  covers : ∀ x, base x ∈ A.support
  extra : I → ℕ
  tests : ∀ i, Finset (Pol (b+(A.atlas i).slots+extra i))
  cuts : ∀ i, CutDomain (tests i) ((A.atlas i).incidence base) (label ∘ initial)
  output : Fin m → ℂ →L[ℝ] ℝ
  coordinates : m ≤ 2
  values : Values p f k
  glues : A.Matches values
  scalar : RealSpace b → ℂ
  continued : Continued base (label ∘ Subtype.val) values (scalar ∘ Subtype.val)

namespace Branch

variable {A b m} (Z : Branch A b m)

def value (x : RealSpace b) (j : Fin m) := Z.output j (Z.scalar x)
def graph := mapGraph Z.domain Z.value

def piece (i : I) : Parameterized ((A.patch i).projection p) (A.atlas i).regions (A.atlas i).layout
    (A.sectionAt i) b m (Z.extra i) where
  Label := Z.Label
  label := Z.label ∘ initial
  domain := (A.atlas i).incidence Z.base
  tests := Z.tests i
  cuts := Z.cuts i
  used := (A.atlas i).used Z.base
  output := Z.output
  coordinates := Z.coordinates
  scalar := Z.scalar ∘ initial
  continued := (A.atlas i).continued Z.base _ _ _ _ (Z.glues i) Z.continued

def charge (i : I) := (Z.piece i).budget

theorem formula (i : I) : Z.charge i = max (b+(A.atlas i).slots+2) ((A.atlas i).bound (A.sectionAt i)) := rfl

end Branch

end Branch

/-! ## The period graph is the finite union of intrinsic affine-period graphs -/

section Union

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open SharpLN.LN SharpLN.Filtration Converse Boxes
namespace Branch

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {I : Type} {k b m : ℕ}
  {A : Sections p f k I} (Z : Branch A b m)

theorem part (i : I) (z : RealSpace (b+m)) : z ∈ (Z.piece i).graph ↔
    (∃ h : initial z ∈ Z.domain, Z.base ⟨initial z,h⟩ ∈ range (A.patch i).base) ∧ suffix z = Z.value (initial z) := by
  change (∃ t, Fin.append (initial z) t ∈ (A.atlas i).incidence Z.base ∧
    suffix z = Z.value (initial (Fin.append (initial z) t))) ↔ _
  simp only [initial_append]
  constructor
  · rintro ⟨t,⟨h,s,_,hs⟩,he⟩
    simp only [initial_append] at h hs
    exact ⟨⟨h,s,hs⟩,he⟩
  rintro ⟨⟨h,s,hs⟩,he⟩
  exact ⟨_,(A.atlas i).append_mem Z.base ⟨_,h⟩ s hs,he⟩

theorem union : Z.graph = ⋃ i, (Z.piece i).graph := by
  ext z
  simp only [mem_iUnion,part]
  change (initial z ∈ Z.domain ∧ suffix z = Z.value (initial z)) ↔ _
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨i,t,ht⟩ := (A.supported _).mp (Z.covers ⟨_,hx⟩)
    exact ⟨i,⟨hx,t,ht⟩,he⟩
  rintro ⟨_,⟨h,_⟩,he⟩
  exact ⟨h,he⟩

variable [IsClosedImmersion f.left] {L : Assignment}

theorem member (i : I) : Schemes.Admits (Z.piece i).branch := .intrinsic _

theorem definable [Finite I] (hL : Integrals L) : Def L Z.graph := by
  rw [Z.union,show (⋃ i,(Z.piece i).graph) = {x | ∃ i, x ∈ (Z.piece i).graph} from Set.ext (fun _ => mem_iUnion)]
  exact Converse.Def.any (fun i => (Z.member i).definable hL)

end Branch

end Union

end SharpPeriods.LocalPeriods
