module

public import PeriodDeligneMarkedSites
public import PeriodSmoothCover.Sum

@[expose] public section

/-! # Finite étale projection from a finite disjoint union of affines -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSum
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes SmoothCover
open scoped Schemes AlgebraicGeometry
variable {J:Type} [Finite J] {K:Type} [CommRing K] [Algebra ℂ K]
  (R:J→Type) [∀j,CommRing (R j)] [∀j,Algebra ℂ (R j)]

abbrev faces := fun j => affine (R j)
abbrev rings := fun j => CommRingCat.of (R j)
variable (g : ∀ j,K→ₐ[ℂ]R j)
abbrev collapse := desc (faces R) (fun j => specMap (g j))
theorem finite (h:∀j,IsFinite (specMap (g j)).left) : IsFinite (collapse R g).left := by
  let : ∀j,Algebra K (R j) := fun j => (g j).toRingHom.toAlgebra
  have : ∀j,Module.Finite K (R j) := fun j => (IsFinite.SpecMap_iff _).mp (h j)
  let t := algebraMap K (∀j,R j)
  let s := Spec.map (CommRingCat.ofHom t)
  have q : IsFinite s := (IsFinite.SpecMap_iff _).mpr (inferInstanceAs (Module.Finite K (∀j,R j)))
  have e : (collapse R g).left=sigmaSpec (rings R)≫s := by
    apply Sigma.hom_ext
    intro j
    change Sigma.ι (fun j => Spec (rings R j)) j≫Sigma.desc _=
      Sigma.ι (fun j => Spec (rings R j)) j≫sigmaSpec (rings R)≫s
    rw [Sigma.ι_comp_desc,←Category.assoc,ι_sigmaSpec]
    dsimp only [s]
    rw [←Spec.map_comp]
    rfl
  have : IsIso (sigmaSpec (rings R)) := inferInstance
  rw [e]
  exact MorphismProperty.comp_mem (@IsFinite) (sigmaSpec (rings R)) s inferInstance q
omit [Finite J] in
theorem etale (h:∀j,Etale (specMap (g j)).left) : Etale (collapse R g).left := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P:=@Etale.{0}) (Q:=RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P:=@Etale) h

end SharpPeriods.DeligneMarkedSum


end

/-! ## A finite sum of immersions with disjoint images is a closed immersion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSum
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes SmoothCover
open scoped Schemes AlgebraicGeometry
variable {J:Type} [Finite J] {K:Type} [CommRing K] [Algebra ℂ K]
  (R:J→Type) [∀j,CommRing (R j)] [∀j,Algebra ℂ (R j)]

variable {X:Space} (Z:J→Space) (f:∀j,Z j⟶X)
omit [Finite J]
theorem apply (j:J) (x:(Z j).left) :
    (desc Z f).left ((inj Z j).left x)=(f j).left x :=
  congrArg (fun p => p.left x) (inj_desc Z f j)

theorem lifts (x:(disjoint Z).left) : ∃(j:J) (y:(Z j).left),(inj Z j).left y=x := by
  obtain ⟨⟨j,y⟩,e⟩ := (sigmaMk (fun j => (Z j).left)).surjective x
  rw [sigmaMk_mk] at e
  exact ⟨j,y,e⟩

variable [∀j,IsImmersion (f j).left]
abbrev Apart := ∀i j,i≠j → Disjoint (range (f i).left) (range (f j).left)
theorem injective (v:Apart Z f) : Injective (desc Z f).left := by
  intro x y e
  obtain ⟨i,a,rfl⟩ := lifts Z x
  obtain ⟨j,b,rfl⟩ := lifts Z y
  rw [apply,apply] at e
  by_cases u:i=j
  · subst j
    rw [(f i).left.isEmbedding.injective e]
  exact (Set.disjoint_left.mp (v i j u) (mem_range_self a) ⟨b,e.symm⟩).elim

theorem closed (v:Apart Z f) [IsFinite (desc Z f).left] : IsClosedImmersion (desc Z f).left := by
  have : SurjectiveOnStalks (desc Z f).left :=
    IsZariskiLocalAtSource.sigmaDesc (P:=@SurjectiveOnStalks) (fun _ => inferInstance)
  exact ⟨.of_continuous_injective_isClosedMap (desc Z f).left.continuous (injective Z f v)
    (desc Z f).left.isClosedMap⟩

end SharpPeriods.DeligneMarkedSum


end

/-! ## A closed finite étale model for a generically finite marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedSum
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes SmoothCover
open scoped Schemes AlgebraicGeometry
variable {J:Type} [Finite J] {K:Type} [CommRing K] [Algebra ℂ K]
  (R:J→Type) [∀j,CommRing (R j)] [∀j,Algebra ℂ (R j)]

open DeligneMarkedSites
variable {X Y:Space}
structure Reduction (u:X⟶Y) where
  T : Space
  i : T⟶X
  [closed : IsClosedImmersion i.left]
  onto : Function.Surjective i.left
  [finite : IsFinite (i≫u).left]
  [etale : Etale (i≫u).left]
attribute [instance] Reduction.closed Reduction.finite Reduction.etale
variable (p:X⟶affine K) (D:Sites X) (b:K) [IsSeparated p.left]
theorem reduce (u:Good p D b) : Nonempty (Reduction (pr₂ p (principal b))) := by
  let g := fun j => BoundaryFinite.restrict (base p (D.site j)) b
  let R := fun j => Away (base p (D.site j) b)
  let f := fun j => enter p (D.site j) b
  let t := desc (faces R) f
  let q := pr₂ p (principal b)
  have e : t≫q=collapse R g := by
    apply SmoothCover.hom_ext
    intro j
    rw [←Category.assoc,show inj (faces R) j≫t=f j from inj_desc ..,
      show inj (faces R) j≫collapse R g=specMap (g j) from inj_desc ..]
    exact snd p _ _
  have : IsSeparated q.left := inferInstanceAs (IsSeparated (Limits.pullback.snd p.left (principal b).left))
  have : IsFinite (t≫q).left := by rw [e];exact finite R g (fun j => (u j).1)
  have : Etale (t≫q).left := by rw [e];exact etale R g (fun j => (u j).2)
  have : IsFinite (t.left≫q.left) := inferInstanceAs (IsFinite (t≫q).left)
  have : IsFinite (desc (faces R) f).left := IsFinite.of_comp t.left q.left
  have : ∀j,IsImmersion (f j).left := fun j => inferInstanceAs (IsImmersion (enter p (D.site j) b).left)
  have : IsClosedImmersion t.left := closed (faces R) f (fun _ _ r => DeligneMarkedSites.disjoint p D b r)
  have a : Function.Surjective t.left := by
    intro x
    obtain ⟨j,y,hy⟩ := cover p D b x
    exact ⟨(inj (faces R) j).left y,(apply (faces R) f j y).trans hy⟩
  exact ⟨⟨_,t,a⟩⟩

def Claims : Prop :=
  ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [IsDomain K]
    {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) [IsSeparated p.left],FiniteFibers p →
      ∃a:K,a≠0 ∧ ∀b:K,a∣b → b≠0 → Nonempty (Reduction (pr₂ p (principal b)))

theorem verified : Claims := by
  intro _ _ _ _ _ X _ _ p _ h
  obtain ⟨D⟩ := sites X
  obtain ⟨a,ha,hb⟩ := common p D h
  exact ⟨a,ha,fun b e t => reduce p D b (hb b e t)⟩

end SharpPeriods.DeligneMarkedSum
