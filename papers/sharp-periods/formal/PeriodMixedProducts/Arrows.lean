module

public import PeriodMixedProducts.Flags

@[expose] public section

/-!
# Strict comparison by a family of rational cohomology maps
-/

noncomputable section

namespace SharpPeriods.MixedProducts

open Set Function Module DeligneGeometry
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}

abbrev To (V : ι → Type) [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)] (E : Type) [AddCommGroup E] [Module ℂ E] :=
  (i : ι) → V i →ₗ[ℂ] E
abbrev From (E : Type) [AddCommGroup E] [Module ℂ E] (V : ι → Type) [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)] :=
  (i : ι) → E →ₗ[ℂ] V i
abbrev collect (q : From E V) := LinearMap.pi q
def combine (p : To V E) : space V →ₗ[ℂ] E where
  toFun x := ∑i,p i (x i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

variable (p : To V E) (q : From E V)

theorem value (i : ι) (x : V i) : combine p (inject i x)=p i x := by
  change ∑ j,p j (Pi.single i x j)=_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ t; simp [t.symm]
  simp

theorem generates (A : Spaces V) : (layers A).map (combine p)=⨆i,(A i).map (p i) := by
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨x i,h i,rfl⟩
  refine iSup_le fun i _ b => ?_
  obtain ⟨x,h,rfl⟩ := b
  exact ⟨_,single _ i h,value p i x⟩

omit [Fintype ι] in
theorem tests (A : Spaces V) : (layers A).comap (collect q)=⨅i,(A i).comap (q i) := by
  ext x
  rw [Submodule.mem_iInf]
  rfl

theorem onto : Surjective (combine p) ↔ (⨆i,(p i).range)=⊤ := by
  have t := generates p (fun _ => ⊤)
  rw [top _ (fun _ => rfl)] at t
  simp only [Submodule.map_top] at t
  rw [←t,LinearMap.range_eq_top]

omit [Fintype ι] in
theorem into : Injective (collect q) ↔ (⨅i,(q i).ker)=⊥ := by
  have t := tests q (fun _ => ⊥)
  rw [bottom _ (fun _ => rfl)] at t
  simp only [Submodule.comap_bot] at t
  rw [←t,LinearMap.ker_eq_bot]

theorem from_rat (s : ∀i,Full (L i)) (b : ∀i,RationalMap (q i) K (L i)) : RationalMap (collect q) K (lattice L) :=
  fun _ a => (each s _).mpr fun i => b i a

theorem to_rat (s : Full K) (b : ∀i,RationalMap (p i) (L i) K) : RationalMap (combine p) (lattice L) K :=
  fun _ a => sum_rational s _ fun i => b i (a i)

variable {M : ∀i,Mixed (L i)} {N : Mixed K}
theorem out (h : ∀i,N.Maps (M i) (q i)) : N.Maps (mixed M) (collect q) :=
  ⟨from_rat q (fun i => (M i).full) (fun i => (h i).rational),
    fun k _ x i => (h i).weight k x,fun r _ x i => (h i).hodge r x⟩

theorem incoming (h : ∀i,(M i).Maps N (p i)) : (mixed M).Maps N (combine p) :=
  ⟨to_rat p N.full (fun i => (h i).rational),fun k _ x => (N.W k).sum_mem fun i _ => (h i).weight k (x i),
    fun r _ x => (N.F r).sum_mem fun i _ => (h i).hodge r (x i)⟩

theorem projection (i : ι) : (mixed M).Maps (M i) (component i) :=
  ⟨fun _ a => RationalHodge.integral _ (a i), fun _ _ a => a i,fun _ _ a => a i⟩

theorem inclusion (i : ι) : (M i).Maps (mixed M) (inject i) :=
  ⟨fun _ a => RationalHodge.integral _ (in_lattice (fun i => (M i).full) i a),
    fun _ _ a => single _ i a,fun _ _ a => single _ i a⟩


end SharpPeriods.MixedProducts
