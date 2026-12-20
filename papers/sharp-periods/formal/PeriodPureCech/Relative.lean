module

public import PeriodPureCech.Ordinary

@[expose] public section

/-! # Strictness and the filtration on relative Kähler cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms PureSubcover Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
  (A : AlgebraicPairs.Covering m K)
  [∀i, Algebra ℂ (A.ring i)] [∀i, IsScalarTower ℂ K (A.ring i)]
  (ha : Plain A) {k : ℕ}

open AlgebraicBundleOrdinary
include ha

theorem onto_step (j : ℤ) {v : (rings A).H k} (hv : v ∈ F (rings A) k j) :
    ∃ x ∈ flag A k j, relative A ha x = v := by
  obtain ⟨z,hz,h,e⟩ := ((filtration (rings A)).mem k j v).mp hv
  let y : A.cochains.cycles k := ⟨complete A z.val,complete_cycle A ha z hz⟩
  have he : ordinary A y.val = z.val := AlgebraicBundleOrdinary.right A ha _
  refine ⟨A.cochains.classOf k y,⟨y,(ordinary_step A ha y.val j).mp ?_,rfl⟩,?_⟩
  · rw [he]; exact h
  rw [class_eq]
  exact Subtype.ext ((congrArg (rings A).rel.cls (Subtype.ext he)).trans e)

theorem step (j : ℤ) (x : A.cochains.Cohomology k) :
    relative A ha x ∈ F (rings A) k j ↔ x ∈ flag A k j := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := onto_step A ha j h
    rw [←AlgebraicBundleOrdinary.injective A ha e]
    exact hy
  rintro ⟨v,hv,rfl⟩
  rw [class_eq]
  exact ((filtration _).mem k j _).mpr ⟨cocycle A ha v,grade A ha v,(ordinary_step A ha v.val j).mpr hv,rfl⟩

theorem strictness : (filtration (rings A)).Strict ↔ Strict A := by
  constructor
  · intro h k p x hx hd
    let S := rings A
    have e := (ordinary_degree A ha x).mpr hx
    have t : S.rel.d (ordinary A x) ∈ forms S p := by
      rw [←derivative A ha]; exact (ordinary_step A ha _ p).mpr hd
    obtain ⟨y,hy,he⟩ := h p k _ e t
    let z := complete A (S.grade.part k y)
    have g : ordinary A z = S.grade.part k y := AlgebraicBundleOrdinary.right A ha _
    refine ⟨z,(ordinary_degree A ha z).mp ?_,(ordinary_step A ha z p).mp ?_,(ordinary_bijective A ha).1 ?_⟩
    · rw [g,S.grade.idem]
    · rw [g]; exact component S k p y hy
    rw [derivative A ha,derivative A ha,g,S.grade.succ,he,←S.grade.succ,e]
  intro h j k x hx hd
  obtain ⟨w,rfl⟩ := (ordinary_bijective A ha).2 x
  rw [←derivative A ha] at hd
  obtain ⟨y,_,hy,e⟩ := h k j.toNat w ((ordinary_degree A ha _).mp hx) ((ordinary_step A ha _ _).mp hd)
  exact ⟨ordinary A y,(ordinary_step A ha _ _).mpr hy,by rw [←derivative A ha,e,derivative A ha]⟩

end SharpPeriods.PureCech
