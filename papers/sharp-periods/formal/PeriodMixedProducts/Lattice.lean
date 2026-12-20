module

public import PeriodSaitoPresentations

@[expose] public section

/-!
# Integral lattices and rational arrows of finite products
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


abbrev space (V : ι → Type) := (i : ι) → V i
abbrev lattice (L : (i : ι) → Set (V i)) : Set (space V) := {x | ∀i,x i∈L i}
abbrev inject (i : ι) := LinearMap.single ℂ V i
abbrev component (i : ι) : space V →ₗ[ℂ] V i := LinearMap.proj i

theorem full (h : ∀i,Full (L i)) : Full (lattice L) := by
  choose n g e using h
  let A := Σi,Fin (n i)
  let f := Fintype.equivFin A
  let z := (LinearEquiv.piCongrLeft ℂ (fun _ : Fin (Fintype.card A) => ℂ) f).symm
  let S := z.trans ((LinearEquiv.piCurry ℂ (fun i (_ : Fin (n i)) => ℂ)).trans (LinearEquiv.piCongrRight g))
  have b (x : Fin (Fintype.card A) → ℤ) (i) :
      S (intVector x) i=g i (intVector (fun j => x (f ⟨i,j⟩))) := rfl
  refine ⟨_,S,Set.ext fun y => ?_⟩
  constructor
  · intro a
    have w (i) : ∃x,g i (intVector x)=y i := by have u := a i; rw [e] at u;exact u
    choose c t using w
    let u : A → ℤ := fun j => c j.1 j.2
    refine ⟨u ∘ f.symm,funext fun i => ?_⟩
    change S (intVector _) i=y i
    rw [b]
    simpa only [comp_apply,Equiv.symm_apply_apply] using t i
  rintro ⟨a,rfl⟩ i
  rw [e i]
  exact ⟨_,(b a i).symm⟩

theorem origin (s : Full K) : 0∈K := by
  obtain ⟨r,g,rfl⟩ := s
  exact ⟨0,by change g (intVector 0)=0;rw [show intVector (r:=r) 0=0 by ext; simp [intVector],map_zero]⟩

omit [Fintype ι] in
theorem in_lattice (h : ∀i,Full (L i)) (i : ι) : MapsTo (inject i) (L i) (lattice L) := by
  intro x a j
  change Pi.single i x j ∈ L j
  by_cases q : i=j
  · subst j;simpa using a
  simpa [q] using origin (h j)

theorem sum_rational (s : Full K) (f : ι → E) (a : ∀i,f i∈fractions K) : ∑ i,f i∈fractions K := by
  have z := RationalHodge.integral K (origin s)
  have w (A : Finset ι) : ∑i∈A,f i∈fractions K := by
    induction A using Finset.induction_on with
    | empty => simpa using z
    | insert i t b p =>
      rw [Finset.sum_insert b]
      simpa only [zero_sub,sub_neg_eq_add] using WeightRetractions.sub s (a i) (WeightRetractions.sub s z p)
  exact w _

theorem each (h : ∀i,Full (L i)) (x : space V) : x∈fractions (lattice L) ↔ ∀i,x i∈fractions (L i) := by
  constructor
  · rintro ⟨n,b,a⟩ i;exact ⟨n,b,a i⟩
  intro a
  rw [←Finset.univ_sum_single x]
  apply sum_rational (full h)
  intro i
  obtain ⟨n,u,k⟩ := a i
  refine ⟨n,u,?_⟩
  change n • inject i (x i) ∈ _
  rw [←map_nsmul]
  exact in_lattice h i k


end SharpPeriods.MixedProducts
