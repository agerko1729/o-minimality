module

public import PeriodMixedProducts.Grades

@[expose] public section

/-!
# Integral graded polarizability from a finite separating family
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

open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open DeligneGradedMap (Grade map)
variable {M : ∀i,Mixed (L i)} {X : Mixed K} {a b : ℤ} {n : ℕ}
  (q : From E V) (s : ∀i,X.Maps (M i) (q i))
  (A : ∀i,Grade (M i) a b n)

def Formula (B : Grade X a b n) := ∃r : ℕ,0<r ∧ ∀x y,
  B.H.B x y=r • ∑i,(A i).H.B (map (s i) a b x) (map (s i) a b y)

theorem restricts (v : Separates q) (h : Effective X) (u : a=n-1) (w : b=n) : ∃C,Formula q s A C := by
  subst a;subst b
  let f := gradeMap q s (n-1) n
  have e : DelignePolarizedSub.Embeds (sumGrade A) f (X.gr_full n) (X.grF n) :=
    ⟨(X.pure n).opposed false,injective q s v _ _,
      from_rat _ (fun i => (A i).full) (fun i => DeligneGradedMap.rational (s i) _ _),
      fun p _ z i => DeligneGradedMap.hodge (s i) _ _ p z⟩
  obtain ⟨B,r,g,_,_,t⟩ := e.polarized
  refine ⟨DeligneLayers.layer B (DeligneLayers.vanishes X h n),r,g,fun x y => ?_⟩
  change B.H.B x y=_
  erw [t]
  congr 1
  exact form_apply _ _ _

include s in
theorem effective (v : Separates q) (e : ∀i,Effective (M i)) : Effective X := by
  constructor
  · rw [(pull q v s _).1]
    simp only [(e _).negative,Submodule.comap_bot]
    exact v
  rw [(pull q v s _).2]
  simp only [(e _).zero,Submodule.comap_top,iInf_top]

include s in
theorem polarized (v : Separates q) (e : ∀i,Effective (M i)) (t : ∀i,All (M i)) : All X := by
  intro n
  let A (i) : Grade (M i) (n-1) n n := (DeligneLayers.construct _ (e i) n (t i n)).some
  obtain ⟨C,_⟩ := restricts q s A v (effective q s v e) rfl rfl
  exact ⟨C.polarization⟩

theorem product (e : ∀i,Effective (M i)) (t : ∀i,All (M i)) : Effective (mixed M) ∧ All (mixed M) := by
  have r : Separates (component (V:=V)) := (into _).mp fun _ _ u => u
  exact ⟨effective _ projection r e,polarized _ projection r e t⟩

variable (p : To V E)
theorem descent (t : ∀i,(M i).Maps X (p i)) (u : Generates p) (e : ∀i,Effective (M i))
    (w : ∀i,All (M i)) : Effective X ∧ All X := by
  obtain ⟨a,b⟩ := product e w
  obtain ⟨r,f⟩ := SaitoPresentations.projected (incoming p t) ((onto p).mpr u)
  have v : Effective X := by
    constructor
    · rw [r,SaitoExact.push,a.negative,Submodule.map_bot]
    rw [f,SaitoExact.push,a.zero,Submodule.map_top,LinearMap.range_eq_top.mpr ((onto p).mpr u)]
  refine ⟨v,fun n => ?_⟩
  obtain ⟨C⟩ := DeligneLayers.construct _ a n (b n)
  obtain ⟨B,_⟩ := DeligneGradedMap.descends (incoming p t) _ _ n rfl rfl C ((onto p).mpr u) v
  exact ⟨B.polarization⟩


end SharpPeriods.MixedProducts
