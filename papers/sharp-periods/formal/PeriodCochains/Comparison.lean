module

public import PeriodCochains.Dual
public import PeriodStokes.Homology

@[expose] public section

/-!
# Semialgebraic neighborhoods of compact supports
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Chains carried by a subspace
-/

section hIncl

variable {X : Type} [TopologicalSpace X] {n m : ℕ}

theorem empty_zero {c : Chain X n} (hc : c ∈ supports (within ∅ n)) : c = 0 := by
  have he : within (∅ : Set X) n = ∅ := subset_empty_iff.mp (fun _ h => h (center n))
  rw [he,supports,Finsupp.supported_empty] at hc
  exact hc

theorem cycle_iff (c : Chain X n) : IsCycle ∅ n c ↔ fullBoundary X n c = 0 := by
  cases n with
  | zero => simp [IsCycle,fullBoundary]
  | succ n =>
    change _ ∈ supports (within ∅ n) ↔ boundary X n c = 0
    exact ⟨empty_zero,fun h => h.symm ▸ Submodule.zero_mem _⟩

theorem bounds_iff (c : Chain X n) : residue ∅ n c = 0 ↔ ∃ b, c = boundary X n b := by
  rw [residue_eq_zero_iff]
  exact ⟨fun ⟨b,hb⟩ => ⟨b,sub_eq_zero.mp (empty_zero hb)⟩,
    fun ⟨b,hb⟩ => ⟨b,by rw [hb,sub_self]; exact Submodule.zero_mem _⟩⟩

variable (f : C(X,RealSpace m)) (U : Set X)

theorem lift_supported {c : Chain X n} (hc : c ∈ (ordinary U).space n) :
    ∃ b, mapping (incl U) n b = c :=
  show c ∈ (mapping (incl U) n).range by rw [mapping_range]; exact hc

theorem lifted (b : Chain U n) : mapping (incl U) n b ∈ (ordinary U).space n :=
  mapping_within (incl U) (fun x => x.prop) b

theorem lift_tame {c : Chain X n} (hc : c ∈ (active f U).space n) :
    ∃ b ∈ supports (tame (f.comp (incl U)) n), mapping (incl U) n b = c := by
  let T := (supports (tame (f.comp (incl U)) n)).map (mapping (incl U) n)
  change c ∈ T
  refine apply_supported LinearMap.id (T := T) ?_ hc
  rintro σ ⟨h,h'⟩
  obtain ⟨τ,rfl⟩ := (within_range U n) ▸ h
  exact ⟨atom τ,supported_atom h',mapping_atom _ _⟩

theorem lifted_tame {b : Chain U n} (hb : b ∈ supports (tame (f.comp (incl U)) n)) :
    mapping (incl U) n b ∈ (active f U).space n :=
  supports_push (S := tame (f.comp (incl U)) n) (T := (active f U).pick n)
    (fun σ h => ⟨fun x => (σ x).prop,h⟩) hb

theorem active_le {V : Set X} (h : U ⊆ V) : Includes (active f U) (active f V) :=
  fun _ _ hσ => ⟨fun x => h (hσ.1 x),hσ.2⟩

theorem lift_cycle {c : Chain U n} (h : fullBoundary X n (mapping (incl U) n c) = 0) :
    fullBoundary U n c = 0 :=
  map_injective (incl U) Subtype.val_injective _ ((full_mapping _ _).symm.trans (h.trans (map_zero _).symm))

end hIncl

/-!
## Semialgebraic comparison within a framed space
-/

section hSemi

open Volumes Triangulating Stokes.Description
variable {X : Type} [TopologicalSpace X] {n m : ℕ}

abbrev static (U : Set X) : Cycles.Transport.Bundle (RealSpace 0) X := ⟨fun _ => U,fun _ => ∅⟩

def Describes (F : Frame X m) (U : Set X) : Prop := Described (fun z => z ∈ F.map '' U)

theorem static_signs (F : Frame X m) {U : Set X} (h : Describes F U) :
    ∃ N, Signs (F.incidence (static U).locus) N ∧ Signs (F.incidence (static U).boundary) N := by
  obtain ⟨N,hN⟩ := h.pull (Tuple.copy (Volumes.Copy.right 0 m))
  refine ⟨N,hN,?_⟩
  have he : F.incidence (static U).boundary = ∅ := by ext x; simp [Frame.incidence]
  rw [he]
  exact ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

theorem semialgebraic (F : Frame X m) {U : Set X} (h : Describes F U) :
    Same (active F.map U) (ordinary U) := by
  obtain ⟨N,hs,hz⟩ := static_signs F h
  have hclosed : IsClosed (Stokes.relativePart (static U) 0) := isClosed_empty
  constructor
  · intro n c hc he
    obtain ⟨b,rfl⟩ := lift_supported U hc
    obtain ⟨v,hv⟩ := ((cycle_iff b).mpr (lift_cycle U he)).represents
    obtain ⟨a,ha,hav⟩ := Stokes.tame_represents hs hz hclosed v
    change Chain U n at a
    change Represents ∅ n a v at hav
    obtain ⟨t,ht⟩ := (bounds_iff (b-a)).mp (by rw [map_sub,hv,hav,sub_self])
    refine ⟨_,lifted_tame F.map U ha,_,lifted U t,?_⟩
    rw [boundary_mapping,← ht,← map_add,add_sub_cancel]
  · intro n c hc t ht he
    obtain ⟨b,hb,rfl⟩ := lift_tame F.map U hc
    obtain ⟨s,rfl⟩ := lift_supported U ht
    rw [boundary_mapping] at he
    have hv := (bounds_iff b).mpr ⟨s,map_injective _ Subtype.val_injective _ he⟩
    obtain ⟨a,ha,hb'⟩ := (Stokes.tame_kernel hs hz hclosed hb).mp hv
    change Chain U (n+1) at a
    have he' : b = boundary U n a := sub_eq_zero.mp (empty_zero hb')
    exact ⟨_,lifted_tame F.map U ha,by rw [boundary_mapping,← he']⟩

end hSemi

/-!
## Semialgebraic neighborhoods of compact supports
-/

section hCompact

open Triangulating Stokes.Description
variable {X : Type} [TopologicalSpace X] {m n : ℕ}

def Captures (F : Frame X m) (U : Set X) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∃ V, K ⊆ V ∧ V ⊆ U ∧ Describes F V

theorem Describes.captures {F : Frame X m} {U : Set X} (h : Describes F U) : Captures F U :=
  fun _ _ hk => ⟨U,hk,Subset.rfl,h⟩

theorem ball (v : RealSpace m) (r : ℝ) (hr : 0 < r) :
    Described (fun z => z ∈ Metric.ball v r) := by
  let p (i) := (Poly.var i).sub (Poly.const (v i))
  have h := Described.all (fun i => ((p i).le (Poly.const (-r))).neg.both
    ((Poly.const r).le (p i)).neg)
  exact h.of_iff fun z => by
    simp only [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr,Pi.sub_apply,Real.norm_eq_abs,abs_lt,not_le]

theorem Describes.relative {F : Frame X m} {D U : Set X} (h : Describes F D) (hu : IsOpen U) :
    Captures F (D ∩ U) := by
  classical
  obtain ⟨A,hA,rfl⟩ := F.embedding.isInducing.isOpen_iff.mp hu
  intro K hk hs
  have he (x : K) := Metric.isOpen_iff.mp hA _ (hs x.prop).2
  choose r hr hsub using he
  let V (x : K) := Metric.ball (F.map x) (r x)
  have hc : F.map '' K ⊆ ⋃ x, V x := by
    rintro z ⟨x,hx,rfl⟩
    exact mem_iUnion_of_mem ⟨x,hx⟩ (Metric.mem_ball_self (hr ⟨x,hx⟩))
  obtain ⟨s,hs'⟩ := (hk.image F.map.continuous).elim_finite_subcover V (fun _ => Metric.isOpen_ball) hc
  let B : Set (RealSpace m) := {z | ∃ x : s, z ∈ V x.val}
  have hb : Described (fun z => z ∈ B) := Described.any (fun x : s => ball _ _ (hr x.val))
  refine ⟨D ∩ F.map ⁻¹' B,fun x hx => ⟨(hs hx).1,?_⟩,?_,?_⟩
  · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs' ⟨_,hx,rfl⟩)
    exact ⟨⟨i,hi⟩,hx'⟩
  · exact fun _ ⟨hx,⟨i,hi⟩⟩ => ⟨hx,hsub i.val hi⟩
  · exact (h.both hb).of_iff fun _ =>
      ⟨fun ⟨⟨x,hx,hz⟩,hy⟩ => ⟨x,⟨hx,show F.map x ∈ B from hz.symm ▸ hy⟩,hz⟩,
       fun ⟨x,⟨hx,hy⟩,hz⟩ => ⟨⟨x,hx,hz⟩,hz ▸ hy⟩⟩

theorem Describes.open' {F : Frame X m} (h : Describes F univ) {U : Set X} (hu : IsOpen U) :
    Captures F U := by simpa only [univ_inter] using h.relative hu

theorem capture {F : Frame X m} {U : Set X} (h : Captures F U) {c : Chain X n}
    (hc : c ∈ (ordinary U).space n) : ∃ V ⊆ U, Describes F V ∧ c ∈ (ordinary V).space n := by
  have ht : Stokes.trace c.support ⊆ U := iUnion_subset fun σ => range_subset_iff.mpr (hc σ.prop)
  obtain ⟨V,hV,hVU,hd⟩ := h _ (Stokes.trace_compact c.support) ht
  exact ⟨V,hVU,hd,within_mono hV _ (Stokes.trace_supported _ (Finset.Subset.refl _))⟩

theorem Captures.same {F : Frame X m} {U : Set X} (h : Captures F U) :
    Same (active F.map U) (ordinary U) := by
  constructor
  · intro n c hc hz
    obtain ⟨V,hv,hd,hc'⟩ := capture h hc
    obtain ⟨b,hb,t,ht,he⟩ := (semialgebraic F hd).onto n c hc' hz
    exact ⟨b,supports_mono (active_le _ V hv n) hb,t,within_mono hv _ ht,he⟩
  · intro n c hc t ht he
    obtain ⟨V,hv,hd,ht'⟩ := capture h ht
    have hc' : c ∈ (ordinary V).space n := he.symm ▸ (ordinary V).bound ht'
    obtain ⟨s,hs,he'⟩ := (semialgebraic F hd).fills n c (fun _ hi => ⟨hc' hi,(hc hi).2⟩) t ht' he
    exact ⟨s,supports_mono (active_le _ V hv _) hs,he'⟩

theorem Captures.bijective {F : Frame X m} {U : Set X} (h : Captures F U) :
    Bijective (comparison F.map U).h :=
  Cochains.same (A := active F.map U) (B := ordinary U) (fun _ _ hσ => hσ.1) h.same

end hCompact

end
end SharpPeriods.Cochains
