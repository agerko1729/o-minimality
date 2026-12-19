module

public import PeriodLeray.Rows

@[expose] public section

/-! # Deleting charts and the kernel of restriction -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.Leray

variable {m l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering l K) (f : Fin m → Fin l)

theorem orientation {α β : Type} [LinearOrder α] [LinearOrder β] (g : α → β) (h : Injective g) (s : Finset α) :
    Cube.send g s (s.image g) * Cube.send g s (s.image g) = 1 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have he : g a ∉ s.image g := by
      rintro hu
      obtain ⟨b,hb,hc⟩ := Finset.mem_image.mp hu
      exact (ha b hb).ne (h hc).symm
    rw [Cube.send_insert g ha,Finset.image_insert,Cube.cone,ite_eq_left (Finset.mem_insert_self _ _),
      Finset.erase_insert he,mul_mul_mul_comm,Cube.parity_sq,ih,one_mul]

theorem place_inj (h : Injective f) : Injective (Change.place f) := by
  intro a b he
  cases a using Fin.cases with
  | zero => exact ((Change.zero_iff f b).mp (he.symm.trans (Change.at_zero f))).symm
  | succ a =>
    cases b using Fin.cases with
    | zero => simp only [Change.at_zero,Change.at_chart,Fin.succ_ne_zero] at he
    | succ b => simpa only [Change.at_chart,Fin.succ_inj,h.eq_iff] using he

theorem target_inj (h : Injective f) : Injective (Change.target f) := fun i j he =>
  setAt_injective (Finset.image_injective (place_inj f h)
    ((Change.set_target f i).symm.trans ((congrArg setAt he).trans (Change.set_target f j))))

theorem squared (h : Injective f) (i : Index m) : Change.weight f i * Change.weight f i = 1 := by
  rw [Change.weight,Change.entry,Change.set_target]
  exact orientation _ (place_inj f h) _

theorem same_level (h : Injective f) (i : Index m) :
    (shape l).level (Change.target f i) = (shape m).level i :=
  (Change.entry_support f (show Change.weight f i ≠ 0 by
    intro he
    have := squared f h i
    simp [he] at this)).2

def deleted := (Set.range (Change.target f))ᶜ

theorem kernel (h : Injective f) (x : A.cochains.Cochain) :
    total A f x = 0 ↔ x ∈ supported A (deleted f) := by
  constructor
  · intro hx n i hi
    obtain ⟨j,rfl⟩ := not_not.mp hi
    have he := congrFun (congrFun hx n) j
    have hp := congrArg (fun u => algebraMap ℂ K (Change.weight f j) • u) he
    simpa only [total_apply,smul_smul,← map_mul,squared f h,map_one,one_smul,Pi.zero_apply,smul_zero] using hp
  intro hx
  funext n i
  rw [total_apply,hx n _ (not_not.mpr (mem_range_self i)),smul_zero]
  rfl

def extend (u : (shift A f).cochains.Cochain) : A.cochains.Cochain :=
  fun n => ∑ i,Pi.single (M:=A.cochains.Space n) (Change.target f i) (algebraMap ℂ K (Change.weight f i) • u n i)

theorem extend_eq (h : Injective f) (u : (shift A f).cochains.Cochain) (n : ℕ) (i : Index m) :
    extend A f u n (Change.target f i) = algebraMap ℂ K (Change.weight f i) • u n i := by
  rw [extend,Finset.sum_apply,Finset.sum_eq_single i]
  · exact Pi.single_eq_same ..
  · intro j _ he
    exact Pi.single_eq_of_ne ((target_inj f h).ne he.symm) _
  simp

theorem lift (h : Injective f) {k : ℕ} {u : (shift A f).cochains.Cochain} (hu : u ∈ (shift A f).cochains.grade k) :
    ∃ x ∈ A.cochains.grade k, total A f x = u := by
  refine ⟨extend A f u,fun n i hi => ?_,funext fun n => funext fun i => ?_⟩
  · by_cases he : i ∈ range (Change.target f)
    · obtain ⟨j,rfl⟩ := he
      rw [same_level f h] at hi
      rw [extend_eq _ _ h,hu _ _ hi,smul_zero]
    rw [extend,Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (fun e => he ⟨j,e.symm⟩) _
  rw [total_apply,extend_eq _ _ h,smul_smul,← map_mul,squared f h,map_one,one_smul]

end SharpPeriods.Leray


end

/-! # Cohomology of a subcover with acyclic complement -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.Leray

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering l K) (f : Fin m → Fin l) (h : Injective f) (ha : Acyclic A (deleted f))

include h ha in
theorem lift_cycle : Surjective (cycles A f k) := by
  intro z
  obtain ⟨x,hx,he⟩ := lift A f h z.2.1
  have hd : A.cochains.D x ∈ A.cochains.cycles (k+1) := A.cochains.complex A.cancel (k+1) ⟨x,hx,rfl⟩
  have hn : total A f (A.cochains.D x) = 0 := by rw [total_D,he]; exact z.2.2
  obtain ⟨y,hy,hz,_,hw⟩ := ha _ _ ((kernel A f h _).mp hn) hd
  have hc : x-y ∈ A.cochains.cycles k := ⟨Submodule.sub_mem _ hx hz,show A.cochains.D (x-y) = 0 by rw [map_sub,hw,sub_self]⟩
  refine ⟨⟨x-y,hc⟩,Subtype.ext ?_⟩
  change total A f (x-y) = z.val
  rw [map_sub,he,(kernel A f h _).mpr hy,sub_zero]

include h ha in
theorem exactness {x : A.cochains.Cochain} (hx : x ∈ A.cochains.cycles k) (he : total A f x ∈ (shift A f).cochains.boundaries k) :
    x ∈ A.cochains.boundaries k := by
  cases k with
  | zero =>
    obtain ⟨y,_,_,hg,hw⟩ := ha 0 _ ((kernel A f h _).mp he) hx
    rw [hg rfl,map_zero] at hw
    exact hw.symm
  | succ k =>
    obtain ⟨y,hy,hg⟩ := he
    obtain ⟨v,hv,hh⟩ := lift A f h hy
    have hp : total A f (x-A.cochains.D v) = 0 := by rw [map_sub,total_D,hh,hg,sub_self]
    have hc := Submodule.sub_mem _ hx (A.cochains.complex A.cancel (k+1) ⟨v,hv,rfl⟩)
    obtain ⟨w,_,hw,_,hq⟩ := ha _ _ ((kernel A f h _).mp hp) hc
    exact ⟨w+v,Submodule.add_mem _ hw hv,by rw [map_add,hq,sub_add_cancel]⟩

include h ha in
theorem restriction (k : ℕ) : Bijective (induced A f k) := by
  constructor
  · intro u v he
    obtain ⟨x,rfl⟩ := A.cochains.surj k u
    obtain ⟨y,rfl⟩ := A.cochains.surj k v
    rw [induced_class,induced_class,(shift A f).cochains.same] at he
    rw [A.cochains.same]
    refine exactness A f h ha (Submodule.sub_mem _ x.2 y.2) ?_
    rw [map_sub]
    exact he
  intro u
  obtain ⟨v,rfl⟩ := (shift A f).cochains.surj k u
  obtain ⟨w,rfl⟩ := lift_cycle A f h ha v
  exact ⟨_,induced_class A f k w⟩

theorem in_range (j : Index l) :
    j ∈ Set.range (Change.target f) ↔ ∀ a ∈ setAt j, a ∈ Set.range (Change.place f) := by
  constructor
  · rintro ⟨i,rfl⟩ a ha
    rw [Change.set_target] at ha
    exact ⟨_,(Finset.mem_image.mp ha).choose_spec.2⟩
  intro hp
  let S := Finset.univ.filter fun a => Change.place f a ∈ setAt j
  have he : S.image (Change.place f) = setAt j := by
    ext a
    simp only [S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨b,hb,rfl⟩;exact hb
    intro ha
    obtain ⟨b,rfl⟩ := hp a ha
    exact ⟨b,ha,rfl⟩
  have hh : Active S := (Change.image_active f _).mp (he.symm ▸ active j)
  exact ⟨index S hh,setAt_injective (by rw [Change.set_target,setAt_index,he])⟩

theorem upper : Upper (deleted f) := fun i j hij hi hj =>
  hi ((in_range f i).mpr (fun _ ha => (in_range f j).mp hj _ (hij ha)))

def star (a : Fin l) : Set (Index l) := {i | a.succ ∈ setAt i}

theorem deleted_one (d : Fin (m+1)) : deleted d.succAbove = star d := by
  have he (a : Vertex (m+1)) : a ∈ Set.range (Change.place d.succAbove) ↔ a ≠ d.succ := by
    cases a using Fin.cases with
    | zero => exact iff_of_true ⟨_,Change.at_zero _⟩ (Fin.succ_ne_zero _).symm
    | succ a =>
      have hs := Set.ext_iff.mp (Fin.range_succAbove d) a
      constructor
      · rintro ⟨b,hb⟩
        cases b using Fin.cases with
        | zero => exact ((Fin.succ_ne_zero a) (hb.symm.trans (Change.at_zero _))).elim
        | succ b =>
          rw [Change.at_chart,Fin.succ_inj] at hb
          exact fun hh => hs.mp ⟨b,hb⟩ (Fin.succ_inj.mp hh)
      intro ha
      obtain ⟨b,hb⟩ := hs.mpr (fun hh => ha (congrArg Fin.succ hh))
      exact ⟨b.succ,by rw [Change.at_chart,hb]⟩
  ext j
  simp only [deleted,mem_compl_iff,in_range,he,star,mem_ofPred_eq]
  exact ⟨fun h => not_not.mp fun hn => h (fun _ hx e => hn (e ▸ hx)),fun hx h => h _ hx rfl⟩

end SharpPeriods.Leray
