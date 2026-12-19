module

public import PeriodGauss.Filtered

@[expose] public section

/-!
# Integral de Rham cohomology from the fixed-degree Čech complexes
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Finiteness of the image of cohomology
-/

section Finite

variable {R U V Z : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup Z] [Module R Z]

/-- For finiteness of the image of f, it suffices to control
the image of g and the f-image of its kernel. -/
theorem finite_image (f : U →ₗ[R] V) (g : U →ₗ[R] Z) (hg : g.range.FG) (h : (g.ker.map f).FG) : f.range.FG := by
  let W := (g.prod f).range
  let a := LinearMap.fst R Z V
  let b := LinearMap.snd R Z V
  have ha : (W.map a).FG := hg.of_le (by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩)
  have he : W ⊓ a.ker ≤ (g.ker.map f).map (LinearMap.inr R Z V) := by
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact ⟨f x,⟨x,hx,rfl⟩,Prod.ext (show g x = 0 from hx).symm rfl⟩
  have hw := Submodule.fg_of_fg_map_of_fg_inf_ker a ha ((h.map _).of_le he)
  exact (hw.map b).of_le (by rintro _ ⟨x,rfl⟩; exact ⟨(g.prod f) x,⟨x,rfl⟩,rfl⟩)

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {C : Groups K M}
  {S : Subring K} {Λ : Submodule S M}

theorem Groups.Finite.dimension (h : C.Finite S Λ) : Module.Finite K C.Cohomology := by
  obtain ⟨w,hw⟩ := h.finite
  refine ⟨w,top_unique (h.spans.trans (Submodule.span_le.mpr ?_))⟩
  rw [← hw]
  exact Submodule.span_le_restrictScalars S K _

end Finite

/-!
## Finite generation for the total integral cohomology of a filtered complex
-/

section Column

variable {R W : Type*} [CommRing R] {s : ℕ} {V : Fin s → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [AddCommGroup W] [Module R W]
  (d : (∀ i, V i) →ₗ[R] (∀ i, V i)) (e : ∀ i, V i →ₗ[R] V i)

def slice (k : ℕ) : Submodule R (∀ i, V i) where
  carrier := {x | d x = 0 ∧ Above id k x}
  zero_mem' := ⟨map_zero _,fun _ _ => rfl⟩
  add_mem' a b := ⟨by rw [map_add,a.1,b.1,add_zero],fun i hi => by rw [Pi.add_apply,a.2 i hi,b.2 i hi,add_zero]⟩
  smul_mem' a _ h := ⟨by rw [map_smul,h.1,smul_zero],fun i hi => by rw [Pi.smul_apply,h.2 i hi,smul_zero]⟩

def column (j : Fin s) : slice d j.val →ₗ[R] (V j ⧸ (e j).range) :=
  ((e j).range.mkQ.comp (LinearMap.proj j)).domRestrict (slice d j.val)

variable {d e} (ht : Triangular id d.toAddMonoidHom (fun i => (e i).toAddMonoidHom))

include ht in
theorem column_image (j : Fin s) : (column d e j).range ≤ (e j).ker.map (e j).range.mkQ := by
  rintro _ ⟨x,rfl⟩
  refine ⟨x.val j,?_,rfl⟩
  exact (ht j _ x.2.2).symm.trans (congrFun x.2.1 j)

variable (hd : ∀ x, d (d x) = 0)

include ht hd in
theorem column_kernel (j : Fin s) (x : slice d j.val) (hx : x ∈ (column d e j).ker) :
    ∃ y ∈ slice d (j.val+1), x.val-y ∈ d.range := by
  have he : x.val j ∈ (e j).range := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨b,hb⟩ := he
  let z : ∀ i, V i := Pi.single j b
  have hz : Above id j.val z := fun i hi => by
    have hh : i ≠ j := fun h => by subst i; exact lt_irrefl _ hi
    simp [z,hh]
  refine ⟨x.val - d z,⟨by rw [map_sub,x.2.1,hd,sub_self],?_⟩,⟨z,by abel⟩⟩
  intro i hi
  rw [Pi.sub_apply,sub_eq_zero]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
  · exact (x.2.2 i h).trans ((ht.stable _ hz i h).symm)
  · have hi : i = j := Fin.ext h
    subst i
    have hu : d z j = e j (z j) := ht j z hz
    rw [hu,show z j = b from Pi.single_eq_same ..,hb]

def finiteCohomology {Z : Type*} [AddCommGroup Z] [Module R Z] (a : Z →ₗ[R] Z) := (a.ker.map a.range.mkQ).FG

variable [IsNoetherianRing R] (he : ∀ i, finiteCohomology (e i)) (f : (∀ i, V i) →ₗ[R] W)
  (hf : ∀ x, f (d x) = 0)

include ht hd he hf in
theorem finite_slice (j : Fin s) (hi : ((slice d (j.val+1)).map f).FG) : ((slice d j.val).map f).FG := by
  let g := column d e j
  have hg : g.range.FG := (he j).of_le (column_image ht j)
  let q := f.domRestrict (slice d j.val)
  have hq : g.ker.map q ≤ (slice d (j.val+1)).map f := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,z,hz⟩ := column_kernel ht hd j x hx
    have ht : f x.val = f y := sub_eq_zero.mp (by rw [← map_sub,← hz,hf])
    exact ⟨y,hy,ht.symm⟩
  rw [← LinearMap.range_domRestrict]
  exact finite_image q g hg (hi.of_le hq)

include ht hd he hf in
theorem finite_total_image : (d.ker.map f).FG := by
  have hw (k : ℕ) : ∀ j, j+k = s → ((slice d j).map f).FG := by
    induction k with
    | zero =>
      intro j hj
      have hy : slice d j = ⊥ := by
        refine bot_unique fun x hx => ?_
        change x = 0
        exact funext fun i => hx.2 i (by change i.val < j; omega)
      rw [hy,Submodule.map_bot]
      exact Submodule.fg_bot
    | succ k ih =>
      intro j hj
      exact finite_slice ht hd he f hf ⟨j,by omega⟩ (ih (j+1) (by omega))
  have h₀ : slice d 0 = d.ker := by
    ext x
    exact and_iff_left (fun _ h => (Nat.not_lt_zero _ h).elim)
  rw [← h₀]
  exact hw s 0 (by simp)

include ht hd he in
theorem finite_total : finiteCohomology d :=
  finite_total_image ht hd he d.range.mkQ (fun x => (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩)

end Column

/-!
## Integral de Rham cohomology from the fixed-degree Čech complexes
-/

section Columns

open SharpPeriods.Lattice Arithmetic Descent Horizontal.Principal

variable {K : Type} {M : Type*} [Field K] [AddCommGroup M] [Module K M]
  (C : Groups K M) {S : Subring K} (Λ : Submodule S M)
  {k : ℕ} (V : Fin k → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module S (V i)]

/-- The same integral complex grouped by relative form degree.
Only representatives of the specified cohomology group have
to lift into this total complex. -/
structure Columns where
  differential : (∀ i, V i) →ₗ[S] (∀ i, V i)
  cech : ∀ i, V i →ₗ[S] V i
  square : ∀ x, differential (differential x) = 0
  diagonal : Triangular id differential.toAddMonoidHom (fun i => (cech i).toAddMonoidHom)
  map : (∀ i, V i) →ₗ[S] M
  exact : ∀ x, map (differential x) ∈ C.exact
  closed : ∀ x ∈ Λ, x ∈ C.closed → ∃ y ∈ differential.ker, map y = x

namespace Columns

variable {C Λ V} (T : Columns C Λ V)

def Coherent := ∀ i, finiteCohomology (T.cech i)

theorem finite_classes (hs : Generated S) (hf : T.Coherent) : (C.classes S Λ).FG := by
  let : IsNoetherianRing S := hs.noetherian
  let f := (C.quotient.restrictScalars S).comp T.map
  have h (x) : f (T.differential x) = 0 := (C.class_zero (C.le (T.exact x))).mpr (T.exact x)
  apply (finite_total_image T.diagonal T.square hf f h).of_le
  intro v hv
  obtain ⟨x,hx,hc,rfl⟩ := (C.mem_classes S Λ _).mp hv
  obtain ⟨y,hy,rfl⟩ := T.closed _ hx hc
  exact ⟨y,hy,rfl⟩

theorem finite (hs : Generated S) (hf : T.Coherent) (hd : ⊤ ≤ Submodule.span K (C.classes S Λ : Set C.Cohomology)) :
    C.Finite S Λ := ⟨hs,T.finite_classes hs hf,hd⟩

end Columns

namespace Groups

variable {C Λ}

theorem spans_of_clear (h : ∀ x ∈ C.closed, ∃ z : K, z ≠ 0 ∧ z • x ∈ Λ) :
    ⊤ ≤ Submodule.span K (C.classes S Λ : Set C.Cohomology) := by
  intro v _
  obtain ⟨x,hx,rfl⟩ := C.rep_exists v
  obtain ⟨z,hz,hz'⟩ := h _ hx
  let U := Submodule.span K (C.classes S Λ : Set C.Cohomology)
  have hm : C.quotient (z • x) ∈ U :=
    Submodule.subset_span ((C.mem_classes S Λ _).mpr ⟨_,hz',C.closed.smul_mem _ hx,rfl⟩)
  simpa only [map_smul,smul_smul,inv_mul_cancel₀ hz,one_smul] using U.smul_mem z⁻¹ hm

end Groups

end Columns

end
end SharpPeriods.Gauss
