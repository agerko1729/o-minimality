module

public import PeriodBoundaryFlag.Reduction

@[expose] public section

/-!
# Coordinates of a fitted submodule and the converse
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Adapted bases and direct complements
-/

section d1align

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def Fits (A : Set M) (P : Submodule R M) := P ≤ Submodule.span R (A∩P)
theorem Fits.mono {A B : Set M} {P : Submodule R M} (h : Fits A P) (a : A⊆B) : Fits B P :=
  h.trans (Submodule.span_mono (inter_subset_inter_left _ a))
theorem Fits.sup {A : Set M} {P Q : Submodule R M} (h : Fits A P) (q : Fits A Q) : Fits A (P⊔Q) :=
  sup_le (h.trans (Submodule.span_mono fun _ hv => ⟨hv.1,(le_sup_left : P≤P⊔Q) hv.2⟩))
    (q.trans (Submodule.span_mono fun _ hv => ⟨hv.1,(le_sup_right : Q≤P⊔Q) hv.2⟩))
theorem Fits.bottom (A : Set M) : Fits A (⊥ : Submodule R M) := bot_le

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M]
theorem complement (P Q : Submodule R M) (h : Saturated P) :
    ∃ B : Submodule R M,Disjoint P B ∧ (P⊓Q)⊔B = Q := by
  obtain ⟨s,hs⟩ := retraction _ (h.comap Q.subtype)
  let B := s.ker.map Q.subtype
  refine ⟨B, Submodule.disjoint_def.mpr ?_, le_antisymm (sup_le inf_le_right ?_) ?_⟩
  · rintro x hx ⟨y,hy,rfl⟩
    have he : (⟨y,hx⟩ : Below Q P) = 0 := (hs ⟨y,hx⟩).symm.trans hy
    exact congrArg (fun v : Below Q P => v.val.val) he
  · rintro x ⟨y,hy,rfl⟩
    exact y.prop
  intro x hx
  let y : Q := ⟨x,hx⟩
  let v := s y
  have h' : y-v.val∈s.ker := by change s (y-v.val)=0;rw [map_sub,hs,sub_self]
  exact Submodule.mem_sup.mpr ⟨v.val.val,⟨v.prop,v.val.prop⟩,_,⟨y-v.val,h',rfl⟩,add_sub_cancel _ _⟩

variable [Module.IsTorsionFree R M]
theorem exists_set (P : Submodule R M) : ∃ A : Set M,LinearIndepOn R id A ∧ Submodule.span R A = P := by
  let b := Module.finBasis R P
  have h : LinearIndependent R (P.subtype ∘ b) :=
    (P.subtype.linearIndependent_iff (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).mpr b.linearIndependent
  refine ⟨_,h.linearIndepOn_id,?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

theorem add_layer {A : Set M} {P Q : Submodule R M} (h : Saturated P) (hi : LinearIndepOn R id A)
    (hs : Submodule.span R A = P) (hf : Fits A (P⊓Q)) :
    ∃ B,A⊆B ∧ LinearIndepOn R id B ∧ Submodule.span R B = P⊔Q ∧ Fits B Q := by
  obtain ⟨U,hd,hu⟩ := complement P Q h
  obtain ⟨B,hb,he⟩ := exists_set U
  have fit : Fits B U := by
    have hl : B⊆U := he ▸ Submodule.subset_span
    rw [Fits,inter_eq_self_of_subset_left hl,he]
  refine ⟨A∪B,subset_union_left,hi.union hb (by simpa only [image_id,hs,he] using hd),?_,?_⟩
  · rw [Submodule.span_union,hs,he,← hu,←sup_assoc,sup_inf_self]
  rw [←hu]
  exact (hf.mono subset_union_left).sup (fit.mono subset_union_right)

end d1align

/-!
## Extending an adapted basis across a weight layer
-/

section d1layer

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
  {F : ℤ → Submodule R M} (d : Antitone F) {lo hi : ℤ} (hl : F lo = ⊤) (hh : F hi = ⊥)
variable {P Q : Submodule R M} (h : P≤Q) (s : Saturated Q) (hs : ∀p,Saturated (F p ⊔ P))
  {A : Set M} (a : LinearIndepOn R id A) (b : Submodule.span R A = P) (c : ∀p, Fits A (P⊓F p))
include d hh h s hs a b c
theorem layer_to (k : ℤ) (hk : k≤hi) :
    ∃ B,A⊆B ∧ LinearIndepOn R id B ∧ Submodule.span R B = P ⊔ Q ⊓ F k ∧
      ∀j,k≤j → Fits B (Q⊓F j) := by
  induction k,hk using Int.leInductionDown with
  | base =>
    refine ⟨A,Subset.rfl,a,by rw [b,hh,inf_bot_eq,sup_bot_eq],fun j hj => ?_⟩
    rw [bot_unique ((d hj).trans hh.le),inf_bot_eq]
    exact Fits.bottom _
  | pred k _ ih =>
    obtain ⟨B,ha,hb,he,hf⟩ := ih
    let L := Q ⊓ F k
    let T := Q ⊓ F (k-1)
    have ht : L ≤ T := inf_le_inf_left _ (d (by omega))
    have su : Saturated (P ⊔ L) := by
      rw [sup_comm,show L = Q ⊓ F k from rfl,inf_sup_assoc_of_le _ h]
      exact s.inf (hs k)
    have fi : Fits B ((P⊔L)⊓T) := by
      rw [sup_comm P,sup_inf_assoc_of_le _ ht]
      refine (hf k le_rfl).sup ?_
      rw [show P⊓T=P⊓F (k-1) by unfold T;rw [←inf_assoc,inf_eq_left.mpr h]]
      exact (c _).mono ha
    obtain ⟨C,hBC,hC,he',hT⟩ := add_layer su hb he fi
    refine ⟨C,ha.trans hBC,hC,by rw [he',sup_assoc,sup_eq_right.mpr ht],fun j hj => ?_⟩
    by_cases hj' : k≤j
    · exact (hf j hj').mono hBC
    rwa [show j=k-1 by omega]

include hl in
theorem layer :
    ∃ B,A⊆B ∧ LinearIndepOn R id B ∧ Submodule.span R B = Q ∧ ∀j, Fits B (Q⊓F j) := by
  let k := min lo hi
  have ht : F k=⊤ := top_unique (hl.ge.trans (d (min_le_left _ _)))
  obtain ⟨B,hAB,hB,he,hf⟩ := layer_to d hh h s hs a b c k (min_le_right _ _)
  rw [ht,inf_top_eq,sup_eq_right.mpr h] at he
  refine ⟨B,hAB,hB,he,fun j => ?_⟩
  rcases le_total k j with hx|hx
  · exact hf j hx
  have he' := hf k le_rfl
  rw [top_unique (ht.ge.trans (d hx))]
  rwa [ht] at he'

end d1layer

/-!
## A simultaneous integral basis for the two filtrations
-/

section d1weights

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
  {F : ℤ → Submodule R M} (d : Antitone F) {lo hi : ℤ} (hl : F lo = ⊤) (hh : F hi = ⊥)
variable {l : ℕ} {W : Fin (l+1) → Submodule R M} (w : Monotone W) (h₀ : W 0 = ⊥) (h₁ : W (Fin.last l) = ⊤)
  (hs : Compatible F W)
include d hl hh w h₀ hs
theorem weights (i : Fin (l+1)) :
    ∃A: Set M, LinearIndepOn R id A ∧ Submodule.span R A = W i ∧ ∀j ≤ i,∀p,Fits A (W j ⊓ F p) := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨A,ha,hb⟩ := exists_set (W 0)
    refine ⟨A,ha,hb,fun j hj p => ?_⟩
    rw [show j=0 from bot_unique hj,h₀,bot_inf_eq]
    exact Fits.bottom _
  | succ i ih =>
    obtain ⟨A,ha,hb,hc⟩ := ih
    have he : Saturated (W i.succ) := by simpa only [hh,bot_sup_eq] using hs i.succ hi
    obtain ⟨B,u,a,b,c⟩ := layer d hl hh (w (Fin.castSucc_le_succ i)) he (hs _) ha hb (hc _ le_rfl)
    refine ⟨B,a,b,fun j hj p => ?_⟩
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact (hc j (show j.val ≤ i.val from Nat.lt_succ_iff.mp hj) p).mono u
    exact c p

def Adapted (F : ℤ → Submodule R M) (W : Fin (l+1) → Submodule R M)
    {ι : Type} (b : Module.Basis ι R M) := ∀i p, Fits (range b) (W i ⊓ F p)

include h₁ in
theorem simultaneous : ∃b : Module.Basis (Fin (Module.finrank R M)) R M,Adapted F W b := by
  obtain ⟨A,hA,he,hf⟩ := weights d hl hh w h₀ hs (Fin.last l)
  have hr : range (fun v : A => id v.val) = A := Subtype.range_val
  have ht : ⊤ ≤ Submodule.span R (range (fun v : A => id v.val)) := by rw [hr,he,h₁]
  let b := Module.Basis.mk hA.linearIndependent ht
  have _ := hA.linearIndependent.finite
  let _ := Fintype.ofFinite A
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e,fun i p => ?_⟩
  have hu : range (b.reindex e) = A := by
    rw [Module.Basis.range_reindex,show ⇑b=(fun v : A => id v.val) from Module.Basis.coe_mk _ _,hr]
  rw [hu]
  exact hf _ (Fin.le_last _) _

end d1weights

/-!
## Coordinates of a fitted submodule and the converse
-/

section d1fits

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {ι : Type} [Fintype ι] {P : Submodule R M} {b : Module.Basis ι R M}
theorem Fits.coordinates (h : Fits (range b) P) (x : M) : x∈P ↔ ∀i,b i∉P → b.repr x i=0 := by
  constructor
  · intro hx i hi
    change x∈(b.coord i).ker
    apply Submodule.span_le.mpr _ (h hx)
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    change b.repr (b j) i=0
    rw [b.repr_self_apply,ite_eq_right (show j≠i by rintro rfl;exact hi hj)]
  intro hx
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : b i∈P
  · exact P.smul_mem _ hi
  rw [hx i hi,zero_smul];exact P.zero_mem

variable [IsDomain R]
theorem Fits.saturated (h : Fits (range b) P) : Saturated P := by
  intro a ha x hx
  apply (h.coordinates x).mpr
  intro i hi
  have hz := (h.coordinates _).mp hx i hi
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

variable [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
  {l : ℕ} (F : ℤ → Submodule R M) (W : Fin (l+1) → Submodule R M)
theorem basis_iff (d : Antitone F) (w : Monotone W) (hf : ∃p,F p=⊤) (hf' : ∃p,F p=⊥)
    (h₀ : W 0=⊥) (h₁ : W (Fin.last l)=⊤) :
    FreeGrades F W ↔ ∃b : Module.Basis (Fin (Module.finrank R M)) R M,Adapted F W b := by
  rw [criterion F W w d hf h₁]
  obtain ⟨lo,hl⟩ := hf
  obtain ⟨hi,hh⟩ := hf'
  refine ⟨simultaneous d hl hh w h₀ h₁,?_⟩
  rintro ⟨b,hb⟩ i p
  have a : Fits (range b) (F p) := by simpa only [h₁,top_inf_eq] using hb (Fin.last l) p
  have c : Fits (range b) (W i) := by simpa only [hl,inf_top_eq] using hb i lo
  exact (a.sup c).saturated

end d1fits

end
end SharpPeriods.BoundaryFlag
