module

public import PeriodDeligneDimension

@[expose] public section

/-! # Extending a common basis across each pair of levels -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBiflag
open Module
variable {K V:Type} [Field K] [AddCommGroup V] [Module K V]

def Fits (s:Set V) (H:Submodule K V) : Prop := H ≤ Submodule.span K (s∩H)

theorem larger {s t:Set V} {H:Submodule K V} (u:s⊆t) (e:Fits s H) : Fits t H :=
  e.trans (Submodule.span_mono (inter_subset_inter_left _ u))

theorem extend (H T:Submodule K V) {s:Set V} (l:LinearIndepOn K id s)
    (h:s⊆(T:Set V)∪H) (e:Fits s (T⊓H)) :
    ∃t:Set V,s⊆t ∧ LinearIndepOn K id t ∧ t⊆(T:Set V)∪H ∧ Fits t H := by
  have a : s⊆s∪H := subset_union_left
  let t := l.extend a
  have v : s⊆t := l.subset_extend a
  have z : t⊆(T:Set V)∪H := (l.extend_subset a).trans (union_subset h subset_union_right)
  refine ⟨t,v,l.linearIndepOn_extend a,z,?_⟩
  let B := Submodule.span K (t∩H)
  have b : B≤H := Submodule.span_le.mpr inter_subset_right
  have g : H≤Submodule.span K t := by
    rw [l.span_extend_eq_span a]
    exact fun _ hx => Submodule.subset_span (Or.inr hx)
  have r : Submodule.span K t≤T⊔B := by
    refine Submodule.span_le.mpr fun x hx => ?_
    rcases z hx with y|y
    · exact (le_sup_left:T≤T⊔B) y
    exact (le_sup_right:B≤T⊔B) (Submodule.subset_span ⟨hx,y⟩)
  have w : T⊓H≤B := e.trans (Submodule.span_mono (fun _ u => ⟨v u.1,u.2.2⟩))
  intro x hx
  obtain ⟨y,hy,u,hu,rfl⟩ := Submodule.mem_sup.mp (r (g hx))
  exact B.add_mem (w ⟨hy,by simpa using H.sub_mem hx (b hu)⟩) hu

theorem column (T W:Submodule K V) (H:ℕ→Submodule K V) (m:Monotone H) (u:T≤W)
    {s:Set V} (l:LinearIndepOn K id s) (e:s⊆T) (n:ℕ) (a:∀j≤n,Fits s (T⊓H j)) :
    ∃t:Set V,s⊆t ∧ LinearIndepOn K id t ∧ t⊆(T:Set V)∪(↑(W⊓H n):Set V) ∧ ∀j≤n,Fits t (W⊓H j) := by
  have q (j:ℕ) : T ⊓ (W ⊓ H j)=T⊓H j := by rw [←inf_assoc,inf_eq_left.mpr u]
  induction n with
  | zero =>
    obtain ⟨t,h,b,c,d⟩ := extend (W⊓H 0) T l (e.trans subset_union_left) (by rw [q];exact a 0 le_rfl)
    exact ⟨t,h,b,c,fun _ hi => by rw [Nat.eq_zero_of_le_zero hi];exact d⟩
  | succ n ih =>
    obtain ⟨t,h,b,c,d⟩ := ih (fun i hi => a i (by omega))
    have p : W⊓H n≤W⊓H (n+1) := inf_le_inf_left _ (m (by omega))
    obtain ⟨v,x,y,z,f⟩ := extend (W⊓H (n+1)) T b
      (c.trans (union_subset_union_right _ p)) (by rw [q];exact larger h (a _ le_rfl))
    refine ⟨v,h.trans x,y,z,fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with g|g
    · subst j;exact f
    exact larger x (d j (by omega))

end SharpPeriods.DeligneBiflag


end

/-! ## Simultaneous basis of two finite filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBiflag
open Module
variable {K V:Type} [Field K] [AddCommGroup V] [Module K V]

variable (W H:ℕ→Submodule K V) (w:Monotone W) (h:Monotone H)
include w h
theorem both (m n:ℕ) : ∃t:Set V,LinearIndepOn K id t ∧ t⊆W m ∧
    ∀i≤m,∀j≤n,Fits t (W i⊓H j) := by
  induction m with
  | zero =>
    obtain ⟨t,_,a,b,c⟩ := column ⊥ (W 0) H h bot_le (linearIndepOn_empty K id) (empty_subset _) n
      (fun _ _ => by rw [bot_inf_eq];exact bot_le)
    exact ⟨t,a,b.trans (union_subset (bot_le:(⊥:Submodule K V)≤W 0) (fun _ y => y.1)),fun _ e => by rw [Nat.eq_zero_of_le_zero e];exact c⟩
  | succ m ih =>
    obtain ⟨s,l,e,f⟩ := ih
    have g := w (Nat.le_succ m)
    obtain ⟨t,a,b,c,d⟩ := column _ _ H h g l e n (f _ le_rfl)
    refine ⟨t,b,c.trans (union_subset g (fun _ y => y.1)),fun i hi j hj => ?_⟩
    rcases eq_or_lt_of_le hi with t'|t'
    · subst i;exact d j hj
    exact larger a (f i (by omega) j hj)

theorem basis [FiniteDimensional K V] (m n r:ℕ) (q:finrank K V=r) (a:W m=⊤) (b:H n=⊤) :
    ∃C:Basis (Fin r) K V,∀i≤m,∀j≤n,Fits (range C) (W i ⊓ H j) := by
  obtain ⟨s,l,_,f⟩ := both W H w h m n
  have g := f m le_rfl n le_rfl
  rw [a,b,inf_top_eq] at g
  have p : ⊤≤Submodule.span K (range (Subtype.val:s→V)) := by
    rw [Subtype.range_val]
    exact g.trans (Submodule.span_mono inter_subset_left)
  let B : Basis s K V := Basis.mk l p
  have := B.linearIndependent.finite
  let _ := Fintype.ofFinite s
  let v := Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans q)
  let C := B.reindex v
  have e : s⊆range C := by
    intro x hx
    refine ⟨v ⟨x,hx⟩,?_⟩
    simp only [C,B,Basis.reindex_apply,Equiv.symm_apply_apply]
    exact Basis.mk_apply l p _
  exact ⟨C,fun i hi j hj => larger e (f i hi j hj)⟩

end SharpPeriods.DeligneBiflag


end

/-! ## Integral weights and Hodge indices on a common complex basis -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBiflag
open Module
variable {K V:Type} [Field K] [AddCommGroup V] [Module K V]

theorem level (H:ℤ→Submodule K V) (h:Monotone H) (a:H (-1)=⊥)
    {n:ℕ} (b:H n=⊤) {x:V} (hx:x≠0) : ∃i:Fin (n+1),∀p:ℤ,x∈H p ↔ (i.val:ℤ)≤p := by
  have hn : x∈H n := b.ge Submodule.mem_top
  have t : ∃i:ℕ,x∈H i := ⟨n,hn⟩
  refine ⟨⟨Nat.find t,Nat.lt_succ_of_le (Nat.find_min' t hn)⟩,fun p => ⟨fun hp => ?_,
    fun u => h u (Nat.find_spec t)⟩⟩
  have d : 0≤p := by
    by_contra! u
    exact hx (a.le (h (by omega) hp))
  have := Nat.find_min' t (show x∈H p.toNat by rwa [Int.toNat_of_nonneg d])
  change (↑(Nat.find t):ℤ)≤p
  omega

theorem finite_fits [FiniteDimensional K V] (A B:ℤ→Submodule K V) (a:Monotone A) (b:Monotone B)
    (n r:ℕ) (q:finrank K V=r) (d:A (-1)=⊥) (e:B (-1)=⊥) (f:A n=⊤) (g:B n=⊤) :
    ∃C:Basis (Fin r) K V,∀i j:ℤ,Fits (range C) (A i⊓B j) := by
  obtain ⟨C,u⟩ := basis (fun i => A i) (fun i => B i) (fun i j h => a (by omega))
    (fun i j h => b (by omega)) n n r q f g
  have cap (D:ℤ→Submodule K V) (m:Monotone D) (t:D n=⊤) {p:ℤ} (v:0≤p) : D p=D (↑(min p.toNat n):ℤ) := by
    by_cases h:p.toNat≤n
    · rw [min_eq_left h,Int.toNat_of_nonneg v]
    rw [min_eq_right (by omega),t,top_unique (t.ge.trans (m (show n≤p by omega)))]
  refine ⟨C,fun i j => ?_⟩
  by_cases m:i<0
  · rw [bot_unique ((a (show i≤-1 by omega)).trans d.le),bot_inf_eq];exact bot_le
  by_cases h:j<0
  · rw [bot_unique ((b (show j≤-1 by omega)).trans e.le),inf_bot_eq];exact bot_le
  rw [cap A a f (by omega : 0≤ i),cap B b g (by omega : 0≤j)]
  exact u _ (min_le_right ..) _ (min_le_right ..)

abbrev Indices (n r:ℕ) := Fin r→Fin (n+1)
abbrev pick {n r:ℕ} (w f:Indices n r) (i p:ℤ) : Set (Fin r) := {j|(w j).val≤ i ∧ p≤(f j).val}
def Adapted {n r:ℕ} (C:Basis (Fin r) K V) (w f:Indices n r) (W F:ℤ→Submodule K V) :=
  ∀i p,W i⊓F p=Submodule.span K (C '' pick w f i p)

theorem adapted [FiniteDimensional K V] (W F:ℤ→Submodule K V) (u:Monotone W) (t:Antitone F)
    (n r:ℕ) (q:finrank K V=r) (d:W (-1)=⊥) (e:F (n+1)=⊥) (a:W n=⊤) (b:F 0=⊤) :
    ∃(C:Basis (Fin r) K V) (w f:Indices n r),Adapted C w f W F := by
  let G (i:ℤ) := F (n-i)
  have m : Monotone G := fun _ _ h => t (by omega)
  have y : G (-1)=⊥ := by simpa [G] using e
  have z : G n=⊤ := by simpa [G] using b
  obtain ⟨C,h⟩ := finite_fits W G u m n r q d y a z
  choose w hw using fun j => level W u d a (C.ne_zero j)
  choose v hv using fun j => level G m y z (C.ne_zero j)
  let f : Indices n r := fun j => (v j).rev
  have l (j p) : C j∈F p ↔ p≤((f j).val:ℤ) := by
    rw [show F p=G (n-p) by simp [G],hv]
    change _ ↔ p≤(↑(n+1-((v j).val+1)):ℤ)
    omega
  refine ⟨C,w,f,fun i p => ?_⟩
  have x : range C∩↑(W i⊓F p)=C '' pick w f i p := by
    ext x
    constructor
    · rintro ⟨⟨j,rfl⟩,g,a⟩
      exact ⟨j,⟨(hw j i).mp g,(l j p).mp a⟩,rfl⟩
    rintro ⟨j,⟨g,a⟩,rfl⟩
    exact ⟨mem_range_self _,(hw j i).mpr g,(l j p).mpr a⟩
  rw [←x]
  refine le_antisymm ?_ (Submodule.span_le.mpr inter_subset_right)
  rw [show F p=G (n-p) by simp [G]]
  exact h _ _

end SharpPeriods.DeligneBiflag


end

/-! ## Specialization of a basis adapted to an effective mixed Hodge structure -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBiflag
open Module
variable {K V:Type} [Field K] [AddCommGroup V] [Module K V]

open DeligneGeometry DeligneEffective KashiwaraNumbers
variable {A B:Type} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    {L:Set A} {R:Set B} (M:Mixed L) (N:Mixed R) (e:Effective M) (g:Effective N)
    {n r:ℕ} (a:M.W n=⊤) (b:N.W n=⊤)

include e a in
theorem make (h:finrank ℂ A=r) :
    ∃(C:Basis (Fin r) ℂ A) (w f:Indices n r),Adapted C w f M.W M.F := by
  have := RationalHodge.finite M.full
  exact adapted M.W M.F M.up M.down n r h e.negative (DeligneDimension.hodge M e n a (by omega)) a e.zero

include e g a b in
theorem carry (u:A≃ₗ[ℂ]B)
    (p:∀j,(M.W j).map u.toLinearMap≤N.W j) (q:∀j,(M.F j).map u.toLinearMap≤N.F j) :
    (∀j,(M.W j).map u.toLinearMap=N.W j) ∧ (∀j,(M.F j).map u.toLinearMap=N.F j) := by
  have := RationalHodge.finite M.full
  have := RationalHodge.finite N.full
  have d (H:Submodule ℂ A) : dim (H.map u.toLinearMap)=dim H := by
    rw [nullity,u.ker,inf_bot_eq,show dim (⊥:Submodule ℂ A)=0 by simp [dim],sub_zero]
  have lower (H:Submodule ℂ A) (T:Submodule ℂ B) (z:H.map u.toLinearMap≤T) : dim H≤dim T := by
    rw [←d];exact Int.ofNat_le.mpr (Submodule.finrank_mono z)
  obtain ⟨f,w⟩ := DeligneDimension.recover M e N g n a b u.finrank_eq
    (fun _ => lower _ _ (q _)) (fun _ => lower _ _ (p _))
  exact ⟨fun j => Submodule.eq_of_le_of_finrank_eq (p j) (Int.ofNat_inj.mp ((d _).trans (w j))),
    fun j => Submodule.eq_of_le_of_finrank_eq (q j) (Int.ofNat_inj.mp ((d _).trans (f j)))⟩

include e g a b in
theorem propagate (C:Basis (Fin r) ℂ A) (D:Basis (Fin r) ℂ B) (w f:Indices n r)
    (c:Adapted C w f M.W M.F) (t:∀j,D j∈N.W (w j).val⊓N.F (f j).val) : Adapted D w f N.W N.F := by
  let u := C.equiv D (Equiv.refl _)
  have v : u∘C=D := funext fun j => Basis.equiv_apply ..
  have j (l p:ℤ) : (M.W l⊓M.F p).map u.toLinearMap=Submodule.span ℂ (D '' pick w f l p) := by
    rw [c,Submodule.map_span,←image_comp,show u.toLinearMap ∘ C=D from v]
  have y (l p:ℤ) : (M.W l⊓M.F p).map u.toLinearMap≤N.W l⊓N.F p := by
    rw [j]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨N.up hi.1 (t i).1,N.down hi.2 (t i).2⟩
  obtain ⟨h,k⟩ := carry M N e g a b u
    (fun i => by simpa only [e.zero,g.zero,inf_top_eq] using y i 0)
    (fun p => by simpa only [a,b,top_inf_eq] using y n p)
  intro i p
  rw [←h,←k,←Submodule.map_inf _ u.injective,j]

end SharpPeriods.DeligneBiflag


end

/-! ## Adapted bases and their propagation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBiflag
open Module
variable {K V:Type} [Field K] [AddCommGroup V] [Module K V]

open DeligneGeometry DeligneEffective
structure Claims : Prop where
  basis : ∀{A:Type} [AddCommGroup A] [Module ℂ A] {L:Set A} (M:Mixed L),Effective M →
    ∀{n r:ℕ},M.W n=⊤ → finrank ℂ A=r →
    ∃(C:Basis (Fin r) ℂ A) (w f:Indices n r),Adapted C w f M.W M.F
  transport : ∀{A B:Type} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    {L:Set A} {R:Set B} (M:Mixed L) (N:Mixed R),Effective M → Effective N →
    ∀{n r:ℕ},M.W n=⊤ → N.W n=⊤ → ∀(C:Basis (Fin r) ℂ A) (D:Basis (Fin r) ℂ B) (w f:Indices n r),
    Adapted C w f M.W M.F → (∀j,D j∈N.W (w j).val⊓N.F (f j).val) → Adapted D w f N.W N.F
theorem verified : Claims := ⟨@make,@propagate⟩

end SharpPeriods.DeligneBiflag
