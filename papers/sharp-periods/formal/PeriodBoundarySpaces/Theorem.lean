module

public import PeriodBoundarySpaces.Spaces

@[expose] public section

/-!
# Holomorphic fibers of extended filtrations
-/

namespace SharpPeriods.BoundarySpaces

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Constant subspaces, changes of parameters and changes of frame
-/

section d6change

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
theorem span_maps {R k : Type} [CommRing R] [Field k] {φ : R →+* k}
    (g : Row R r →ₛₗ[φ] Row k s) {ι : Type} (v : ι→Row R r) :
    BoundaryFlag.span g (Submodule.span R (range v))=span (g ∘ v) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u,hu,rfl⟩
    have hh : Submodule.span R (range v) ≤ (span (g ∘ v)).comap g :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact Submodule.subset_span ⟨i,rfl⟩)
    exact hh hu
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨_,Submodule.subset_span (mem_range_self i),rfl⟩

abbrev constantSpace (P : Sub ℂ r) := BoundaryFlag.extend (algebraMap ℂ K) P
namespace Realizes
variable {L M : Sub K r} {V W : Family r}
theorem constant (P : Sub ℂ r) : Realizes (constantSpace P) (fun _=>P) := by
  let b := Module.finBasis ℂ P
  refine ⟨_,inferInstance,_,_,fun i=>Reads.const (b i).val,BoundaryFlag.span_vectors _ b,?_⟩
  have h := BoundaryFlag.span_vectors (LinearMap.id : Row ℂ r →ₗ[ℂ] _) b
  rw [BoundaryFlag.span_eq,Submodule.map_id] at h
  exact .of_forall fun _=>h

theorem top : Realizes (⊤ : Sub K r) (fun _=>⊤) := by
  rw [←BoundaryFlag.extend_top (algebraMap ℂ K)]
  exact constant ⊤
theorem bot : Realizes (⊥ : Sub K r) (fun _=>⊥) := by
  have he : constantSpace (⊥ : Sub ℂ r) = ⊥ :=
    bot_unique (Submodule.span_le.mpr (by rintro _ ⟨u,rfl,rfl⟩;exact map_zero _))
  rw [←he]
  exact constant ⊥

theorem change (h : Realizes L V) (p : BoundaryPull.Change) : Realizes (p.space L) (V ∘ p.p) := by
  obtain ⟨ι,hI,x,u,hx,rfl,hv⟩ := h
  exact ⟨ι,hI,_,_,fun i=>Reads.change p (hx i),span_maps _ _,p.tendsto.eventually hv⟩

theorem vec (h : Realizes L V) {Y : Rect K r s} {U : ℂ→Rect ℂ r s}
    (g : ∀i j,Rep (Y i j) (fun z=>U z i j)) :
    Realizes (L.map Y.vecMulLinear) (fun z=>(V z).map (U z).vecMulLinear) := by
  obtain ⟨ι,hI,x,u,hx,rfl,hv⟩ := h
  refine ⟨ι,hI,_,_,fun i=>(hx i).vec g,?_,?_⟩
  · rw [←BoundaryFlag.span_eq]
    exact span_maps _ _
  filter_upwards [hv] with z he
  rw [he,←BoundaryFlag.span_eq]
  exact span_maps _ _

theorem flags {F : ℤ→Sub K r} {B : Fin (l+1)→Sub K r}
    {f : ℤ→Family r} {w : Fin (l+1)→Family r}
    (ha : ∀p,Realizes (F p) (f p)) (hb : ∀i,Realizes (B i) (w i)) {lo hi : ℤ}
    (h : ∀ᶠz in 𝓝[≠] 0,Antitone (fun p=>f p z) ∧ Monotone (fun i=>w i z) ∧
      f lo z=⊤ ∧ f hi z=⊥ ∧ w 0 z=⊥ ∧ w (Fin.last l) z=⊤) :
    BoundaryFlag.Flags F B :=
  ⟨fun i j e=>((ha j).le_iff (ha i)).mpr (h.mono fun _ hz=>hz.1 e),
   fun i j e=>((hb i).le_iff (hb j)).mpr (h.mono fun _ hz=>hz.2.1 e),
   ⟨lo,((ha lo).eq_iff top).mpr (h.mono fun _ hz=>hz.2.2.1)⟩,
   ⟨hi,((ha hi).eq_iff bot).mpr (h.mono fun _ hz=>hz.2.2.2.1)⟩,
   ((hb 0).eq_iff bot).mpr (h.mono fun _ hz=>hz.2.2.2.2.1),
   ((hb _).eq_iff top).mpr (h.mono fun _ hz=>hz.2.2.2.2.2)⟩
end Realizes

end d6change

/-!
## A unique extension as a holomorphic subbundle
-/

section d6limit

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
def Extends (V : Family r) (P : Sub ℂ r) :=
  ∃ (n : ℕ) (u : Fin n → ℂ → Row ℂ r),
    (∀i,AnalyticAt ℂ (u i) 0) ∧ LinearIndependent ℂ (fun i=>u i 0) ∧
    span (fun i=>u i 0)=P ∧ ∀ᶠz in 𝓝[≠] 0,V z=span (fun i=>u i z)

theorem Realizes.value {L : Sub K r} {V : Family r} (h : Realizes L V)
    {u : ℂ→Row ℂ r} (a : AnalyticAt ℂ u 0) (m : ∀ᶠz in 𝓝[≠] 0,u z∈V z) :
    u 0∈place.limit L := by
  let x := fun i=>ofAnalytic (analyticAt_pi_iff.mp a i)
  have hv : Reads (embed r x) u := fun _=>Rep.analytic _
  exact ⟨x,(h.mem_iff hv).mpr m,rfl⟩

theorem Realizes.extends_iff {L : Sub K r} {V : Family r} (h : Realizes L V) (P : Sub ℂ r) :
    Extends V P ↔ place.limit L=P := by
  constructor
  · rintro ⟨n,u,hu,hb,rfl,hv⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      refine h.value (hu i) (hv.mono fun z he=>?_ )
      rw [he];exact Submodule.subset_span (mem_range_self i)
    have ha := independent (fun i=>(hu i).continuousAt) hb
    obtain ⟨z,hz,hr,hi⟩ := (hv.and (h.rank.and (ha.filter_mono nhdsWithin_le_nhds))).exists
    rw [hz,span,finrank_span_eq_card hi] at hr
    rw [place.rank,span,finrank_span_eq_card hb,hr]
  rintro rfl
  let b := frame L
  exact ⟨_,_,fun i=>hol_analytic (b.v i),by simpa only [hol_zero] using b.indep,
    b.zero,h.agree b.realizes⟩

theorem constant_limit (P : Sub ℂ r) : place.limit (constantSpace P)=P := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact fun _ hx=>(Realizes.constant P).value analyticAt_const (.of_forall fun _=>hx)
  rw [place.rank,constantSpace,BoundaryFlag.extend_rank]

def StableDimension (V W : Family r) (P Q : Sub ℂ r) :=
  ∀ᶠz in 𝓝[≠] 0,Module.finrank ℂ ↥(V z ⊓ W z)=Module.finrank ℂ ↥(P⊓Q)

theorem no_jump {F : ℤ→Sub K r} {W : Fin (l+1)→Sub K r}
    {f : ℤ→Family r} {w : Fin (l+1)→Family r} (t : BoundaryFlag.Flags F W)
    (hf : ∀p,Realizes (F p) (f p)) (hw : ∀i,Realizes (W i) (w i)) :
    BoundaryFlag.C1 O F W ↔ ∀i p,StableDimension (f p) (w i) (place.limit (F p)) (place.limit (W i)) := by
  rw [place.criterion F W t.1 t.2.1 t.2.2.1 t.2.2.2.2.2]
  refine forall_congr' fun i=>forall_congr' fun p=>?_
  have hr := ((hf p).inf (hw i)).rank
  refine ⟨fun he=>hr.mono (fun _ h=>h.trans he.symm),fun he=>?_⟩
  obtain ⟨_,ha,hb⟩ := (hr.and he).exists
  exact hb.symm.trans ha

end d6limit

/-!
## A common holomorphic basis for both filtrations
-/

section d6joint

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
def Chosen (u : Fin r → ℂ → Row ℂ r) (V : Family r) :=
  ∃ I : Set (Fin r),∀ᶠz in 𝓝[≠] 0,V z=Submodule.span ℂ ((fun i=>u i z) '' I)

def Joint (f : ℤ→Family r) (w : Fin (l+1)→Family r) :=
  ∃ u : Fin r → ℂ → Row ℂ r, (∀i,AnalyticAt ℂ (u i) 0) ∧
    LinearIndependent ℂ (fun i=>u i 0) ∧ (∀p,Chosen u (f p)) ∧ ∀i,Chosen u (w i)

theorem chosen {L : Sub K r} {V : Family r} (h : Realizes L V)
    (b : Module.Basis (Fin r) O (Row O r))
    (hf : BoundaryFlag.Fits (range b) (BoundaryFlag.lattice O L)) : Chosen (hol ∘ b) V := by
  let I := {i | b i ∈ BoundaryFlag.lattice O L}
  let y := fun i : I=>b i.val
  have he : range y=range b ∩ BoundaryFlag.lattice O L := by
    ext x
    exact ⟨by rintro ⟨j,rfl⟩;exact ⟨mem_range_self _,j.prop⟩,
      by rintro ⟨⟨j,rfl⟩,hj⟩;exact ⟨⟨j,hj⟩,rfl⟩⟩
  have hy : Submodule.span O (range y)=BoundaryFlag.lattice O L := by
    rw [he]
    exact le_antisymm (Submodule.span_le.mpr inter_subset_right) hf
  have ht := Realizes.generated (fun i=>Reads.hol (y i))
  have hg : span (fun i=>embed r (y i))=L := by
    change span (BoundaryFlag.inc O K r ∘ y)=_
    rw [←span_maps,hy,
      BoundaryFlag.recovers (BoundaryFlag.rows_full _)]
  rw [hg] at ht
  refine ⟨I,(h.agree ht).mono fun z hz=>hz.trans ?_⟩
  exact congrArg (Submodule.span ℂ) (by ext x;exact
    ⟨by rintro ⟨j,rfl⟩;exact ⟨_,j.prop,rfl⟩,by rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩⟩)

theorem joint {F : ℤ→Sub K r} {W : Fin (l+1)→Sub K r}
    {f : ℤ→Family r} {w : Fin (l+1)→Family r} (t : BoundaryFlag.Flags F W)
    (hf : ∀p,Realizes (F p) (f p)) (hw : ∀i,Realizes (W i) (w i))
    (h : BoundaryFlag.C1 O F W) : Joint f w := by
  obtain ⟨b,hb⟩ := (BoundaryFlag.criteria place F W t).2.2.2.2.1.mp h
  refine ⟨hol ∘ b,fun i=>hol_analytic _,?_,fun p=>chosen (hf p) b ?_,fun i=>chosen (hw i) b ?_⟩
  · let c := b.map (Submodule.topEquiv : (⊤:Submodule O (Row O r)) ≃ₗ[O] _).symm
    have he := BoundaryFlag.independent c (place.at_zero r) (fun _ _ _ _=>Submodule.mem_top)
    have ht : (fun i=>hol (b i) 0)=BoundaryFlag.vectors (red r) c := by
      funext i
      simp only [hol_zero,BoundaryFlag.vectors,c,Module.Basis.map_apply]
      rfl
    exact ht.symm ▸ he
  · simpa only [Function.comp_apply,t.2.2.2.2.2,BoundaryFlag.lattice,BoundaryFlag.closure,
      Submodule.comap_top,top_inf_eq] using hb (Fin.last l) p
  obtain ⟨p,hp⟩ := t.2.2.1
  simpa only [Function.comp_apply,hp,BoundaryFlag.lattice,BoundaryFlag.closure,
    Submodule.comap_top,inf_top_eq] using hb i p

end d6joint

/-!
## Simultaneous holomorphic frames imply freeness
-/

section d6joint2

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
abbrev picked (u : Fin r → ℂ → Row ℂ r) (z : ℂ) (I : Set (Fin r)) :=
  Submodule.span ℂ ((fun i=>u i z) '' I)

theorem picked_union (u : Fin r → ℂ → Row ℂ r) (z : ℂ) (I J : Set (Fin r)) :
    picked u z (I∪J)=picked u z I ⊔ picked u z J := by rw [picked,image_union,Submodule.span_union]

theorem picked_limit {L : Sub K r} {V : Family r} (h : Realizes L V)
    {u : Fin r → ℂ → Row ℂ r} (hu : ∀i,AnalyticAt ℂ (u i) 0)
    (hi : LinearIndependent ℂ (fun i=>u i 0)) {I : Set (Fin r)}
    (he : ∀ᶠz in 𝓝[≠] 0,V z=picked u z I) : place.limit L=picked u 0 I := by
  let b := (Fintype.equivFin I).symm
  let j := fun i=>(b i).val
  have h' (z : ℂ) : span (fun i=>u (j i) z)=picked u z I := by
    apply congrArg (Submodule.span ℂ)
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨j i,(b i).prop,rfl⟩
    rintro ⟨i,hh,rfl⟩
    obtain ⟨k,hk⟩ := b.surjective ⟨i,hh⟩
    exact ⟨k,by simp [j,hk]⟩
  exact (h.extends_iff _).mp ⟨_,fun i=>u (j i),fun i=>hu _,
    hi.comp _ (Subtype.val_injective.comp b.injective),h' 0,he.mono fun z hz=>hz.trans (h' z).symm⟩

theorem joint_iff {F : ℤ→Sub K r} {W : Fin (l+1)→Sub K r}
    {f : ℤ→Family r} {w : Fin (l+1)→Family r} (t : BoundaryFlag.Flags F W)
    (hf : ∀p,Realizes (F p) (f p)) (hw : ∀i,Realizes (W i) (w i)) :
    BoundaryFlag.C1 O F W ↔ Joint f w := by
  refine ⟨joint t hf hw,?_⟩
  rintro ⟨u,hu,hb,e,v⟩
  apply (place.criterion F W t.1 t.2.1 t.2.2.1 t.2.2.2.2.2).mpr
  intro i p
  obtain ⟨I,hI⟩ := e p
  obtain ⟨J,hJ⟩ := v i
  have h : place.limit (F p ⊔ W i) = place.limit (F p) ⊔ place.limit (W i) := by
    rw [picked_limit (hf p) hu hb hI,picked_limit (hw i) hu hb hJ,←picked_union]
    apply picked_limit ((hf p).sup (hw i)) hu hb
    filter_upwards [hI,hJ] with z he hv
    rw [he,hv,picked_union]
  have a := (place.limit (F p)).finrank_sup_add_finrank_inf_eq (place.limit (W i))
  have b := (F p).finrank_sup_add_finrank_inf_eq (W i)
  rw [←h,place.rank,place.rank,place.rank] at a
  exact Nat.add_left_cancel (a.trans b.symm)

end d6joint2

/-!
## Holomorphic fibers of extended filtrations
-/

section d6claims

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
def Claims : Prop :=
  (∀ (r : ℕ) (L : Sub K r) (V : Family r),Realizes L V →
    (∀P,Extends V P ↔ place.limit L=P) ∧
    (∀ᶠz in 𝓝[≠] 0,Module.finrank ℂ (V z)=Module.finrank K L) ∧
    (∀ (M : Sub K r) (W : Family r),Realizes M W →
      Realizes (L⊓M) (fun z=>V z⊓W z) ∧ (L=M ↔ V=ᶠ[𝓝[≠] 0] W))) ∧
  ∀ (r l : ℕ) (F : ℤ→Sub K r) (W : Fin (l+1)→Sub K r)
    (f : ℤ→Family r) (w : Fin (l+1)→Family r),BoundaryFlag.Flags F W →
    (∀p,Realizes (F p) (f p)) → (∀i,Realizes (W i) (w i)) →
    (BoundaryFlag.C1 O F W ↔ Joint f w) ∧
    (BoundaryFlag.C1 O F W ↔ ∀i p,StableDimension (f p) (w i) (place.limit (F p)) (place.limit (W i)))

theorem verified : Claims :=
  ⟨fun _ _ _ h=>⟨h.extends_iff,h.rank,fun _ _ g=>⟨h.inf g,h.eq_iff g⟩⟩,
    fun _ _ _ _ _ _ t hf hw=>⟨joint_iff t hf hw,no_jump t hf hw⟩⟩

end d6claims

end
end SharpPeriods.BoundarySpaces
