module

public import PeriodBoundaryDisjoint.Chains

@[expose] public section

/-!
# Compact lifting for a finite union of proper maps
-/

namespace SharpPeriods.BoundaryDisjoint

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Cohomology of the disjoint union and its integral lattice
-/

section d50dual

open scoped Classical
variable {X ι:Type}[TopologicalSpace X][TopologicalSpace ι]
  {A:Set X}{Y:ι→Type}[(i:ι)→TopologicalSpace (Y i)]{B:∀i,Set (Y i)}

namespace Pieces
variable (t:Pieces A B)[DiscreteTopology ι][Fintype ι](n:ℕ)

abbrev V:=∀i,Cohomology (pair (B i)) n
def sum (v:V (B:=B) n):=∑i,pull n (t.d i) (v i)
def read (a:Cohomology (pair A) n):V (B:=B) n:=fun i=>pull n (t.j i) a

theorem reconstruct (a:Cohomology (pair A) n):t.sum n (t.read n a)=a:=by
  have h:(∑i,(singular n).map (t.d i≫t.j i))=𝟙 _:=t.splits ℂ n
  apply LinearMap.ext
  intro x
  unfold sum read
  simp_rw [←BettiModel.compound]
  rw [LinearMap.sum_apply]
  change (∑i,a (((singular n).map (t.d i≫t.j i)).hom x))=_
  rw [←map_sum,←LinearMap.sum_apply,←ModuleCat.hom_sum,h]
  rfl

omit [DiscreteTopology ι] in
theorem recovers (v:V (B:=B) n):t.read n (t.sum n v)=v:=by
  funext i
  unfold sum read
  rw [map_sum,Finset.sum_eq_single i]
  · rw [←BettiModel.compound,t.identity]
    unfold pull
    rw [CategoryTheory.Functor.map_id]
    rfl
  · intro j _ h
    rw [←BettiModel.compound]
    have e:(singular n).map (t.j i≫t.d j)=0:=t.outside h.symm ℂ n
    unfold pull
    rw [e]
    exact LinearMap.ext fun _=>map_zero (v j)
  simp

def equiv:Cohomology (pair A) n≃ₗ[ℂ]V (B:=B) n where
  toFun:=t.read n
  invFun:=t.sum n
  left_inv:=t.reconstruct n
  right_inv:=t.recovers n
  map_add' u v:=funext fun i=>map_add (pull n (t.j i)) u v
  map_smul' c v:=funext fun i=>map_smul (pull n (t.j i)) c v

theorem integral (a:Cohomology (pair A) n):a∈lattice (pair A) n ↔ ∀i,t.equiv n a i∈lattice (pair (B i)) n:=by
  refine ⟨fun h i=>integral_pull n _ h,fun h=>?_⟩
  rw [←t.reconstruct n a]
  intro r
  choose v hv using fun i=>integral_pull n (t.d i) (h i) r
  refine ⟨∑i,v i,?_⟩
  rw [sum,LinearMap.sum_apply,Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _=>hv i)
end Pieces

end d50dual

/-!
## Finite unions of neighborhoods with componentwise deformation
-/

section d50top

open scoped Classical
variable {X ι:Type}[TopologicalSpace X][TopologicalSpace ι]
  {A:Set X}{Y:ι→Type}[(i:ι)→TopologicalSpace (Y i)]{B:∀i,Set (Y i)}

variable [DiscreteTopology ι]
theorem vary {Z:Type}[TopologicalSpace Z]{l:X→ι}(h:Continuous l){g:ι→X→Z}
    (hg:∀i,Continuous (g i)):Continuous (fun x=>g (l x) x):=by
  refine continuous_iff_continuousAt.mpr fun x=>(hg (l x)).continuousAt.congr_of_eventuallyEq ?_
  have he:∀ᶠz in 𝓝 x,l z=l x:=h.continuousAt ((isOpen_discrete {l x}).mem_nhds (mem_singleton _))
  exact he.mono (fun z hz=>congrArg (fun i=>g i z) hz)

namespace Pieces
open Hyperdescent (Deforms Deformation)
open unitInterval
variable (t:Pieces A B)[Finite ι]
include t
theorem deforms (h:∀i,Deforms (B i)):Deforms A:=by
  choose U hu he hv using h
  let H:=fun i=>(hv i).some
  let W:=⋂i,(t.proj i) ⁻¹' U i
  have hw:IsOpen W:=isOpen_iInter_of_finite (fun i=>(hu i).preimage (t.proj i).continuous)
  have ha:A⊆W:=fun x hx=>mem_iInter.mpr (fun i=>he i (t.sends i hx))
  let r:∀i,W→U i:=fun i x=>⟨t.proj i x.val,mem_iInter.mp x.prop i⟩
  have hr (i):Continuous (r i):=((t.proj i).continuous.comp continuous_subtype_val).subtype_mk _
  let l:=fun z:I×W=>t.tag z.2.val
  let g:=fun i (z:I×W)=>t.incl i ((H i).H (z.1,r i z.2))
  have hl:Continuous l:=t.tag.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hg (i):Continuous (g i):=(t.incl i).continuous.comp
    ((H i).H.continuous.comp (continuous_fst.prodMk ((hr i).comp continuous_snd)))
  refine ⟨W,hw,ha,⟨⟨⟨_,vary hl hg⟩,fun x=>?_,fun x=>?_,fun _ _=>mem_univ _,fun a x hx=>?_⟩⟩⟩
  · exact (congrArg (t.incl _) ((H _).start _)).trans (t.right _)
  · exact (t.marks _ _).mpr ((H _).finish _)
  exact (t.marks _ _).mpr ((H _).relative _ _ (t.sends _ hx))
end Pieces

end d50top

/-!
## Compact lifting for a finite union of proper maps
-/

section d50cert

open scoped Classical
variable {X ι:Type}[TopologicalSpace X][TopologicalSpace ι]
  {A:Set X}{Y:ι→Type}[(i:ι)→TopologicalSpace (Y i)]{B:∀i,Set (Y i)}

omit [TopologicalSpace ι] in
theorem proper {Z:Type}[TopologicalSpace Z][Finite ι](u:∀i,Y i→X)(h:∀i,Continuous (u i))
    (ho:∀x,∃i y,u i y=x)(f:X→Z)(hf:Continuous f)(p:∀i,IsProperMap (f ∘ u i)):IsProperMap f:=by
  have e (W:Set X):W=⋃i,u i '' ((u i) ⁻¹' W):=by
    refine Subset.antisymm (fun x hx=>?_ ) (iUnion_subset fun _=>image_preimage_subset ..)
    obtain ⟨i,y,rfl⟩:=ho x
    exact mem_iUnion_of_mem i ⟨y,hx,rfl⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf,fun W hw=>?_,fun z=>?_⟩
  · rw [e W,image_iUnion]
    refine isClosed_iUnion_of_finite fun i=>?_
    rw [←image_comp]
    exact (p i).isClosedMap _ (hw.preimage (h i))
  rw [e (f ⁻¹' {z})]
  exact isCompact_iUnion (fun i=>((p i).isCompact_preimage isCompact_singleton).image (h i))

def Claims:Prop:=∀(X ι:Type)[TopologicalSpace X][TopologicalSpace ι][DiscreteTopology ι][Fintype ι]
    (A:Set X)(Y:ι→Type)[(i:ι)→TopologicalSpace (Y i)](B:∀i,Set (Y i))(t:Pieces A B),
  ((∀i,Hyperdescent.Deforms (B i)) → Hyperdescent.Deforms A) ∧
  (∀(R:Type)[CommRing R](n:ℕ),(∑i,(homolog R n).map (t.d i≫t.j i))=𝟙 _) ∧
  ∀(n:ℕ)(a:Cohomology (pair A) n),a∈lattice (pair A) n ↔ ∀i,t.equiv n a i∈lattice (pair (B i)) n

theorem verified:Claims:=by
  intro X ι _ _ _ _ A Y _ B t
  exact ⟨t.deforms,fun R _ n=>t.splits R n,t.integral⟩

end d50cert

end
end SharpPeriods.BoundaryDisjoint
