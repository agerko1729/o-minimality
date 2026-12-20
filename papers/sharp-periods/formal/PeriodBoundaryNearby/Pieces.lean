module

public import PeriodBoundaryEigen.Theorem
public import PeriodBoundaryTransport.Theorem

@[expose] public section

/-!
# Relative specialization under a scaled connection isomorphism
-/

namespace SharpPeriods.BoundaryNearby

open Set Function Filter Topology

set_option autoImplicit false

noncomputable section

/-!
## Splitting the relative monodromy test under compatible projections
-/

section d17obs

open AdmissibleWeights (Chain tower candidate exact_formula)
open RelativeMonodromy (Relative)
open scoped Classical
variable {V Z:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {l:ℕ} (N:Module.End ℂ V) (W:Fin (l+1)→Submodule ℂ V) (k:Fin l→ℤ)
abbrev Has := ∃M,Relative N W k M
abbrev input (i:Fin l) (j:ℕ) := W i.castSucc ⊓ (W i.succ).map (N^j)
abbrev output (i:Fin l) (j:ℕ) := tower N W k i.castSucc (k i-j-1) ⊔ (W i.castSucc).map (N^j)

variable {N W k}
theorem exists_iff (h:Chain N W k) (hn:IsNilpotent N) :
    Has N W k ↔ ∀(i:Fin l) (j:ℕ),0<j → input N W i j ≤ output N W k i j := by
  obtain ⟨n,hn⟩ := hn
  constructor
  · rintro ⟨M,hM⟩ i j hj
    have hz : N^(n+(j+1))=0 := by rw [pow_add,hn,zero_mul]
    exact ((exact_formula h hz M).mp hM).1 i j hj (by omega)
  intro ht
  exact ⟨_,(exact_formula h hn _).mpr ⟨fun i j hj _=>ht i j hj,rfl⟩⟩

theorem unique (h:Chain N W k) (hn:IsNilpotent N) :
    Has N W k ↔ ∃!M,Relative N W k M := by
  obtain ⟨n,hn⟩ := hn
  exact ⟨fun ⟨M,hM⟩=>⟨M,hM,fun L hL=>((exact_formula h hn L).mp hL).2.trans ((exact_formula h hn M).mp hM).2.symm⟩,
    fun ⟨M,hM,_⟩=>⟨M,hM⟩⟩

structure Arrow (N:Module.End ℂ V) (W:Fin (l+1)→Submodule ℂ V) (L:Module.End ℂ Z)
    (U:Fin (l+1)→Submodule ℂ Z) (f:V→ₗ[ℂ]Z) : Prop where
  op : ∀x,L (f x)=f (N x)
  weight : ∀i,MapsTo f (W i) (U i)

variable {L:Module.End ℂ Z} {U:Fin (l+1)→Submodule ℂ Z} {f:V→ₗ[ℂ]Z} {g:Z→ₗ[ℂ]V}

namespace Arrow
variable (h:Arrow N W L U f)
include h
theorem powers (i:Fin (l+1)) (j:ℕ) : MapsTo f ((W i).map (N^j)) ((U i).map (L^j)) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f x,h.weight i hx,RelativeMonodromy.commute N L f.toAddMonoidHom h.op j x⟩
theorem source (i:Fin l) (j:ℕ) : MapsTo f (input N W i j) (input L U i j) :=
  fun _ hx=>⟨h.weight _ hx.1,h.powers _ _ hx.2⟩
theorem target (i:Fin l) (j:ℕ) : MapsTo f (output N W k i j) (output L U k i j) := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨f x,AdmissibleWeights.natural f.toAddMonoidHom h.op k h.weight _ _ hx,
    f y,h.powers _ _ hy,(map_add _ _ _).symm⟩
theorem candidate (b:ℤ) : MapsTo f (AdmissibleWeights.candidate N W k b) (AdmissibleWeights.candidate L U k b) :=
  AdmissibleWeights.natural f.toAddMonoidHom h.op k h.weight _ b
end Arrow

theorem retract (hf:Arrow N W L U f) (hg:Arrow L U N W g) (he:LeftInverse g f)
    (hc:Chain N W k) (hu:Chain L U k) (hn:IsNilpotent N) (hl:IsNilpotent L) (ha:Has L U k) : Has N W k :=
  (exists_iff hc hn).mpr fun i j hj v hv=>he v ▸ hg.target i j ((exists_iff hu hl).mp ha i j hj (hf.source i j hv))

end d17obs

/-!
## A weighted nilpotent operator and the projections to its summands
-/

section d17pull

open AdmissibleWeights (Chain tower candidate exact_formula)
open RelativeMonodromy (Relative)
open scoped Classical
variable {V Z:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {l:ℕ} (N:Module.End ℂ V) (W:Fin (l+1)→Submodule ℂ V) (k:Fin l→ℤ)
variable {N W k} {L:Module.End ℂ Z} {U:Fin (l+1)→Submodule ℂ Z} {f:V→ₗ[ℂ]Z} {g:Z→ₗ[ℂ]V}

theorem subchain (he:∀i x,f x∈U i ↔ x∈W i) (hi:Injective f)
    (ho:∀x,L (f x)=f (N x)) (h:Chain L U k) : Chain N W k := by
  refine ⟨?_,?_,fun i j e _ hx=>(he j _).mp (h.weights e ((he i _).mpr hx)),h.centers,?_⟩
  · apply bot_unique
    intro x hx
    have hv := (he _ _).mpr hx
    rw [h.first] at hv
    exact hi (hv.trans (map_zero _).symm)
  · apply top_unique
    intro x _
    rw [←he,h.last];exact Submodule.mem_top
  exact fun i x hx=>(he _ _).mp (ho x ▸ h.stable i ((he i x).mpr hx))

theorem subnil (hi:Injective f) (ho:∀x,L (f x)=f (N x)) (h:IsNilpotent L) : IsNilpotent N := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,LinearMap.ext fun v=>hi ?_⟩
  rw [LinearMap.zero_apply,map_zero]
  have he := RelativeMonodromy.commute N L f.toAddMonoidHom ho b v
  rw [hb,LinearMap.zero_apply] at he
  exact he.symm

theorem exact_candidate (hf:Arrow N W L U f) (hg:Arrow L U N W g) (he:LeftInverse g f) (b:ℤ) (x:V) :
    f x∈candidate L U k b ↔ x∈candidate N W k b :=
  ⟨fun hv=>he x ▸ hg.candidate b hv,fun hv=>hf.candidate b hv⟩

theorem zero_dimension [Subsingleton V] (h:Monotone k) : Chain N W k ∧ Has N W k := by
  have ht : Chain N W k := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _,fun _ _ _=>(Subsingleton.elim _ _).le,
    h,fun i x _=>by rw [Subsingleton.elim (N x) 0];exact (W i).zero_mem⟩
  have hn : IsNilpotent N := ⟨0,LinearMap.ext fun _=>Subsingleton.elim _ _⟩
  exact ⟨ht,(exists_iff ht hn).mpr fun _ _ _=>(Subsingleton.elim _ _).le⟩

end d17pull

/-!
## Relative monodromy of the nearby pieces
-/

section d17pieces

open SharpPeriods.Lattice CurveTest CurveTest.DiscGerm BoundaryLattice
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (Nil)
open BoundaryCyclic (cover)
open BoundaryV (index Gr N induced Specializable)
open BoundaryEigen (Central space into out spec L rep)
variable {r l:ℕ} {A:Sq K r} {P:Submodule O (Row K r)} (e:ℕ) [NeZero e] (h:Nil ((cover e).apply A) P)
  (W:Fin (l+1)→Submodule K (Row K r)) (k:Fin l→ℤ)

abbrev WC := space e P ∘ W
abbrev WG (a:ℚ) := induced A a ∘ W
def C2 (g:Specializable A) (W:Fin (l+1)→Submodule K (Row K r)) (k:Fin l→ℤ) :=
  ∀a∈Ioc (0:ℚ) 1,Has (N g a) (WG W a) k

variable (hu:Chain (L e h) (WC (P:=P) e W) k) (hn:IsNilpotent (L e h))
theorem arrow (j:ℤ) : Arrow (N (spec e h) (index e j)) (WG W (index e j)) (L e h) (WC e W) (into e j h) :=
  ⟨BoundaryEigen.into_N _ _ _,fun _=>BoundaryEigen.include_space _ _ _ _⟩
theorem reverse (j:ℤ) : Arrow (L e h) (WC e W) (N (spec e h) (index e j)) (WG W (index e j)) (out e j h) :=
  ⟨BoundaryEigen.out_N _ _ _,fun _=>BoundaryEigen.project_space _ _ _ _⟩

include hu in
theorem chain (a:ℚ) : Chain (N (spec e h) a) (WG W a) k := by
  rcases BoundaryEigen.gap e h a with ⟨j,rfl⟩|hz
  · exact subchain (fun i v=>BoundaryEigen.into_space e j h (W i) v) (BoundaryEigen.retract e j h).injective
      (arrow e h W j).op hu
  let _ := hz
  exact (zero_dimension hu.centers).1

include hu hn
theorem all (ht:Has (L e h) (WC e W) k) (a:ℚ) : Has (N (spec e h) a) (WG W a) k := by
  rcases BoundaryEigen.gap e h a with ⟨j,rfl⟩|hz
  · exact retract (arrow e h W j) (reverse e h W j) (BoundaryEigen.retract e j h) (chain e h W k hu _)
      hu (BoundaryV.nilpotent _ _) hn ht
  let _ := hz
  exact (zero_dimension hu.centers).2

theorem pieces : Has (L e h) (WC e W) k ↔ C2 (spec e h) W k := by
  refine ⟨fun hk a _=>all e h W k hu hn hk a,fun ht=>(exists_iff hu hn).mpr ?_⟩
  intro i j hj x hx
  rw [←BoundaryEigen.expansion e h x]
  apply Submodule.sum_mem
  intro m hm
  apply (arrow e h W (rep e m)).target
  apply (exists_iff (chain e h W k hu _) (BoundaryV.nilpotent _ _)).mp
    (ht _ (BoundaryEigen.inside e m (Finset.mem_range.mp hm))) i j hj
  exact (reverse e h W _).source i j hx

end d17pieces

/-!
## Relative specialization under a scaled connection isomorphism
-/

section d17iso

open AdmissibleWeights (Chain tower candidate exact_formula)
open RelativeMonodromy (Relative)
open scoped Classical
variable {V Z:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {l:ℕ} (N:Module.End ℂ V) (W:Fin (l+1)→Submodule ℂ V) (k:Fin l→ℤ)
variable {N W k} {L:Module.End ℂ Z} {U:Fin (l+1)→Submodule ℂ Z} (f:V≃ₗ[ℂ]Z)
  (hu:Chain L U k) (hl:IsNilpotent L) {q:ℂ} (hq:q≠0)
  (hp:∀x,f (N x)=q • L (f x)) (hw:∀i x,f x∈U i ↔ x∈W i)

include hu in
theorem scaled_chain (a:ℂ) : Chain (a • L) U k :=
  ⟨hu.first,hu.last,hu.weights,hu.centers,fun i _ hx=>(U i).smul_mem a (hu.stable i hx)⟩
include hl in
theorem scaled_nil (a:ℂ) : IsNilpotent (a • L) := by
  obtain ⟨j,hj⟩ := hl
  exact ⟨j,by rw [smul_pow,hj,smul_zero]⟩

include hu hl hq hp hw
theorem transport : Chain N W k ∧ IsNilpotent N ∧ (Has N W k ↔ Has L U k) ∧
    ∀M,Relative N W k M ↔ Relative L U k (fun p=>(M p).map f.toLinearMap) := by
  have he (x) : (q • L) (f x)=f (N x) := (hp x).symm
  have hg : ∀M,Relative N W k M ↔ Relative L U k (fun p=>(M p).map f.toLinearMap) := by
    obtain ⟨j,hj⟩ := hl
    intro M
    apply BoundaryTransport.transfer f hu hj (inv_ne_zero hq) _ hw M
    intro v
    rw [map_smul,hp,inv_smul_smul₀ hq]
  refine ⟨subchain (f:=f.toLinearMap) hw f.injective he (scaled_chain hu q),subnil (f:=f.toLinearMap) f.injective he
    (scaled_nil hl q),⟨fun ⟨M,hM⟩=>⟨_,(hg M).mp hM⟩,?_⟩,hg⟩
  rintro ⟨M,hM⟩
  let v := fun i=>(M i).comap f.toLinearMap
  have ht : (fun i=>(v i).map f.toLinearMap)=M :=
    funext fun i=>by ext x;rw [Submodule.mem_map_equiv];change f (f.symm x)∈M i ↔ _;rw [f.apply_symm_apply]
  exact ⟨v,(hg v).mpr (ht.symm ▸ hM)⟩

end d17iso

end
end SharpPeriods.BoundaryNearby
