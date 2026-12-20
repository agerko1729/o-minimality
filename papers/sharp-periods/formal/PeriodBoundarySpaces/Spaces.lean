module

public import PeriodBoundaryFlag.Theorem
public import PeriodBoundaryPull.Parameter

@[expose] public section

/-!
# Lattice operations on actual families
-/

namespace SharpPeriods.BoundarySpaces

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Finite generators and comparison of meromorphic families of subspaces
-/

section d6rep

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}

abbrev Sub (k : Type) [Field k] (r : ℕ) := Submodule k (Row k r)
abbrev Family (r : ℕ) := ℂ → Sub ℂ r
abbrev span {k : Type} [Field k] {ι : Type} (x : ι→Row k r) := Submodule.span k (range x)
def Reads (x : Row K r) (u : ℂ→Row ℂ r) := ∀i,Rep (x i) (fun z=>u z i)
def ev (x : Row K r) (z : ℂ) : Row ℂ r := fun i=>fn (x i) z
def hol (x : Row O r) (z : ℂ) : Row ℂ r := fun i=>eval (x i) z
def const (x : Row ℂ r) : Row K r := BoundaryFlag.rows (algebraMap ℂ K) r x

namespace Reads
variable {x y : Row K r} {u v : ℂ→Row ℂ r}
theorem ev (x : Row K r) : Reads x (BoundarySpaces.ev x) := fun _=>fn_rep _
theorem hol (x : Row O r) : Reads (embed r x) (BoundarySpaces.hol x) := fun _=>Rep.regular _
theorem const (x : Row ℂ r) : Reads (BoundarySpaces.const x) (fun _=>x) :=
  fun i=>by change Rep (algebraMap ℂ K (x i)) _;rw [DiscGerm.scalar];exact Rep.const _
theorem same (h : Reads x u) (g : Reads y v) : x=y ↔ u=ᶠ[𝓝[≠] 0] v := by
  constructor
  · intro e
    exact (eventually_all.mpr fun i=>(h i).eq (g i) (congrFun e i)).mono fun _ hz=>funext hz
  intro e
  exact funext fun i=>((h i).congr (e.mono fun _ hz=>congrFun hz i)).unique (g i)
theorem sum {ι : Type} [Fintype ι] {x : ι→Row K r} {u : ι→ℂ→Row ℂ r}
    (h : ∀i,Reads (x i) (u i)) (c : ι→K) :
    Reads (∑i,c i • x i) (fun z=>∑i,fn (c i) z • u i z) := by
  intro j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Rep.sum _ fun i _=>(fn_rep (c i)).mul (h i j)
theorem vec (h : Reads x u) {Y : Rect K r s} {V : ℂ→Rect ℂ r s}
    (g : ∀i j,Rep (Y i j) (fun z=>V z i j)) : Reads (x ᵥ* Y) (fun z=>u z ᵥ* V z) := by
  intro j
  change Rep (∑i,x i*Y i j) (fun z=>∑i,u z i*V z i j)
  exact Rep.sum _ fun i _=>(h i).mul (g i j)
theorem change (p : BoundaryPull.Change) (h : Reads x u) :
    Reads (BoundaryFlag.rows p.field.toRingHom r x) (u ∘ p.p) := fun i=>p.rep (h i)
end Reads

/-- A finite meromorphic spanning family computes the spaces on a punctured neighborhood. -/
def Realizes (L : Sub K r) (V : Family r) :=
  ∃ (ι:Type) (_:Fintype ι) (x:ι→Row K r) (u:ι→ℂ→Row ℂ r), (∀ i,Reads (x i) (u i)) ∧
    L=span x ∧ ∀ᶠz in 𝓝[≠] 0,V z=span (fun i=>u i z)

namespace Realizes
variable {L M : Sub K r} {V W : Family r}
theorem generated {ι : Type} [Fintype ι] {x : ι→Row K r} {u : ι→ℂ→Row ℂ r}
    (h : ∀i,Reads (x i) (u i)) : Realizes (span x) (fun z=>span (fun i=>u i z)) :=
  ⟨ι,inferInstance,x,u,h,rfl,.of_forall fun _=>rfl⟩

theorem congr (h : Realizes L V) (he : V=ᶠ[𝓝[≠] 0] W) : Realizes L W := by
  obtain ⟨ι,hI,x,u,hx,hl,hv⟩ := h
  exact ⟨ι,hI,x,u,hx,hl,he.symm.trans hv⟩

theorem mem (h : Realizes L V) {x : Row K r} (hx : x∈L) {u : ℂ→Row ℂ r} (hu : Reads x u) :
    ∀ᶠz in 𝓝[≠] 0,u z∈V z := by
  obtain ⟨ι,hI,y,v,hy,rfl,hv⟩ := h
  let _ := hI
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have he := (hu.same (Reads.sum hy c)).mp hc.symm
  filter_upwards [he,hv] with z he hv
  rw [he,hv]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,rfl⟩

theorem below (h : Realizes L V) (g : Realizes M W) (he : L≤M) :
    ∀ᶠz in 𝓝[≠] 0,V z≤W z := by
  obtain ⟨ι,hI,x,u,hx,rfl,hv⟩ := h
  let _ := hI
  have hm (i) := g.mem (he (Submodule.subset_span (mem_range_self i))) (hx i)
  filter_upwards [hv,eventually_all.mpr hm] with z hz hm
  rw [hz,span,Submodule.span_le]
  rintro _ ⟨i,rfl⟩;exact hm i

theorem agree (h : Realizes L V) (g : Realizes L W) : V=ᶠ[𝓝[≠] 0] W := by
  filter_upwards [h.below g le_rfl,g.below h le_rfl] with z h g
  exact le_antisymm h g
end Realizes

end d6rep

/-!
## Extending a meromorphic subspace by a holomorphic frame
-/

section d6frame

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
theorem hol_zero (v : Row O r) : hol v 0 = red r v := by
  funext i
  exact eval_origin _

theorem hol_analytic (v : Row O r) : AnalyticAt ℂ (hol v) 0 :=
  AnalyticAt.pi fun i=>eval_analytic (v i)

theorem independent {ι : Type} [Finite ι] {u : ι → ℂ → Row ℂ r}
    (a : ∀ i,ContinuousAt (u i) 0) (b : LinearIndependent ℂ (fun i=>u i 0)) :
    ∀ᶠ z in 𝓝 0,LinearIndependent ℂ (fun i=>u i z) :=
  (continuousAt_pi.mpr a).eventually b.eventually

structure Frame (L : Sub K r) where
  count : ℕ
  v : Fin count → Row O r
  generic : span (fun i=>embed r (v i))=L
  central : span (fun i=>red r (v i))=place.limit L
  indep : LinearIndependent ℂ (fun i=>red r (v i))

def frame (L : Sub K r) : Frame L := by
  let P := BoundaryFlag.lattice O L
  haveI : Module.Free O P := Module.free_iff_isTorsionFree.mpr inferInstance
  let b := Module.finBasis O P
  exact ⟨Module.finrank O P,fun i=>(b i).val,
    (BoundaryFlag.span_vectors (BoundaryFlag.inc O K r) b).symm.trans
      (BoundaryFlag.recovers (BoundaryFlag.rows_full r)),
    (BoundaryFlag.span_vectors (red r) b).symm.trans (BoundaryFlag.span_eq _ _),
    BoundaryFlag.independent b (place.at_zero r) (BoundaryFlag.stable _ _)⟩

namespace Frame
variable {L : Sub K r} (b : Frame L)
def fibers : Family r := fun z=>span (fun i=>hol (b.v i) z)
theorem zero : b.fibers 0=place.limit L := by
  simp only [fibers,hol_zero,b.central]
theorem realizes : Realizes L b.fibers :=
  ⟨_,inferInstance,_,_,fun i=>Reads.hol (b.v i),b.generic.symm,.of_forall fun _=>rfl⟩
theorem regular : ∀ᶠ z in 𝓝 0,LinearIndependent ℂ (fun i=>hol (b.v i) z) :=
  independent (fun i=>(hol_analytic (b.v i)).continuousAt) (by simpa only [hol_zero] using b.indep)
theorem dim : Module.finrank K L = b.count := by
  rw [←place.rank L,←b.central,span,finrank_span_eq_card b.indep,Fintype.card_fin]
end Frame

namespace Realizes
variable {L M : Sub K r} {V W : Family r}
theorem rank (h : Realizes L V) :
    ∀ᶠz in 𝓝[≠] 0,Module.finrank ℂ (V z) = Module.finrank K L := by
  let b := frame L
  filter_upwards [h.agree b.realizes,b.regular.filter_mono nhdsWithin_le_nhds] with z he hb
  rw [he,Frame.fibers,span,finrank_span_eq_card hb,Fintype.card_fin,b.dim]
end Realizes

end d6frame

/-!
## Lattice operations on actual families
-/

section d6inf

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
theorem span_elim {k : Type} [Field k] {ι κ : Type} (a : ι→Row k r) (b : κ→Row k r) :
    span (Sum.elim a b) = span a ⊔ span b := by
  have h : range (Sum.elim a b)=range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl (mem_range_self _)
      · exact Or.inr (mem_range_self _)
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩
  rw [span,h,Submodule.span_union]

namespace Realizes
variable {L M : Sub K r} {V W : Family r}

theorem sup (h : Realizes L V) (g : Realizes M W) : Realizes (L⊔M) (fun z=>V z⊔W z) := by
  obtain ⟨ι,hI,x,u,hx,rfl,hv⟩ := h
  obtain ⟨κ,hJ,y,v,hy,rfl,hw⟩ := g
  let _ := hI
  let _ := hJ
  refine ⟨ι⊕κ,inferInstance,Sum.elim x y,
    fun i z=>Sum.elim (fun j=>u j z) (fun j=>v j z) i,?_,(span_elim x y).symm,?_⟩
  · rintro (i|i)
    · exact hx i
    · exact hy i
  filter_upwards [hv,hw] with z he hf
  rw [he,hf,span_elim]

theorem inf (h : Realizes L V) (g : Realizes M W) : Realizes (L⊓M) (fun z=>V z⊓W z) := by
  let b := (frame (L⊓M)).realizes
  apply b.congr
  filter_upwards [b.below h inf_le_left,b.below g inf_le_right,h.rank,g.rank,
    (h.sup g).rank,b.rank] with z ha hb hp hq hr hs
  refine Submodule.eq_of_le_of_finrank_eq (le_inf ha hb) ?_
  have a := (V z).finrank_sup_add_finrank_inf_eq (W z)
  have e := L.finrank_sup_add_finrank_inf_eq M
  rw [hp,hq,hr] at a
  rw [hs]
  omega

theorem le_iff (h : Realizes L V) (g : Realizes M W) :
    L≤M ↔ ∀ᶠz in 𝓝[≠] 0,V z≤W z := by
  refine ⟨h.below g,fun he=>sup_eq_right.mp ?_⟩
  obtain ⟨z,hz,ha,hb⟩ := (he.and ((h.sup g).rank.and g.rank)).exists
  change Module.finrank ℂ ↥(V z⊔W z)=_ at ha
  rw [sup_eq_right.mpr hz,hb] at ha
  exact (Submodule.eq_of_le_of_finrank_eq le_sup_right ha).symm

theorem eq_iff (h : Realizes L V) (g : Realizes M W) : L=M ↔ V=ᶠ[𝓝[≠] 0] W := by
  refine ⟨fun e=>(e ▸ h).agree g,fun he=>le_antisymm ?_ ?_⟩
  · exact (h.le_iff g).mpr (he.mono fun _ hz=>hz.le)
  exact (g.le_iff h).mpr (he.mono fun _ hz=>hz.ge)

theorem mem_iff (h : Realizes L V) {x : Row K r} {u : ℂ→Row ℂ r} (a : Reads x u) :
    x∈L ↔ ∀ᶠz in 𝓝[≠] 0,u z∈V z := by
  refine ⟨fun hx=>h.mem hx a,fun he=>?_⟩
  have b := generated (fun _ : Unit=>a)
  have c : span (fun _ : Unit=>x)≤L := (b.le_iff h).mpr (he.mono fun _ hz=>
    Submodule.span_le.mpr (by rintro _ ⟨_,rfl⟩;exact hz))
  exact c (Submodule.subset_span ⟨(),rfl⟩)
end Realizes

end d6inf

end
end SharpPeriods.BoundarySpaces
