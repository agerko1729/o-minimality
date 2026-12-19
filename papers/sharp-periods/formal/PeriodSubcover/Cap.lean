module

public import PeriodLeray.Deletion
public import PeriodRefinement.Compare

@[expose] public section

/-! # Removing upper sets of intersections by completing at the unit ideal -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] (A : Covering l K)
    {U : Set (Index l)} (s : Upper U) (i : Index l)

abbrev cap : Covering l K where
  ring := A.ring
  ideal i := if i ∈ U then ⊤ else A.ideal i
  restrict := A.restrict
  comp := A.comp
  id := A.id
  along i j h := by
    by_cases hj : j ∈ U
    · rw [ite_eq_left hj,Ideal.comap_top];exact le_top
    rw [ite_eq_right hj,ite_eq_right (mt (s i j h) hj)]
    exact A.along _ _ _

theorem cap_in (h : i ∈ U) : (cap A s).ideal i = ⊤ := ite_eq_left h

theorem cap_out (h : i ∉ U) : (cap A s).ideal i = A.ideal i := ite_eq_right h

def remove : Hom A (cap A s) where
  map i := AlgHom.id _ _
  comm _ _ _ := rfl
  along i := by
    change A.ideal i ≤ if i ∈ U then ⊤ else A.ideal i
    split
    · exact le_top
    exact le_rfl

variable {A} {B : Covering l K} (g : Hom A B)

def onCap : Hom (cap A s) (cap B s) where
  map := g.map
  comm := g.comm
  along i := by
    by_cases hi : i ∈ U
    · rw [cap_in _ _ _ hi,cap_in _ _ _ hi,Ideal.comap_top]
    rw [cap_out _ _ _ hi,cap_out _ _ _ hi]
    exact g.along i

theorem cap_closed (h : g.Closed) : (onCap s g).Closed := by
  intro i
  refine ⟨(h i).1,?_⟩
  by_cases hi : i ∈ U
  · rw [cap_in _ _ _ hi,cap_in _ _ _ hi,Ideal.comap_top]
  rw [cap_out _ _ _ hi,cap_out _ _ _ hi]
  exact (h i).2

theorem cap_comm : (onCap s g).comp (remove A s) = (remove B s).comp g := Hom.ext rfl

variable {R : Type} [CommRing R] [Algebra K R] {I J : Ideal R} (n : ℕ)

theorem empty (he : I = ⊤) : Subsingleton (Completed K I n) := by
  subst I
  refine ⟨fun x y => Adic.ext fun p => ?_⟩
  have hz (x : Completed K (⊤ : Ideal R) n) : Adic.Lifts ⊤ p x 0 := by
    obtain ⟨v,hv⟩ := Adic.exists_lift ⊤ p x
    refine Eq.trans ?_ hv
    apply (Submodule.Quotient.eq _).mpr
    have h : (1 : R) ∈ (⊤ : Ideal R)^p := by
      rw [← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
      exact Submodule.mem_top
    change 0-v ∈ (⊤ : Ideal R)^p • (⊤ : Submodule R (Omega K R n))
    rw [← one_smul R (0-v)]
    exact Submodule.smul_mem_smul h Submodule.mem_top
  exact ⟨0,hz x,hz y⟩

theorem identical (h : I ≤ J.comap (AlgHom.id K R)) (e : J = I) :
    Bijective (transfer (AlgHom.id K R) h n) := by
  subst J
  have he : ⇑(transfer (AlgHom.id K R) h n) = id := funext fun z => transfer_id z h
  rw [he]
  exact bijective_id

variable [Algebra ℂ K] (A : Covering l K)

theorem cell_in (h : i ∈ U) : Subsingleton ((cap A s).cochains.Space n i) :=
  empty n (cap_in A s i h)

theorem cell_out (h : i ∉ U) : Bijective ((remove A s).cell n i) :=
  identical n ((remove A s).along i) (cap_out A s i h)

theorem kernel (x : A.cochains.Cochain) : (remove A s).total x = 0 ↔ x ∈ supported A U := by
  constructor
  · intro h n i hi
    apply (cell_out s i n A hi).1
    rw [map_zero]
    exact congrFun (congrFun h n) i
  intro h
  funext n i
  by_cases hi : i ∈ U
  · exact (cell_in s i n A hi).elim _ _
  rw [Hom.total_apply,h n i hi,map_zero]
  rfl

end SharpPeriods.Subcover


end

/-! # Restriction away from a supported subcomplex -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Subcover

variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {U : Set (Index l)} (s : Upper U)
    (A : Covering l K) (ha : Acyclic A U)

theorem lift {y : (cap A s).cochains.Cochain} (hy : y ∈ (cap A s).cochains.grade k) :
    ∃ x ∈ A.cochains.grade k, (remove A s).total x = y := by
  have he (n : ℕ) (i : (shape l).Node) : ∃ x : A.cochains.Space n i,
      (n+(shape l).level i ≠ k → x = 0) ∧ (remove A s).cell n i x = y n i := by
    by_cases hi : i ∈ U
    · exact ⟨0,fun _ => rfl,(cell_in s i n A hi).elim _ _⟩
    obtain ⟨x,hx⟩ := (cell_out s i n A hi).2 (y n i)
    exact ⟨x,fun hn => (cell_out s i n A hi).1 (by rw [map_zero,hx,hy n i hn]),hx⟩
  choose z hz hw using he
  exact ⟨z,hz,funext fun n => funext fun i => hw n i⟩

include ha in
theorem lift_cycle : Surjective ((remove A s).cycles k) := by
  intro z
  obtain ⟨x,hx,he⟩ := lift s A z.2.1
  have hd : A.cochains.D x ∈ A.cochains.cycles (k+1) := A.cochains.complex A.cancel (k+1) ⟨x,hx,rfl⟩
  have hn : (remove A s).total (A.cochains.D x) = 0 := by rw [Hom.total_D,he]; exact z.2.2
  obtain ⟨y,hy,hz,_,hw⟩ := ha _ _ ((kernel s A _).mp hn) hd
  have hc : x-y ∈ A.cochains.cycles k := ⟨Submodule.sub_mem _ hx hz,show A.cochains.D (x-y) = 0 by rw [map_sub,hw,sub_self]⟩
  refine ⟨⟨x-y,hc⟩,Subtype.ext ?_⟩
  change (remove A s).total (x-y) = z.val
  rw [map_sub,he,(kernel s A _).mpr hy,sub_zero]

include ha in
theorem exactness {x : A.cochains.Cochain} (hx : x ∈ A.cochains.cycles k) (he : (remove A s).total x ∈ (cap A s).cochains.boundaries k) :
    x ∈ A.cochains.boundaries k := by
  cases k with
  | zero =>
    obtain ⟨y,_,_,hg,hw⟩ := ha 0 _ ((kernel s A _).mp he) hx
    rw [hg rfl,map_zero] at hw
    exact hw.symm
  | succ k =>
    obtain ⟨y,hy,hg⟩ := he
    obtain ⟨v,hv,hh⟩ := lift s A hy
    have hp : (remove A s).total (x-A.cochains.D v) = 0 := by rw [map_sub,Hom.total_D,hh,hg,sub_self]
    have hc := Submodule.sub_mem _ hx (A.cochains.complex A.cancel (k+1) ⟨v,hv,rfl⟩)
    obtain ⟨w,_,hw,_,hq⟩ := ha _ _ ((kernel s A _).mp hp) hc
    exact ⟨w+v,Submodule.add_mem _ hw hv,by rw [map_add,hq,sub_add_cancel]⟩

include ha in
theorem restriction (k : ℕ) : Bijective ((remove A s).induced k) := by
  constructor
  · intro u v he
    obtain ⟨x,rfl⟩ := A.cochains.surj k u
    obtain ⟨y,rfl⟩ := A.cochains.surj k v
    rw [Hom.induced_class,Hom.induced_class,(cap A s).cochains.same] at he
    rw [A.cochains.same]
    refine exactness s A ha (Submodule.sub_mem _ x.2 y.2) ?_
    rw [map_sub]
    exact he
  intro u
  obtain ⟨v,rfl⟩ := (cap A s).cochains.surj k u
  obtain ⟨w,rfl⟩ := lift_cycle s A ha v
  exact ⟨_,(remove A s).induced_class k w⟩

end SharpPeriods.Subcover


end

/-! # Detecting acyclicity on cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Subcover

variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {U : Set (Index l)} (s : Upper U)
    (A : Covering l K) (h : ∀ k, Bijective ((remove A s).induced k))

include h in
theorem lift_exact (w : (cap A s).cochains.cycles k) :
    ∃ x ∈ A.cochains.cycles k, (remove A s).total x = w.val := by
  obtain ⟨z,hz⟩ := (h k).2 ((cap A s).cochains.classOf k w)
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  rw [Hom.induced_class,(cap A s).cochains.same] at hz
  change (remove A s).total x.val - w.val ∈ (cap A s).cochains.boundaries k at hz
  cases k with
  | zero => exact ⟨x.val,x.2,sub_eq_zero.mp hz⟩
  | succ k =>
    obtain ⟨v,hv,he⟩ := hz
    obtain ⟨y,hy,hg⟩ := lift s A hv
    refine ⟨x.val-A.cochains.D y,Submodule.sub_mem _ x.2 (A.cochains.complex A.cancel (k+1) ⟨y,hy,rfl⟩),?_⟩
    rw [map_sub,Hom.total_D,hg,he,sub_sub_cancel]

include h in
theorem acyclic : Acyclic A U := by
  intro k u hu hc
  let x : A.cochains.cycles k := ⟨u,hc⟩
  have hz : (remove A s).cycles k x = 0 := Subtype.ext ((kernel s A u).mpr hu)
  have he : A.cochains.classOf k x = A.cochains.classOf k 0 := by
    apply (h k).1
    rw [Hom.induced_class,hz,map_zero,map_zero,map_zero]
  rw [A.cochains.same,Submodule.coe_zero,sub_zero] at he
  change u ∈ A.cochains.boundaries k at he
  cases k with
  | zero => exact ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,fun _ => rfl,(map_zero _).trans he.symm⟩
  | succ k =>
    obtain ⟨y,hy,hg⟩ := he
    let f := remove A s
    have hb : f.total y ∈ (cap A s).cochains.cycles k := by
      refine ⟨f.graded k hy,show (cap A s).cochains.D (f.total y) = 0 by rw [← Hom.total_D,hg];exact (kernel s A u).mpr hu⟩
    obtain ⟨v,hv,hr⟩ := lift_exact s A h ⟨_,hb⟩
    refine ⟨y-v,(kernel s A _).mp ?_,Submodule.sub_mem _ hy hv.1,fun he => (Nat.succ_ne_zero _ he).elim,?_⟩
    · rw [map_sub,hr,sub_self]
    rw [map_sub,hg,hv.2,sub_zero]

theorem detects : Acyclic A U ↔ ∀ k, Bijective ((remove A s).induced k) :=
  ⟨restriction s A,acyclic s A⟩

end SharpPeriods.Subcover


end

/-! # Independence of supported acyclicity from a smooth presentation -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {U : Set (Index l)} (s : Upper U)
    {A B C : Covering l K}
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
    (p : Hom B A) (hp : p.Closed)

include hp in
theorem criterion (k : ℕ) :
    Bijective ((remove B s).induced k) ↔ Bijective (Homotopy.functor (remove A s) k) := by
  let P := FormalSmooth.identify p hp k
  let Q := FormalSmooth.identify (onCap s p) (cap_closed s p hp) k
  have he : ((onCap s p).comp (remove B s)).Agrees ((remove A s).comp p) := by rw [cap_comm];exact Hom.self _
  have hw : Q ∘ (remove B s).induced k = Homotopy.functor (remove A s) k ∘ P :=
    funext (FormalSmooth.natural p hp _ _ _ _ he)
  constructor
  · intro hd
    have h := Q.bijective.comp hd
    rw [hw] at h
    exact ⟨h.1.of_comp_right P.surjective,h.2.of_comp⟩
  intro hd
  have h := hd.comp P.bijective
  rw [← hw] at h
  exact ⟨h.1.of_comp,h.2.of_comp_left Q.injective⟩

include s hp in
theorem independent [∀ i, Algebra.FiniteType K (C.ring i)]
    [∀ i, Algebra ℂ (C.ring i)] [∀ i, IsScalarTower ℂ K (C.ring i)] [∀ i, Algebra.FormallySmooth K (C.ring i)]
    (q : Hom C A) (hq : q.Closed) :
    Acyclic B U ↔ Acyclic C U := by
  rw [detects s,detects s]
  exact forall_congr' fun k => (criterion s p hp k).trans (criterion s q hq k).symm

end SharpPeriods.Subcover
