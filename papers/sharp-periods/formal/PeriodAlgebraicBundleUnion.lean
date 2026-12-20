module

public import PeriodAlgebraicBundleUnion.Formal
public import PeriodAlgebraicBundleUnion.Mayer
public import PeriodAlgebraicBundleCompare

@[expose] public section

/-! # Formal integration by restriction to the affine support -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleSheet Cycles.Chains
open scoped AffineRings Topology
namespace Absolute
open AffineRings (V quotientHomeo)
open Formal (read total morph)
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (E : Emb A) (F : Emb B) (I : Ideal A)

theorem killed : I=Formal.killed (Ideal.Quotient.mkₐ ℂ I) := Ideal.mk_ker.symm
variable (f : A →ₐ[ℂ] B) (h : I≤Formal.killed f)
include h in
theorem maps : MapsTo (pre f) univ (V I) := by
  intro x _ b hb
  have he : f b=0 := h hb
  change x (f b)=0
  rw [he,map_zero]
abbrev take := pull E F f (maps I f h)
theorem represent (hf : Surjective f) (he : I=Formal.killed f) {n : ℕ}
    (σ : (kind E (V I)).pick n) :
    ∃τ : (kind F univ).pick n,(pre f).comp τ.val=σ.val := by
  let e := AffineRings.surjHomeo I f hf he
  let t : Simp (Pt B) n := ContinuousMap.comp ⟨_,e.symm.continuous⟩
    (Cochains.internal (V I) ⟨σ.val,σ.prop.1⟩)
  have ht : (pre f).comp t=σ.val := ContinuousMap.ext fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨σ.val x,σ.prop.1 x⟩)
  have hi : Injective (pre f) := fun x y h => e.injective (Subtype.ext h)
  exact ⟨⟨t,fun _ => mem_univ _,SmoothDescent.tame_back E F f hi (by change (pre f).comp t ∈ tame _ _;rw [ht];exact σ.prop.2)⟩,ht⟩
theorem detects (hf : Surjective f) (he : I=Formal.killed f) : Injective (take E F I f h).f := by
  intro x y e
  funext n σ
  obtain ⟨τ,ht⟩ := represent E F I f hf he σ
  let a : (kind E (V I)).pick n := ⟨(pre f).comp τ.val,preserves E F f (maps I f h) _ _ τ.prop⟩
  have hh : x n a=y n a := congrFun (congrFun e n) τ
  have : a=σ := Subtype.ext ht
  rwa [this] at hh
theorem bijective (hf : Surjective f) (he : I=Formal.killed f) : Bijective (take E F I f h).h :=
  pull_bijective E F f _ (described E I).captures (full F).captures
    ((Homeomorph.Set.univ _).trans (AffineRings.surjHomeo I f hf he)).toHomotopyEquiv (fun _ => rfl)
def value (u : (total ℂ I).E) : (cochains E (V I)).E := fun n σ =>
  AlgebraicBundleCompare.read E _ n (DeRham.Adic.approx I 1 (u n)) σ
theorem compare (u : (total ℂ I).E) : (take E F I f h).f (value E I u) =
    (AlgebraicBundleCompare.integrate F univ).f ((read f h).f u) := by
  funext n σ
  let a : (kind E (V I)).pick n := ⟨(pre f).comp σ.val,preserves E F f (maps I f h) _ _ σ.prop⟩
  change AlgebraicBundleCompare.read E _ n _ a=AlgebraicBundleCompare.read F _ n ((read f h).f u n) σ
  rw [Formal.read_eq]
  exact (AlgebraicBundleCompare.natural E _ F _ f _ a σ fun _ => rfl).symm

variable [Algebra.FiniteType ℂ A]
abbrev test := take E (AffineRings.affine (A ⧸ I)) I (Ideal.Quotient.mkₐ ℂ I) (killed I).le
theorem injective : Injective (test E I).f := detects _ _ _ _ _ Ideal.Quotient.mk_surjective (killed I)
theorem checkValue (v) : (test E I).f (value E I v)=
    ((AlgebraicBundleCompare.integrate (AffineRings.affine (A ⧸ I)) univ).comp
      (read (Ideal.Quotient.mkₐ ℂ I) (killed I).le)).f v := compare ..
def integrate : Map (total ℂ I) (cochains E (V I)) where
  f := { toFun := value E I
         map_add' := fun _ _ => injective E I (by rw [map_add,checkValue,checkValue,checkValue,map_add])
         map_smul' := fun _ _ => injective E I (by rw [map_smul,checkValue,checkValue,map_smul];rfl) }
  chain x := by
    apply injective E I
    change (test E I).f ((cochains E (V I)).d (value E I x))=(test E I).f (value E I ((total ℂ I).d x))
    rw [← Map.chain,checkValue,checkValue,Map.chain]
end Absolute
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Naturality, including restrictions of the closed support -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleSheet Cycles.Chains
open scoped AffineRings Topology
namespace Absolute
open AffineRings (V quotientHomeo)
open Formal (read total morph)
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (E : Emb A) (F : Emb B) (I : Ideal A)

open DeRham
variable [Algebra.FiniteType ℂ A]
theorem computes (v : (total ℂ I).E) {n} (w : Omega ℂ A n) (h : Adic.Lifts I 1 (v n) w)
    (σ : (kind E (V I)).pick n) :
    (integrate E I).f v n σ = AlgebraicBundleCompare.read E _ n w σ := by
  let f := Ideal.Quotient.mkₐ ℂ I
  let F := AffineRings.affine (A ⧸ I)
  obtain ⟨τ,hτ⟩ := represent E F I f Ideal.Quotient.mk_surjective (killed I) σ
  have u : DeRham.pull f n (Adic.approx I 1 (v n)) = DeRham.pull f n w :=
    (Formal.read_eq f (killed I).le v n).symm.trans (Formal.read_lift f (killed I).le v h)
  have e (b : Omega ℂ A n) := AlgebraicBundleCompare.natural E (V I) F _ f b σ τ
    (fun x => DFunLike.congr_fun hτ.symm x)
  exact (e _).symm.trans ((congrArg (fun x => AlgebraicBundleCompare.read F _ n x τ) u).trans (e w))

variable {I} (f : A →ₐ[ℂ] B) {J : Ideal B} (h : I≤J.comap f)
omit [Algebra.FiniteType ℂ A] in
include h in
theorem mapped : MapsTo (pre f) (V J) (V I) := fun _ hz _ ha => hz (h ha)
theorem natural [Algebra.FiniteType ℂ B] :
    Map.Commutes (Formal.morph f h) (AlgebraicBundleSheet.pull E F f (mapped f h))
      (integrate E I) (integrate F J) := by
  intro u
  funext n σ
  let a : (kind E (V I)).pick n := ⟨(pre f).comp σ.val,preserves E F f (mapped f h) _ _ σ.prop⟩
  change (integrate F J).f ((Formal.morph f h).f u) n σ = (integrate E I).f u n a
  rw [computes F J _ _ (pull_lift f h (Adic.lifts I 1 (u n))),computes E I _ _ (Adic.lifts I 1 (u n))]
  exact AlgebraicBundleCompare.natural E _ F _ f _ a σ fun _ => rfl
omit [Algebra.FiniteType ℂ A] in
theorem sub {L : Ideal A} (hi : I≤L) : V L ⊆ V I := fun _ hz _ ha => hz (hi ha)
theorem nested {L : Ideal A} (hi : I≤L) :
    Map.Commutes (Formal.along ℂ hi) (Cochains.cut (frame E).map (sub hi)) (integrate E I) (integrate E L) := by
  exact natural E E (AlgHom.id ℂ A) (J:=L) hi
omit [Algebra.FiniteType ℂ A] in
theorem radical (L : Ideal A) : V L.radical=V L := by
  refine Subset.antisymm (sub Ideal.le_radical) ?_
  intro x hx a ha
  obtain ⟨n,hn⟩ := ha
  change x a=0
  by_contra! he
  exact pow_ne_zero n he ((map_pow x a n).symm.trans (hx hn))
omit [Algebra.FiniteType ℂ A] in
theorem meet (L : Ideal A) : V (I⊓L)=V I ∪ V L := by
  refine Subset.antisymm ?_ (union_subset (sub inf_le_left) (sub inf_le_right))
  intro x hx
  by_cases he : x∈V I
  · exact .inl he
  right
  obtain ⟨a,ha,hu⟩ := Set.not_subset.mp he
  intro b hb
  have hv : x (a*b)=0 := hx (show a*b∈I⊓L from ⟨I.mul_mem_right _ ha,L.mul_mem_left _ hb⟩)
  rw [map_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hu
omit [Algebra.FiniteType ℂ A] in
theorem join (L : Ideal A) : V (I⊔L)=V I ∩ V L :=
  Subset.antisymm (subset_inter (sub le_sup_left) (sub le_sup_right)) fun x h =>
    (show I ⊔ L ≤ RingHom.ker x.toRingHom from sup_le h.1 h.2)
end Absolute
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Closed unions and radical decompositions into smooth intersections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
variable (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A]
/-- Finite Mayer–Vietoris decompositions with smooth leaves, up to nilpotents. -/
inductive Pieces : Ideal A → Prop
  | leaf {I} (h : Algebra.Smooth K (A ⧸ I)) : Pieces I
  | same {I J} (h : I.radical=J.radical) (p : Pieces J) : Pieces I
  | union {I J} (p : Pieces I) (q : Pieces J) (r : Pieces (I⊔J)) : Pieces (I⊓J)
variable {K}
theorem reduced {I : Ideal A} (h : Algebra.Smooth K (A ⧸ I.radical)) : Pieces K I :=
  .same (Ideal.radical_idem _).symm (.leaf h)
omit [Algebra K A] in
theorem distribute (I J L : Ideal A) : (I⊔(J⊓L)).radical=((I⊔J)⊓(I⊔L)).radical := by
  refine le_antisymm (Ideal.radical_mono (le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _))) ?_
  rw [Ideal.radical_le_radical_iff]
  intro x hx
  refine ⟨2,?_⟩
  rw [pow_two]
  have h := Ideal.mul_mem_mul hx.1 hx.2
  refine (show (I⊔J)*(I⊔L) ≤ I⊔(J⊓L) from ?_) h
  rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
  exact sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left) (Ideal.mul_le_left.trans le_sup_left))
    (sup_le (Ideal.mul_le_right.trans le_sup_left) (Ideal.mul_le_inf.trans le_sup_right))
variable {ι : Type} (f : ι → Ideal A)
omit [Algebra K A] in
theorem finite_distribute (s : Finset ι) (I : Ideal A) :
    (I⊔s.inf f).radical=(s.inf fun j => I⊔f j).radical := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.inf_insert,Finset.inf_insert,distribute,Ideal.radical_inf,Ideal.radical_inf,ih]
theorem assemble (s : Finset ι) (h : s.Nonempty)
    (hs : ∀u⊆s,u.Nonempty → Pieces K (u.sup f)) : Pieces K (s.inf f) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp at h
  | insert a s ha ih =>
    have he : Pieces K (f a) := by simpa using hs {a} (by simp) (by simp)
    by_cases hn : s.Nonempty
    · rw [Finset.inf_insert]
      refine .union he (ih f hn fun u hu => hs u (hu.trans (Finset.subset_insert _ _))) ?_
      apply Pieces.same (finite_distribute f s (f a))
      apply ih _ hn
      intro u hu hv
      have eq : u.sup (fun j => f a ⊔ f j)=(insert a u).sup f := by
        rw [Finset.sup_insert]
        refine le_antisymm (Finset.sup_le fun i hi => sup_le_sup_left (Finset.le_sup hi) _) (sup_le ?_ ?_)
        · obtain ⟨b,hb⟩ := hv
          exact le_sup_left.trans (Finset.le_sup (f:=fun j => f a ⊔ f j) hb)
        exact Finset.sup_le fun j hj => le_sup_right.trans (Finset.le_sup (f:=fun j => f a ⊔ f j) hj)
      rw [eq]
      exact hs _ (Finset.insert_subset_insert _ hu) (by simp)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using he

end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Grothendieck–Hartshorne comparison for singular closed unions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleSheet Cycles.Chains
open scoped AffineRings Topology
namespace Absolute
open AffineRings (V quotientHomeo)
open Formal (read total morph)
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (E : Emb A) (F : Emb B) (I : Ideal A)

variable [Algebra.FiniteType ℂ A]
abbrev Compared := Bijective (integrate E I).h
theorem thick : Compared E I ↔ Compared E I.radical := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ _
  let e := (nested E (I:=I) Ideal.le_radical)
  have ha := Formal.thick ℂ (I:=I) Ideal.le_radical le_rfl
  have hb : Bijective (Cochains.cut (frame E).map (sub (I:=I) Ideal.le_radical)).h := by
    have h (S T : Set (Pt A)) (i : S⊆T) (eq : S=T) : Bijective (Cochains.cut (frame E).map i).h := by
      subst S
      exact Map.bijective _ bijective_id
    exact h _ _ _ (radical I)
  constructor
  · intro hv; exact right (show Map.Commutes _ _ _ _ from fun x => (e x).symm) hv ha hb
  exact SmoothDescent.two e ha hb

theorem unions [Algebra.Smooth ℂ A] (J : Ideal A)
    (a : Compared E I) (b : Compared E J) (c : Compared E (I⊔J)) : Compared E (I⊓J) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ _
  let s := Formal.square ℂ (I:=I) (I':=J) inf_le_left inf_le_right le_sup_left le_sup_right
  let t := commutes (frame E) (sub (I:=I⊓J) inf_le_left) (sub (L:=I⊔J) le_sup_right)
    (sub inf_le_right) (sub le_sup_left)
  have ht : Bijective t.mv.h := mayer (frame E) _ _ _ _ (join J).superset (meet J).subset
    ((AffineRings.closed I).preimage continuous_subtype_val) ((AffineRings.closed J).preimage continuous_subtype_val)
    (described E _) (described E _) (described E _) (described E _)
  exact SmoothDescent.cube s t (nested E _) (nested E _) (nested E _) (nested E _)
    (Formal.mayer ℂ _ _ _ _ rfl rfl) ht a b c

theorem smooth {ι : Type} [Finite ι] (R : Emb (MvPolynomial ι ℂ))
    (J : Ideal (MvPolynomial ι ℂ)) [Algebra.Smooth ℂ ((MvPolynomial ι ℂ) ⧸ J)] : Compared R J := by
  let Y := AffineRings.affine ((MvPolynomial ι ℂ) ⧸ J)
  let f := Ideal.Quotient.mkₐ ℂ J
  have h := killed J
  have : Algebra.FormallySmooth ℂ ((MvPolynomial ι ℂ) ⧸ J) := (show Algebra.Smooth ℂ _ from inferInstance).1
  have he (H : Ideal (MvPolynomial ι ℂ)) (e : H=Formal.killed f) : Bijective (Formal.read f e.le).h := by
    subst H
    exact Formal.smooth f Ideal.Quotient.mk_surjective
  have m : Map.Commutes (Formal.read f h.le) (take R Y J f h.le)
      (integrate R J) (AlgebraicBundleCompare.integrate Y univ) := fun _ => (compare _ _ _ _ _ _).symm
  exact SmoothDescent.two m (he J h) (bijective R Y _ _ _ Ideal.Quotient.mk_surjective h)
    (AlgebraicBundleCompare.smooth Y)

theorem result {ι : Type} [Finite ι] (R : Emb (MvPolynomial ι ℂ))
    (J : Ideal (MvPolynomial ι ℂ)) (p : Pieces ℂ J) : Compared R J := by
  induction p with
  | leaf h => have := h;exact smooth R _
  | same h _ ih => exact (thick _ _).mpr (h.symm ▸ (thick _ _).mp ih)
  | union _ _ _ a b c => exact unions _ _ _ a b c
end Absolute
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Independence from the smooth ambient algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleSheet
open scoped Topology AffineRings
variable {K : Type} [CommRing K] {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (hf : Surjective f) (I : Ideal B)
abbrev modMap : A ⧸ I.comap f →ₐ[K] B ⧸ I :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K I).comp f) fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
include hf in
theorem mod_bijective : Bijective (modMap f I) := by
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hu : f x - f y ∈ I := Ideal.Quotient.eq.mp h
    exact Ideal.Quotient.eq.mpr (show f (x-y) ∈ I by rwa [map_sub])
  intro b
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨w,rfl⟩ := hf v
  exact ⟨Ideal.Quotient.mk _ w,rfl⟩
include hf in
theorem join (J : Ideal B) : (I⊔J).comap f=I.comap f⊔J.comap f := by
  refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left) (Ideal.comap_mono le_sup_right))
  intro x hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (show f x ∈ I ⊔ J from hx)
  obtain ⟨w,rfl⟩ := hf u
  have h' : f (x-w)=v := by rw [map_sub,← he,add_sub_cancel_left]
  exact Submodule.mem_sup.mpr ⟨w,hu,x-w,show f (x-w)∈J from h'.symm ▸ hv,add_sub_cancel _ _⟩
include hf in
theorem Pieces.pull (p : Pieces K I) : Pieces K (I.comap f) := by
  induction p with
  | leaf h => have := h;exact .leaf (Algebra.Smooth.of_equiv (AlgEquiv.ofBijective _ (mod_bijective f hf _)).symm)
  | same h _ ih => exact .same (by rw [← Ideal.comap_radical,← Ideal.comap_radical,h]) ih
  | union _ _ _ a b c => rw [join f hf] at c; exact .union a b c

namespace Absolute
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] (E : Emb R) (J : Ideal R)
theorem comparison (p : Pieces ℂ J) : Compared E J := by
  let H := AffineRings.affine (AffineRings.P E.number)
  have h := result H _ (Pieces.pull E.π E.onto _ p)
  have : Algebra.FormallySmooth ℂ R := (show Algebra.Smooth ℂ R from inferInstance).1
  let e := natural H E E.π (J:=J) le_rfl
  exact right (show Map.Commutes _ _ _ _ from fun x => (e x).symm) h
    (Formal.project _ _ E.onto (FormalSmooth.poincare _ _ E.onto).2)
    (pull_bijective _ _ _ _ (described _ _).captures (described _ _).captures
      (AffineRings.onLocus _ E.onto J).toHomotopyEquiv (fun _ => rfl))
end Absolute
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Finite closed covers with smooth reduced intersections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleSheet
open scoped AffineRings
structure Claims : Prop where
  affine : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] (E : Emb R) (J : Ideal R),
    Pieces ℂ J → Absolute.Compared E J
  cover : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {ι : Type}
    (J : Ideal R) (f : ι → Ideal R) (s : Finset ι),s.Nonempty → J.radical=(s.inf f).radical →
    (∀u⊆s,u.Nonempty → Algebra.Smooth K (R ⧸ (u.sup f).radical)) → Pieces K J
theorem verified : Claims where
  affine := @Absolute.comparison
  cover _ f s hp he hs := .same he (assemble f s hp fun u hu hn => reduced (hs u hu hn))

end SharpPeriods.AlgebraicBundleUnion
