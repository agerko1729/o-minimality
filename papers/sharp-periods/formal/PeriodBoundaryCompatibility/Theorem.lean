module

public import PeriodBoundaryCompatibility.Exact

@[expose] public section

/-!
# The V-filtration compatibility of accepted disc systems
-/

namespace SharpPeriods.BoundaryCompatibility

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal BoundaryFiltered

set_option autoImplicit false

noncomputable section

/-!
## Generation along a horizontal subspace and the exceptional obstruction
-/

section d21sub

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r)) (c:Cut A P)
  (W:Submodule K (Row K r)) (w:MapsTo (operator A) W W)

def Generated := ∀p,term g (meet P W) p = meet (term g P p) W

variable (hf:Active g P W)
include w in
theorem sub (p:ℤ) : term g (meet P W) p≤meet (term g P p) W := by
  apply (startFlag g (meet P W)).least A (fun j=>meet (term g P j) W)
  · exact fun j _ hv=>⟨(startFlag g P).base A _ ⟨hv.1.1,hv.2⟩,hv.1.2⟩
  exact fun j _ hv=>⟨(startFlag g P).filtered A _ hv.1,regular w hv.2⟩

include w in
theorem above (hp:V A a≤P) (p:ℤ) : graded a g (meet P W) p=induced A a (F p⊓W) := by
  rw [←initial a g P W hp]
  refine le_antisymm (grade_le _ (sub g P W w p)) ?_
  rintro _ ⟨v,hv,rfl⟩
  exact in_grade _ ((startFlag g _).base A _ ⟨⟨hp v.prop,hv.2⟩,generic g P _ hv.1⟩)

include h c w hf in
theorem generated_of_zero (he:∀p,grade A 0 (meet (term g P p) W)≤graded 0 g (meet P W) p) :
    Generated g P W := by
  have hs : Stable A (W.restrictScalars O) := regular w
  let R := fun Q:Submodule O (Row K r)=>∀p,meet (term g P p) W⊓Q≤term g (meet P W) p
  have hp : R (higher A 0) := fun _ _ hx=>
    (startFlag g _).base A _ ⟨⟨c.left h hx.2,hx.1.2⟩,generic g P _ hx.1.1⟩
  have step (b:ℚ) (ih:R (higher A b))
      (hh:∀p,grade A b (meet (term g P p) W)≤graded b g (meet P W) p) : R (V A b) := by
    rintro p x ⟨hx,hv⟩
    let v:complex (V A b) := ⟨x,hv⟩
    obtain ⟨y,hy,ht⟩ := hh p (in_grade b (x:=v) hx)
    have hz := (BoundaryV.represents v y).mp ht.symm
    have hd : x-y.val∈term g (meet P W) p := ih p ⟨(meet (term g P p) W).sub_mem hx (sub g P W w p hy),hz⟩
    exact (sub_add_cancel x _) ▸ (term g (meet P W) p).add_mem hd hy
  have neg (b:ℚ) (hb:b<0) (ih:R (higher A b)) : R (V A b) := by
    apply step b ih
    intro p x hx
    obtain ⟨hz,hw⟩ := (hf b p).le hx
    obtain ⟨v,hv,rfl⟩ := (d_graded h b g P hb.le ((c.right h).trans (nested h hb)) p).ge hz
    obtain ⟨y,hy,hh⟩ := (derivative_iso h b hs hb.ne).ge hw
    have hm : y=v := (d_iso h b hb.ne).1 hh
    subst y
    obtain ⟨t,ht,hr⟩ := (hf (b+1) (p+1)).ge ⟨hv,hy⟩
    have ht' := ih (p+1) ⟨ht,nested h (by linarith) t.prop⟩
    apply differentiate h b ((startFlag g (meet P W)).filtered A p)
    exact ⟨t,ht',hr⟩
  intro p
  refine le_antisymm (sub g P W w p) ?_
  intro x hx
  obtain ⟨a,ha⟩ := (properties h).exhaustive x
  have hz := BoundaryMinimal.descend h (U:=R) (min_le_right a 0) (step 0 hp he) (fun b _=>neg b)
  exact hz p ⟨hx,(properties h).decreasing (min_le_left _ _) ha⟩

include h w in
theorem direct (hg:Active g (V A 0) W) : Generated g (V A 0) W := by
  apply generated_of_zero h g _ (Or.inl rfl) W w hg
  intro p
  rw [initial 0 g _ W le_rfl,above 0 g _ W w le_rfl]

end d21sub

/-!
## Strictness of the nilpotent image at index one
-/

section d21obs

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r)) (c:Cut A P)
  (W:Submodule K (Row K r)) (w:MapsTo (operator A) W W)

def StrictN := ∀p:ℤ,(induced A (0+1) (F (p+1) ⊓ W)).map (N h (0+1)) =
  (induced A (0+1) (F (p+1))).map (N h (0+1)) ⊓ induced A (0+1) W

include w in
theorem minimum (p:ℤ) : (graded 0 g (meet (higher A 0) W) p).map (forward h 0) =
    (induced A (0+1) (F (p+1) ⊓ W)).map (N h (0+1)) := by
  rw [←d_graded h 0 g _ le_rfl inf_le_left p,above _ g _ W w (nested h (by norm_num)),←Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,t_d,Rat.cast_zero,zero_smul,add_zero]

theorem maximum (hf:Active g (higher A 0) W) (p:ℤ) :
    (grade A 0 (meet (term g (higher A 0) p) W)).map (forward h 0) =
    (induced A (0+1) (F (p+1))).map (N h (0+1)) ⊓ induced A (0+1) W := by
  rw [hf,Submodule.map_inf _ (t_iso h 0).1,BoundaryFiltered.vanishing,BoundaryFiltered.coordinate]

include w in
theorem intermediate (hf:Active g (higher A 0) W) : Generated g (higher A 0) W ↔ StrictN (F:=F) h W := by
  have he (p:ℤ) := minimum h g W w p
  have hm (p:ℤ) := maximum h g W hf p
  constructor
  · intro hg p
    rw [←he,←hm,graded,hg]
  intro hn
  apply generated_of_zero h g _ (Or.inr rfl) W w hf
  intro p x hx
  have ht : forward h 0 x∈(graded 0 g (meet (higher A 0) W) p).map (forward h 0) := by
    rw [he,hn p,←hm]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hr⟩ := ht
  exact (t_iso h 0).1 hr ▸ hy

end d21obs

/-!
## The V-filtration compatibility of accepted disc systems
-/

section d21cert

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r)) (c:Cut A P)
  (W:Submodule K (Row K r)) (w:MapsTo (operator A) W W)

variable {l:ℕ} (U:Fin (l+1)→Submodule K (Row K r))
structure Result : Prop where
  lifts : ∀P:Submodule O (Row K r),Cut A P→(BoundaryPull.Covered A F U ↔ ∀i,Active g P (U i))
  exact : ∀P:Submodule O (Row K r),Cut A P→(BoundaryPull.Covered A F U ↔ ∀i,Extended g P (U i))
  direct : BoundaryPull.Covered A F U → ∀i,Generated g (V A 0) (U i)
  intermediate : BoundaryPull.Covered A F U→∀i,Generated g (higher A 0) (U i) ↔ StrictN (F:=F) h (U i)

theorem result (ht:BoundaryFlag.Flags F U) (hw:∀i,MapsTo (operator A) (U i) (U i)) : Result h g U :=
  ⟨fun P c=>active_iff h g P c ht hw,fun P c=>criterion h g P c ht hw,
    fun hb i=>direct h g _ (hw i) ((active_iff h g _ (Or.inl rfl) ht hw).mp hb i),
    fun hb i=>intermediate h g _ (hw i) ((active_iff h g _ (Or.inr rfl) ht hw).mp hb i)⟩

section Geometric

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)

open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)


theorem realized : Result (BoundaryNearby.regular D J a) (hodge T D h J a) (flagW T D J a) :=
  result _ _ _ (BoundaryMixed.all_flags T D J h a) (fun i=>(BoundaryConnection.weight T D h J a i).2)

def Test (Q:Submodule O (Row K J.r)) :=
  (∀i,Extended (hodge T D h J a) Q (flagW T D J a i)) ∧
  ∀α,∃!M,BoundaryNearby.RelativeAt T D J a α M

theorem local_test (Q:Submodule O (Row K J.r)) (hq:Cut (matrix D J a) Q) :
    BoundaryNearby.Passes T D J a ↔ Test T D h J a Q := by
  have ht := (BoundaryNearby.freeness T D h J a).symm.trans ((realized T D h J a).exact Q hq)
  exact ⟨fun v=>⟨ht.mp v.1,fun α=>(BoundaryNearby.weight_grade T D h J a α).2 v.2⟩,
    fun v=>⟨ht.mpr v.1,fun α _=>(v.2 α).exists⟩⟩

def Arcs := ∀(J:AlgebraicBundle.Chart D.image.M)(b:ℝ)(γ:CurveTest.Arc J.ring b),
  Test T D h J γ.germ (V (matrix D J γ.germ) 0)
theorem arcs : BoundaryMixed.Both T D ↔ Arcs T D h := by
  rw [BoundaryNearby.test T D h]
  exact forall_congr' fun J=>forall_congr' fun _=>forall_congr' fun γ=>local_test T D h J γ.germ _ (Or.inl rfl)

def Claims : Prop :=
  (∀(r l:ℕ)(B:Sq K r)(F:ℤ→Submodule K (Row K r))(U:Fin (l+1)→Submodule K (Row K r))
    (h:Specializable B)(g:Hodge B F),BoundaryFlag.Flags F U→(∀i,MapsTo (operator B) (U i) (U i))→Result h g U) ∧
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k)(h:MixedFlags.Accepted T D),
      (BoundaryMixed.Both T D↔Arcs T D h) ∧
      (∀(J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ]K),Result (BoundaryNearby.regular D J a)
        (hodge T D h J a) (flagW T D J a)) ∧
      ∀(J:AlgebraicBundle.Chart D.image.M)(G:Germ J.ring)(b:ℝ)(f:C(punctured b,Schemes.Point X)),
        Near f J.U G → ∀Q,Cut (matrix D J G.germ) Q →
        (BoundaryMixed.C1 T D f ↔ ∀i,Extended (hodge T D h J G.germ) Q (flagW T D J G.germ i)) ∧
        (BoundaryMixed.Passes T D f ↔ Test T D h J G.germ Q)

theorem verified : Claims := by
  refine ⟨fun _ _ _ _ U h g=>result h g U,fun _ _ _ _ D _ _ T h=>⟨arcs T D h,realized T D h,?_⟩⟩
  intro J G b f hf Q hq
  exact ⟨(BoundaryInvariance.local_test T h h J G f hf).trans ((realized T D h J G.germ).exact Q hq),
    (BoundaryNearby.local_test T D h J G f hf).trans (local_test T D h J G.germ Q hq)⟩
end Geometric

end d21cert

end
end SharpPeriods.BoundaryCompatibility
