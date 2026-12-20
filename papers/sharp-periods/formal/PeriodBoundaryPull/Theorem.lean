module

public import PeriodBoundaryPull.Comparison

@[expose] public section

/-!
# Freeness on unipotent covers of a given meromorphic connection
-/

namespace SharpPeriods.BoundaryPull

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## A common refinement for two unipotent covers
-/

section d5iterate

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
open BoundaryFlag (Flags act C1 lattice FreeGrades)
variable (P : Submodule O (Row K r)) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r))
namespace Change
variable (p q : Change)

theorem apply_eq (he : p.field=q.field) (A:Sq K r) : p.apply A=q.apply A := by
  simp only [apply,speed,he]
theorem space_eq (he : p.field=q.field) : p.space (r:=r)=q.space := by
  rw [space,space,he]

theorem after_space : (p.after q).space (r:=r) = q.space ∘ p.space := by
  funext L
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨v,hv,rfl⟩
    rw [field_after]
    exact BoundaryFlag.maps_row _ _ (BoundaryFlag.maps_row _ _ hv)
  simp only [Function.comp_apply,space,BoundaryFlag.extend_rank]

end Change
theorem power_after {n m : ℕ} (hn : 0<n) (hm : 0<m) :
    ((power n hn).after (power m hm)).field=(power (n*m) (mul_pos hn hm)).field :=
  Change.field_eq _ (.of_forall fun z=>by change (z^m)^n=z^(n*m);rw [←pow_mul,mul_comm])

def Check (p : Change) (A : Sq K r) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r)) :=
  ∃Q,Nil (p.apply A) Q ∧ Strict Q (p.space ∘ F) (p.space ∘ W)
def Covered (A : Sq K r) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r)) :=
  ∃n,∃hn:0<n,Check (power n hn) A F W
variable {A : Sq K r} {P F W} (h : Flags F W)

theorem check_iff {p : Change} (hp : Nil (p.apply A) P) :
    Check p A F W ↔ Strict P (p.space ∘ F) (p.space ∘ W) :=
  ⟨fun ⟨_,hq,hs⟩=>hq.same hp ▸ hs,fun hh=>⟨_,hp,hh⟩⟩

theorem check_eq {p q : Change} (hg : p.field=q.field) : Check p A F W ↔ Check q A F W := by
  rw [Check,Check,p.apply_eq q hg,p.space_eq q hg]

theorem check_after (p q : Change) :
    Check (p.after q) A F W ↔ Check q (p.apply A) (p.space ∘ F) (p.space ∘ W) := by
  rw [Check,Check,p.compose,p.after_space]
  rfl

include h in
theorem refines (p q : Change) (hp : ∃P,Nil (p.apply A) P) :
    Check p A F W ↔ Check (p.after q) A F W := by
  obtain ⟨P,hP⟩ := hp
  obtain ⟨Q,hQ,he⟩ := hP.change (l:=l) q
  rw [check_iff hP,check_after,check_iff hQ]
  exact he _ _ (p.flags h)

include h in
theorem compare {p q u v : Change} (hp : ∃P,Nil (p.apply A) P) (hq : ∃P,Nil (q.apply A) P)
    (he : (p.after u).field=(q.after v).field) : Check p A F W ↔ Check q A F W := by
  rw [refines h p u hp,refines h q v hq,check_eq he]

include h in
theorem covers {n : ℕ} (hn : 0<n) (hp : ∃P,Nil ((power n hn).apply A) P) :
    Covered A F W ↔ Check (power n hn) A F W := by
  constructor
  · rintro ⟨m,hm,Q,hQ,hs⟩
    have he : ((power m hm).after (power n hn)).field = ((power n hn).after (power m hm)).field := by
      simp only [power_after,mul_comm n m]
    exact (compare h ⟨Q,hQ⟩ hp he).mp ⟨Q,hQ,hs⟩
  exact fun hh=>⟨_,hn,hh⟩

include h in
theorem already (hp : Nil A P) : Covered A F W ↔ Strict P F W := by
  obtain ⟨Q,hQ,he⟩ := hp.change (l:=l) (power 1 one_pos)
  rw [covers h one_pos ⟨Q,hQ⟩,check_iff hQ,he F W h]

end d5iterate

/-!
## Invariance of the ramified test under arbitrary nonconstant changes of disc parameter
-/

section d5root

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
open BoundaryFlag (Flags act C1 lattice FreeGrades)
variable (P : Submodule O (Row K r)) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r))

private theorem split_parameter {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (h0 : p 0=0) (hv : ¬ ∀ᶠ z in 𝓝 (0:ℂ),p z=0) :
    ∃ m : ℕ,m≠0 ∧ ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ),p z=z^m * Complex.exp (v z) := by
  obtain ⟨m,a,ha,hb,h⟩ := hp.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hv
  have hm : m≠0 := by
    rintro rfl
    exact hb (by simpa [h0] using h.self_of_nhds.symm)
  let v := fun z => Complex.log (a 0)+Complex.log (a z/a 0)
  have t : AnalyticAt ℂ v 0 := analyticAt_const.add (ha.div_const.clog (by simp [hb]))
  refine ⟨m,hm,v,t,?_⟩
  filter_upwards [h,ha.continuousAt.eventually_ne hb] with z hz hn
  dsimp only [v]
  rw [Complex.exp_add,Complex.exp_log hb,Complex.exp_log (div_ne_zero hn hb),mul_div_cancel₀ _ hb]
  simpa only [sub_zero,smul_eq_mul] using hz


theorem Change.root (p : Change) {n : ℕ} (hn : 0<n) :
    ∃q:Change,(p.after (power n hn)).field=((power n hn).after q).field := by
  have hp : ¬ ∀ᶠz in 𝓝 (0:ℂ), p.p z=0 := by
    intro h;obtain ⟨_,he,hv⟩ := ((h.filter_mono nhdsWithin_le_nhds).and p.puncture).exists
    exact hv he
  obtain ⟨m,hm,v,hv,he⟩ := split_parameter p.hol p.zero hp
  let g := fun z:ℂ=>z^m*Complex.exp (v (z^n)/n)
  have hg : AnalyticAt ℂ g 0 := (analyticAt_id.pow m).mul (((power n hn).analytic hv).div_const.cexp)
  have hz : g 0=0 := by simp [g,hm]
  have hu : ∀ᶠz in 𝓝[≠] (0:ℂ),g z≠0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero (pow_ne_zero m hz) (Complex.exp_ne_zero _)
  refine ⟨⟨g,hg,hz,hu⟩,Change.field_eq _ ?_⟩
  filter_upwards [((power n hn).small.eventually he).filter_mono nhdsWithin_le_nhds] with z h
  change p.p (z^n)=g z ^ n
  change p.p (z^n)=_ at h
  rw [h]
  simp only [power,g,mul_pow,←pow_mul,mul_comm n m,←Complex.exp_nat_mul,mul_div_cancel₀ _ (show (n:ℂ)≠0 by exact_mod_cast hn.ne')]

variable {A : Sq K r} {P F W} (ha : Accessible A) (h : Flags F W)
include ha
theorem changed (p : Change) : Accessible (p.apply A) := by
  obtain ⟨n,hn,U,hu⟩ := ha
  obtain ⟨q,he⟩ := p.root hn
  obtain ⟨V,hv,_⟩ := hu.change (l:=0) q
  refine ⟨n,hn,V,?_⟩
  rwa [←Change.compose,Change.apply_eq _ _ he,Change.compose]

include h in
theorem invariant (p : Change) :
    Covered A F W ↔ Covered (p.apply A) (p.space ∘ F) (p.space ∘ W) := by
  obtain ⟨n,hn,U,hu⟩ := ha
  obtain ⟨q,he⟩ := p.root hn
  obtain ⟨V,hv,_⟩ := hu.change (l:=l) q
  have ht : Nil ((power n hn).apply (p.apply A)) V := by
    rwa [←Change.compose,Change.apply_eq _ _ he,Change.compose]
  rw [covers h hn ⟨_,hu⟩,covers (p.flags h) hn ⟨_,ht⟩,←check_after,check_eq he]
  exact refines h (power n hn) q ⟨_,hu⟩

include h in
theorem analytic_test {p : Change} (hp : Nil (p.apply A) P) :
    Covered A F W ↔ Strict P (p.space ∘ F) (p.space ∘ W) :=
  (invariant ha h p).trans (already (p.flags h) hp)

end d5root

/-!
## Single weights and mixed systems split by Hodge-preserving horizontal projections
-/

section d5positive

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
open BoundaryFlag (Flags act C1 lattice FreeGrades)
variable (P : Submodule O (Row K r)) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r))
open BoundaryFlag (Nested Projects)
def inclusion : P →ₛₗ[inc] Row K r where
  toFun := P.subtype
  map_add' := map_add _
  map_smul' a x := (map_smul P.subtype a x).trans (IsScalarTower.algebraMap_smul K _ _).symm

variable {P F W}
theorem nested (hp : P.FG) (w : Monotone W) (t : Nested F W) : Strict P F W := by
  let _ := Module.Finite.of_fg hp
  exact BoundaryFlag.nested (inclusion P) F W w t

theorem single (hp : P.FG) (w : Monotone W) (t : ∀i,W i=⊥ ∨ W i=⊤) : Strict P F W :=
  nested hp w (by intro i j;rcases t i with h|h <;> simp [h])

def Split (A : Sq K r) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r)) :=
  ∀i,∃U:Sq K r,Horizontal A A U ∧ BoundaryFlag.Projects F (W i) U.vecMulLinear

variable {A : Sq K r} {S : Set ℚ}

theorem Split.strict (h : Split A F W) (w : Monotone W) (hp : Normal (connection A) S P) (hs : Separate S) :
    Strict P F W := by
  let _ := Module.Finite.of_fg hp.finite
  apply BoundaryFlag.regular_split (inclusion P) F W w Subtype.val_injective
  intro i
  obtain ⟨U,hu,hj⟩ := h i
  let f := U.vecMulLinear.restrictScalars O
  have hm : P.map f ≤ P := hp.morphism hp hs (Nearby.punctured prime.ne_zero).1 rfl hu.commutes
  let g := (f.comp P.subtype).codRestrict P (fun x=>hm ⟨_,x.property,rfl⟩)
  exact ⟨g,U.vecMulLinear,fun _=>rfl,hj⟩

theorem Change.maps (p : Change) {U : Sq K r} {L M : Submodule K (Row K r)}
    (h : MapsTo U.vecMulLinear L M) :
    MapsTo (U.map p.field).vecMulLinear (p.space L) (p.space M) := by
  change p.space L ≤ (p.space M).comap (U.map p.field).vecMulLinear
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change BoundaryFlag.rows p.field.toRingHom r x ᵥ* U.map p.field.toRingHom ∈ p.space M
  rw [←rows_vec]
  exact BoundaryFlag.maps_row _ _ (h hx)

theorem Split.change (h : Split A F W) (p : Change) : Split (p.apply A) (p.space ∘ F) (p.space ∘ W) := by
  intro i
  obtain ⟨U,hu,hj,hq,hf⟩ := h i
  let V := U.map p.field
  have hp := p.maps (L:=⊤) (U:=U) (fun x _=>hj ⟨x,rfl⟩)
  rw [show p.space ⊤=⊤ from BoundaryFlag.extend_top _] at hp
  refine ⟨V,p.horizontal hu,fun _ ⟨x,he⟩=>he ▸ hp (mem_univ _),?_,fun j=>p.maps (hf j)⟩
  have hr : p.space (W i) ≤ (V.vecMulLinear-LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change BoundaryFlag.rows p.field.toRingHom r x ᵥ* U.map p.field.toRingHom - _ = 0
    rw [←rows_vec,show x ᵥ* U=x from hq x hx,LinearMap.id_apply,sub_self]
  exact fun _ hx=>sub_eq_zero.mp (hr hx)

theorem positive (h : Accessible A) (w : Monotone W)
    (ht : Nested F W ∨ Split A F W ∨ ∀i,W i=⊥ ∨ W i=⊤) : Covered A F W := by
  obtain ⟨k,hk,Q,hQ⟩ := h
  let p := power k hk
  have hm : Monotone (p.space (r:=r)) := BoundaryFlag.extends_le _
  refine ⟨k,hk,Q,hQ,?_⟩
  have hn (h : Nested F W) : Strict Q (p.space ∘ F) (p.space ∘ W) :=
    nested hQ.finite (hm.comp w) (fun i j=>(h i j).imp (fun h=>hm h) (fun h=>hm h))
  rcases ht with t|t|t
  · exact hn t
  · exact (t.change p).strict (hm.comp w) hQ zero_separate
  exact hn (by intro i j;rcases t i with h|h <;> simp [h])

end d5positive

/-!
## Freeness on unipotent covers of a given meromorphic connection
-/

section d5cert

open SharpPeriods.Lattice
open BoundaryFlag (act C1 Flags)
open scoped Classical CurveTest CurveTest.DiscGerm

structure Claims : Prop where
  germ : ∀ p:Change,(∀x,place.residue (p.ring x)=place.residue x ∧ inc (p.ring x)=p.field (inc x)) ∧
    (∀x,euler.op (p.field x)=p.speed*p.field (euler.op x)) ∧
    ∃(n:ℕ) (u:Oˣ) (v:O),0<n ∧ p.ring X=u*X^n ∧ inc v=p.speed ∧ place.residue v=n
  pulls : ∀{R:Type} [CommRing R] [Algebra ℂ R] {n r} (p:Change) (u:Fin n→R) (Y:Fin n→Sq R r) (f:R →ₐ[ℂ] K),
    BoundaryLattice.pull u Y (p.field.comp f)=p.apply (BoundaryLattice.pull u Y f)
  basis : ∀{r l} (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)), Flags F W →
    ∀ U:Sq K r,∀h:IsUnit U,Strict (domain U) F W ↔ C1 O (act (right U h) ∘ F) (act (right U h) ∘ W)
  comparison : ∀{r l} {A B:ℂ→Sq ℂ r} {a b} {E:Disc.LogSolution A a} {D:Disc.LogSolution B b}
    {S:Set ℚ} (L:Chart E S) (M:Chart D S) {U:Sq K r} (h:IsUnit U),
    Separate S → Horizontal L.coefficient M.coefficient U →
    ∀(F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)),Flags F W →
    (Strict L.lattice F W ↔ Strict M.lattice (act (right U h) ∘ F) (act (right U h) ∘ W))
  monodromy : ∀{r} {A:Sq K r} {c} {D:ℂ→Sq ℂ r} (G:Disc.LogSolution D c), Matches A D →
    BoundaryDisc.Controlled G → ∀ k (hk:0<k),(∃P,Nil ((power k hk).apply A) P) ↔ IsNilpotent (G.M^k-1)
  positive : ∀{r l} (A:Sq K r) (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)),
    Accessible A → Monotone W → (BoundaryFlag.Nested F W ∨ Split A F W ∨ ∀i,W i=⊥ ∨ W i=⊤) →
    Covered A F W
  refinement : ∀{r l} (A:Sq K r) (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)),
    Nearby.Regular (connection A) → Flags F W → Accessible A ∧ ∀p:Change,Accessible (p.apply A) ∧
      (Covered A F W ↔ Covered (p.apply A) (p.space ∘ F) (p.space ∘ W)) ∧
      ∀P,Nil (p.apply A) P → (Covered A F W ↔ Strict P (p.space ∘ F) (p.space ∘ W))

theorem verified : Claims where
  germ p := by
    obtain ⟨n,u,hn,he⟩ := p.monomial
    obtain ⟨v,hv,h⟩ := p.integral he
    exact ⟨fun x=>⟨p.origin x,p.square x⟩,p.chain,n,u,v,hn,he,hv,h⟩
  pulls p := p.pulls
  basis _ _ h _ hu := strict_iff hu h
  comparison L M _ h hs he _ _ := horizontal L M hs h he
  monodromy G hD h _ := iff_unipotent G hD h
  positive _ _ _ := BoundaryPull.positive
  refinement _ _ _ h t := ⟨accessible h,fun p=>⟨changed (accessible h) p,invariant (accessible h) t p,
    fun _=>analytic_test (accessible h) t⟩⟩

end d5cert

end
end SharpPeriods.BoundaryPull
