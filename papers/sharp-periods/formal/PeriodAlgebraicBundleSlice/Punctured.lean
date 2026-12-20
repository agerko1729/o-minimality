module

public import PeriodCochains.Product
public import PeriodCochains.Mayer
public import PeriodAlgebraicBundleSlice.Representatives

@[expose] public section

/-! # A global primitive determines one and the same meromorphic row on both cuts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open CurveComparison
namespace Coboundary
variable {K : Type} [Field K] {n m : ℕ} {A : Complex K n} {B : Complex K m}
theorem detects (f : Map A B) (i : Injective f.h) (v : A.E) (hv : A.d v = 0)
    (hk : f.f v ∈ B.d.range) : v ∈ A.d.range := by
  let z : A.Z := ⟨v,hv⟩
  apply (A.exact z).mp
  apply i
  rw [f.cls,map_zero,B.exact]
  exact hk
theorem preserves (f : Map A B) {v : A.E} (hv : v ∈ A.d.range) : f.f v ∈ B.d.range := by
  obtain ⟨a,rfl⟩ := hv
  exact ⟨f.f a,(f.chain a)⟩
end Coboundary
variable {X : Sheet ℂ R (Option I)} (B : Family X) (E : Emb R)
    (C : Cut B.poles) (w : Fibration B) (k : FiberTheorem B)
    (b : B.vector) (z : (global E).E) (hz : (global E).d z = signal B E b)

def at' (a : ℂ) : (atFiber X (a := a)).Z := ⟨(center' E a).f z,by
  change (atFiber X (a := a)).d _ = 0
  rw [Map.chain,hz,center_signal]⟩

theorem matches' (u : Bool) {y} (h : Solves B.A (C.U u) (B.eval b) y)
    {a} (ha : a ∈ C.U u) :
    (atFiber X (a := a)).cls (at' B E b z hz a) = period B a (y a) ↔
      (res X E (C.U u) ha).f ((part E (C.U u)).f z - primitive B E (C.openU u) h) ∈
        (atFiber X (a := a)).d.range := by
  rw [map_sub,center_part,fiber_value]
  exact (atFiber X (a := a)).equality _ _

include w k in
theorem side_primitive (u : Bool) :
    ∃ (y : ℂ → Vector B.rank) (h : Solves B.A (C.U u) (B.eval b) y),
      (part E (C.U u)).f z - primitive B E (C.openU u) h ∈ (co X E (C.U u)).d.range ∧
      ∀ i, (atFiber X (a := C.sample i)).cls (at' B E b z hz (C.sample i)) = period B (C.sample i) (y (C.sample i)) := by
  have h0 := at_side C u 0
  obtain ⟨a,ha⟩ := (period_bijective B _ k (side C u h0)).2
    ((atFiber X (a := C.sample 0)).cls (at' B E b z hz (C.sample 0)))
  obtain ⟨y,h,hy⟩ := primitives C B.nilpotent.hol (B.rational b) u _ h0 a
  have he : (part E (C.U u)).f z - primitive B E (C.openU u) h ∈ (co X E (C.U u)).d.range := by
    apply Coboundary.detects (res X E _ h0) (res_bijective E _ h0 B (C.openU u) (side C u) w).1
    · rw [map_sub,Map.chain,hz,derivative,sub_self]
    exact (matches' B E C b z hz u h h0).mp (hy.symm ▸ ha.symm)
  exact ⟨y,h,he,fun i => (matches' B E C b z hz u h (at_side C u i)).mpr (Coboundary.preserves _ he)⟩

include w k hz in
theorem simultaneous : ∃ c, B.nabla c = b ∧ ∀ u,
    (part E (C.U u)).f (z - (total (X := X) E).f (horizontal B c)) ∈ (co X E (C.U u)).d.range := by
  obtain ⟨x,hx,ex,ax⟩ := side_primitive B E C w k b z hz true
  obtain ⟨y,hy,ey,ay⟩ := side_primitive B E C w k b z hz false
  have h i := (period_bijective B _ k (side C true (at_side C true i))).1 ((ax i).symm.trans (ay i))
  obtain ⟨t,ht,hs,tx,ty⟩ := descent C B.nilpotent (B.rational b) hx hy h
  obtain ⟨c,hc⟩ := B.realize _ ht
  refine ⟨c,B.integrate (B.congr_solves B.good (by exact isOpen_compl_iff.mpr B.poles.finite_toSet.isClosed)
    (fun _ _ => rfl) hc.symm hs),?_⟩
  rintro (_|_)
  · rw [map_sub,equals B E (C.openU false) hy ((hc.mono (side C false)).trans ty)]
    exact ey
  rw [map_sub,equals B E (C.openU true) hx ((hc.mono (side C true)).trans tx)]
  exact ex

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## Vanishing periods and the projection exact sequence -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open CurveComparison
variable {X : Sheet ℂ R (Option I)} (B : Family X) (E : Emb R)
    (C : Cut B.poles) (w : Fibration B) (k : FiberTheorem B)

theorem horizontal_center (v : B.vector) {a} (ha : a ∈ B.good) :
    (center' (X := X) E a).f ((total (X := X) E).f (horizontal B v)) = (valueAt B a (B.eval v a)).val := by
  let ho : IsOpen B.good := B.poles.finite_toSet.isClosed.isOpen_compl
  rw [← center_part E a ha,equals B E ho (B.solves v) (fun _ _ => rfl),fiber_value]

theorem projection (v : X.complex.cone.H) (a : ℂ) :
    (center' (X := X) E a).h ((total E).h v) = (fiberMap X a).h ((X.restrict a).h (X.complex.project v)) := by
  obtain ⟨z,rfl⟩ := X.complex.cone.onto v
  rw [X.complex.project_eq,Map.cls,Map.cls,Map.cls,Map.cls]
  exact congrArg _ (Subtype.ext (vertical_center E a z.val))

include E in
theorem specialization (v : B.vector) {a} (ha : a ∈ B.good) :
    (fiberMap X a).h ((X.restrict a).h (B.value v)) = period B a (B.eval v a) := by
  change (fiberMap X a).h ((X.restrict a).h (X.complex.cls (B.section' v))) = _
  rw [Map.cls,Map.cls]
  exact congrArg _ (Subtype.ext ((vertical_center E a (horizontal B v)).symm.trans (horizontal_center B E v ha)))

theorem inserted (v : B.vector) :
    (total E).h (X.complex.insert (B.value v)) = (global E).cls ⟨signal B E v,signal_closed B E v⟩ := by
  change (total E).h (X.complex.insert (X.complex.cls (B.section' v))) = _
  rw [X.complex.insert_eq,Map.cls]
  rfl

include B C w k in
theorem injective : Injective (total (X := X) E).h := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
  obtain ⟨v,hv⟩ := B.bijective.2 (X.complex.project z)
  have ev : v = 0 := by
    apply B.same
    intro a ha
    apply (period_bijective B a k ha).1
    rw [B.eval_zero,Pi.zero_apply,map_zero,← specialization B E v ha,hv,← projection E z a,hz,map_zero]
  have hp : z ∈ X.complex.insert.range := by
    rw [X.complex.middle,LinearMap.mem_ker,← hv,ev,map_zero]
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := B.bijective.2 x
  rw [inserted,(global E).exact] at hz
  obtain ⟨t,ht⟩ := hz
  obtain ⟨c,hc,_⟩ := simultaneous B E C w k b t ht
  rw [← LinearMap.mem_ker,← X.complex.left]
  exact ⟨B.value c,(B.connection c).trans (congrArg B.value hc)⟩

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## The two-cut Mayer–Vietoris calculation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open CurveComparison
variable {X : Sheet ℂ R (Option I)} (B : Family X) (E : Emb R)
    (C : Cut B.poles) (w : Fibration B) (k : FiberTheorem B)
abbrev overlap := C.U true ∩ C.U false
omit [Fintype I] in
theorem each (u : Bool) : above X (overlap B C) ⊆ above X (C.U u) := by
  cases u
  · exact fun _ h => h.2
  exact fun _ h => h.1
abbrev restrict (u) := cut E (each B C u)
abbrev sides (u) := co X E (C.U u)
abbrev common := co X E (overlap B C)
abbrev difference (v : (sides B E C true).E) (w : (sides B E C false).E) :=
  (restrict B E C true).f v - (restrict B E C false).f w

omit [Fintype I] in
theorem closed {z} {v t} (hv : (sides B E C true).d v = (part E (C.U true)).f z)
    (ht : (sides B E C false).d t = (part E (C.U false)).f z) :
    (common B E C).d (difference B E C v t) = 0 := by
  rw [difference,map_sub,Map.chain,Map.chain,hv,ht]
  exact sub_self _

abbrev read (i) := res X E (overlap B C) (C.sample_mem i)

omit [Fintype I] in
theorem at_side' (u) (v : (sides B E C u).E) (i) :
    (read B E C i).f ((restrict B E C u).f v) = (res X E (C.U u) (at_side C u i)).f v := rfl

omit [Fintype I] in
include w in
theorem detect (z : (common B E C).E) (hz : (common B E C).d z = 0)
    (eq : ∀ i, (read B E C i).f z ∈ (atFiber X (a := C.sample i)).d.range) :
    z ∈ (common B E C).d.range := by
  have h i : above X (C.W i) ⊆ above X (overlap B C) := preimage_mono (C.both i)
  have hi i : (cut E (h i)).f z ∈ (co X E (C.W i)).d.range := by
    have t := res_bijective E _ (C.in_strip i) B (C.openW i)
      (fun _ hx => side C true (C.both i hx).1) w
    exact Coboundary.detects _ t.1 _ ((cut E (h i)).cycle _ hz) (eq i)
  choose v hv using hi
  let g := Cochains.gather (frame E).map h
  have b : Bijective g.f := by
    apply Cochains.gather_bijective
    · exact fun i => (open' X _ (C.openW i)).preimage continuous_subtype_val
    · intro t ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp (C.inter ▸ (show base X t ∈ C.U true ∩ C.U false from ht))
      exact mem_iUnion.mpr ⟨i,hi⟩
    exact fun i j hn => disjoint_left.mpr fun _ hi hj => hn (C.disjoint hi hj)
  exact Coboundary.detects g (g.bijective b).1 _ hz ⟨v,funext hv⟩

omit [Fintype I] in
theorem glue {z} (hz : (global E).d z = 0) {v t}
    (hv : (sides B E C true).d v = (part E (C.U true)).f z)
    (ht : (sides B E C false).d t = (part E (C.U false)).f z)
    (hd : difference B E C v t ∈ (common B E C).d.range) : z ∈ (global E).d.range := by
  let g := Cochains.mayer (frame E).map (each B C true) (each B C false) (subset_univ _) (subset_univ _)
  have h : Bijective g.h := by
    apply Cochains.mayer_bijective
    · exact fun _ hx => hx
    · intro x _
      change base X x ∈ C.U true ∪ C.U false
      rw [C.union]
      exact isGood B x
    · exact (open' X _ (C.openU true)).preimage continuous_subtype_val
    exact (open' X _ (C.openU false)).preimage continuous_subtype_val
  apply Coboundary.detects g h.1 z hz
  obtain ⟨e,he⟩ := hd
  exact ⟨((v,t),e),Prod.ext (Prod.ext hv ht) (sub_eq_zero.mpr he.symm)⟩

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## Realizing all periods of a fiberwise trivial cohomology class -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open CurveComparison
variable {X : Sheet ℂ R (Option I)} (B : Family X) (E : Emb R)
    (C : Cut B.poles) (w : Fibration B) (k : FiberTheorem B)
variable (z : (global E).E) (hz : (global E).d z = 0)
include C w k hz in
theorem kernel (h : ∀ u, (part E (C.U u)).f z ∈ (sides B E C u).d.range) :
    ∃ b : B.vector, z - signal B E b ∈ (global E).d.range := by
  obtain ⟨v,hv⟩ := h true
  obtain ⟨t,ht⟩ := h false
  let p : (common B E C).Z := ⟨difference B E C v t,closed B E C hv ht⟩
  have aux i := (period_bijective B _ k (side C true (at_side C true i))).2
    ((read B E C i).h ((common B E C).cls p))
  choose a ha using aux
  obtain ⟨q,x,y,hq,hx,hy,hxy⟩ := periods C B.nilpotent.hol a
  obtain ⟨b,hb⟩ := B.realize _ hq
  have ex := B.congr_solves _ (C.openU true) (hb.symm.mono (side C true)) (fun _ _ => rfl) hx
  have ey := B.congr_solves _ (C.openU false) (hb.symm.mono (side C false)) (fun _ _ => rfl) hy
  let v' := primitive B E (C.openU true) ex
  let t' := primitive B E (C.openU false) ey
  have ev : (sides B E C true).d (v-v') = (part E (C.U true)).f (z - signal B E b) := by
    rw [map_sub,hv,derivative,map_sub]
  have et : (sides B E C false).d (t-t') = (part E (C.U false)).f (z - signal B E b) := by
    rw [map_sub,ht,derivative,map_sub]
  refine ⟨b,glue B E C (by rw [map_sub,hz,signal_closed,sub_zero]) ev et ?_⟩
  refine detect B E C w _ (closed B E C ev et) fun i => ?_
  have eq : (read B E C i).f (difference B E C (v-v') (t-t')) =
      (read B E C i).f p.val - (valueAt B (C.sample i) (a i)).val := by
    change _ = (read B E C i).f (difference B E C v t) - _
    have hx' := (at_side' B E C true v' i).trans (fiber_value B E _ ex _ (at_side C true i))
    have hy' := (at_side' B E C false t' i).trans (fiber_value B E _ ey _ (at_side C false i))
    simp only [difference,map_sub,hx',hy',← hxy,Submodule.coe_sub]
    abel
  rw [eq]
  exact ((atFiber X (a := C.sample i)).equality ((read B E C i).z p) _).mp
    (((read B E C i).cls p).symm.trans (ha i).symm)

include B C w k in
theorem surjective : Surjective (total (X := X) E).h := by
  intro x
  obtain ⟨p,rfl⟩ := (global E).onto x
  obtain ⟨c,hc,he⟩ := simultaneous B E C w k 0 p.val (p.property.trans (signal_zero B E).symm)
  let q : X.complex.cone.Z := ⟨horizontal B c,by
    change X.complex.cone.d _ = _
    rw [horizontal_d,hc,vertical_zero]
    rfl⟩
  let t := p - (total E).z q
  obtain ⟨b,hb⟩ := kernel B E C w k t.val t.property he
  refine ⟨X.complex.insert (B.value b) + X.complex.cone.cls q,?_⟩
  rw [map_add,inserted,Map.cls,← eq_sub_iff_add_eq,← map_sub]
  exact ((global E).equality t ⟨signal B E b,signal_closed B E b⟩).mpr hb |>.symm

include B w k in
theorem punctured : Compared E X := by
  obtain ⟨c⟩ := rays B.poles
  exact (joined_iff E X).mp ⟨injective B E c w k,surjective B E c w k⟩

end SharpPeriods.AlgebraicBundleSlice
