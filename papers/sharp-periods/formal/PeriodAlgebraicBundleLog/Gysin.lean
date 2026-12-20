module

public import PeriodAlgebraicBundleLog.Reduction

@[expose] public section

/-! # Logarithmic representatives of cohomology with support -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleForms
namespace Puncture
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} {a : K} (P : Puncture X Y a)
abbrev relative := P.map.cone
abbrev atFiber := (X.restrict a).f
def Matches (v : (fiber X a).H) (w : P.relative.H) :=
  ∃ (c : Alt.Space I R) (x : (fiber X a).Z) (z : P.relative.Z),
    atFiber (X := X) (a := a) c = x.val ∧ P.log c = z.val.2 ∧ (fiber X a).cls x = v ∧ P.relative.cls z = w

variable [CharZero K]
theorem extends_iff (v : Alt.Space I R) : P.log v ∈ P.map.f.range ↔ (X.restrict a).f v = 0 := by
  constructor
  · rintro ⟨⟨b,c⟩,h⟩
    change Alt.Space I R at c
    have e : P.r c = P.pole 1 v := congrArg Prod.snd h
    have eq : X.param a • c = v := P.pole_injective 1 ((P.step 0 _).trans ((P.smooth _).trans e))
    exact (X.exact a).le ⟨c,(X.times_apply a _).trans eq⟩
  intro h
  obtain ⟨c,hc⟩ := (X.exact a).ge h
  change Alt.Space I R at c
  rw [X.times_apply] at hc
  rw [← hc,P.cancel_log]
  exact ⟨_,rfl⟩

theorem regular_iff (v : Alt.Space I R) :
    (whole Y).d (P.log v) ∈ P.map.f.range ↔ (X.restrict a).f v ∈ (fiber X a).Z := by
  rw [d_log,Submodule.neg_mem_iff,extends_iff,LinearMap.mem_ker]
  have e : (fiber X a).d ((X.restrict a).f v) = (X.restrict a).f (Forms.d X.frame v) := (X.restrict a).chain v
  rw [e]

theorem lift_log (c : Alt.Space I R) (h : (X.restrict a).f c ∈ (fiber X a).Z) :
    ∃ z : P.relative.Z, z.val.2 = P.log c := by
  obtain ⟨u,hu⟩ := (P.regular_iff _).mpr h
  have e : (whole X).d u = 0 := P.mono (by rw [← P.map.chain,hu,(whole Y).square,map_zero])
  exact ⟨⟨_,P.map.lift ⟨u,e⟩ _ hu⟩,rfl⟩

theorem every (v : (fiber X a).H) : ∃ w, P.Matches v w := by
  obtain ⟨u,rfl⟩ := (fiber X a).onto v
  obtain ⟨x,hx⟩ := X.restrict_surj a u.val
  obtain ⟨z,hz⟩ := P.lift_log x (hx.symm ▸ u.property)
  exact ⟨_,x,u,z,hx,hz.symm,rfl,rfl⟩

theorem equal (z w : P.relative.Z) (b : (whole X).E) (c : (whole Y).E)
    (h : z.val.2 - w.val.2 = P.map.f b + (whole Y).d c) : P.relative.cls z = P.relative.cls w := by
  apply (P.relative.equality _ _).mpr
  refine ⟨(b,-c),Prod.ext ?_ ?_⟩
  · change (whole X).d b = z.val.1 - w.val.1
    apply P.mono
    rw [← P.map.chain,map_sub,P.map.balance,P.map.balance,← map_sub,h,map_add,(whole Y).square,add_zero]
  change P.map.f b-(whole Y).d (-c) = z.val.2-w.val.2
  rw [map_neg,sub_neg_eq_add,h]

theorem all [Finite I] (w : P.relative.H) : ∃ v, P.Matches v w := by
  obtain ⟨u,rfl⟩ := P.relative.onto w
  have e := P.map.balance u
  have h : P.Mild ((whole Y).d u.val.2) := by
    rw [← e]
    let c : Alt.Space I R := u.val.1.2
    exact ⟨X.param a • c,((P.step 0 _).trans (P.smooth _)).symm⟩
  obtain ⟨b,t,y,he⟩ := P.normalize _ h
  have hr : (whole Y).d (P.log t) ∈ P.map.f.range := by
    rw [he,map_add,map_add,(whole Y).square,add_zero,P.map.chain] at e
    exact ⟨u.val.1-(whole X).d b,by rw [map_sub,e,add_sub_cancel_left]⟩
  let x : (fiber X a).Z := ⟨_,(P.regular_iff _).mp hr⟩
  obtain ⟨z,hz⟩ := P.lift_log t x.property
  exact ⟨_,t,x,z,rfl,hz.symm,rfl,(P.equal u z b y (by rw [he,hz]; abel)).symm⟩
end Puncture

end SharpPeriods.AlgebraicBundleLog


end

/-! ## Exactness is detected by the residue on the fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleForms
namespace Puncture
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} {a : K} (P : Puncture X Y a)
variable [CharZero K] {v : (fiber X a).H} {w : P.relative.H}

theorem exact (h : P.Matches 0 w) : w = 0 := by
  obtain ⟨c,x,z,hx,hz,h,rfl⟩ := h
  obtain ⟨b,hb⟩ := ((fiber X a).exact x).mp h
  obtain ⟨u,rfl⟩ := X.restrict_surj a b
  change Alt.Space I R at u
  let t := c - (Forms.d X.frame) u
  have hu : (X.restrict a).f t = 0 := by
    change (X.restrict a).f ((show X.complex.E from c) - X.complex.d u) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((hx.trans hb.symm).trans ((X.restrict a).chain u))
  obtain ⟨s,hs⟩ := (P.extends_iff _).mpr hu
  rw [← map_zero P.relative.cls]
  apply P.equal _ _ s (-P.log u)
  change z.val.2 - 0 = _
  rw [← hz,map_neg,P.d_log,neg_neg,hs,sub_zero]
  unfold t
  rw [map_sub,sub_add_cancel]

theorem detects [Finite I] (h : P.Matches v 0) : v = 0 := by
  obtain ⟨c,x,z,hx,hz,rfl,h⟩ := h
  obtain ⟨⟨s,b⟩,hb⟩ := (P.relative.exact z).mp h
  have ht : P.map.f s - (whole Y).d b = P.log c := (congrArg Prod.snd hb).trans hz.symm
  have hd : P.Mild ((whole Y).d b) := by
    let u : Alt.Space I R := s.2
    refine ⟨X.param a • u - c,?_⟩
    have e : (whole Y).d b = P.map.f s - P.log c := by rw [← ht,sub_sub_cancel]
    rw [map_sub,P.step 0,P.smooth,e]
    rfl
  obtain ⟨s',c',v,e⟩ := P.normalize _ hd
  rw [e,map_add,map_add,(whole Y).square,add_zero,P.map.chain,P.d_log] at ht
  have h' : P.log (c - Forms.d X.frame c') ∈ P.map.f.range := by
    refine ⟨s-(whole X).d s',?_⟩
    rw [map_sub,map_sub,← ht]; abel
  have ha := (P.extends_iff _).mp h'
  change (X.restrict a).f ((show X.complex.E from c) - X.complex.d c') = 0 at ha
  rw [map_sub,sub_eq_zero] at ha
  exact ((fiber X a).exact x).mpr ⟨_,((X.restrict a).chain c').trans (ha.symm.trans hx)⟩

end Puncture

end SharpPeriods.AlgebraicBundleLog


end

/-! ## The cohomological Gysin isomorphism for a coordinate fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleForms
namespace Puncture
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} {a : K} (P : Puncture X Y a)
variable {v v' : (fiber X a).H} {w w' : P.relative.H}

theorem add (h : P.Matches v w) (k : P.Matches v' w') : P.Matches (v+v') (w+w') := by
  obtain ⟨c,x,z,hx,hz,rfl,rfl⟩ := h
  obtain ⟨d,y,u,hy,hu,rfl,rfl⟩ := k
  refine ⟨c+d,x+y,z+u,?_,?_,map_add _ _ _,map_add _ _ _⟩
  · exact (map_add (X.restrict a).f _ _).trans (congrArg₂ (· + ·) hx hy)
  rw [map_add,hz,hu]; rfl

theorem smul (b : K) (h : P.Matches v w) : P.Matches (b • v) (b • w) := by
  obtain ⟨c,x,z,hx,hz,rfl,rfl⟩ := h
  refine ⟨b • c,b • x,b • z,?_,?_,map_smul _ _ _,map_smul _ _ _⟩
  · exact (map_smul (X.restrict a).f _ _).trans (congrArg (b • ·) hx)
  rw [map_smul,hz]; rfl

theorem sub (h : P.Matches v w) (k : P.Matches v' w') : P.Matches (v-v') (w-w') := by
  simpa only [neg_one_smul,sub_eq_add_neg] using P.add h (P.smul (-1) k)

variable [CharZero K]
theorem unique (h : P.Matches v w) (k : P.Matches v w') : w = w' := by
  apply sub_eq_zero.mp
  apply P.exact
  simpa only [sub_self] using P.sub h k

def gysin : (fiber X a).H →ₗ[K] P.relative.H where
  toFun v := (P.every v).choose
  map_add' x y := P.unique (P.every _).choose_spec (P.add (P.every x).choose_spec (P.every y).choose_spec)
  map_smul' b x := P.unique (P.every _).choose_spec (P.smul b (P.every x).choose_spec)

theorem match_gysin (v) : P.Matches v (P.gysin v) := (P.every v).choose_spec

theorem gysin_eq (h : P.Matches v w) : P.gysin v = w := P.unique (P.match_gysin _) h

variable [Finite I]
theorem bijective : Bijective P.gysin := by
  refine ⟨LinearMap.ker_eq_bot.mp (bot_unique fun v hv => ?_),fun w => ?_⟩
  · exact P.detects ((LinearMap.mem_ker.mp hv) ▸ P.match_gysin v)
  obtain ⟨v,hv⟩ := P.all w
  exact ⟨v,P.gysin_eq hv⟩

def iso := LinearEquiv.ofBijective P.gysin P.bijective
end Puncture

end SharpPeriods.AlgebraicBundleLog
