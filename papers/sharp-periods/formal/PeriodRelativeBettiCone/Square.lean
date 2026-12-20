module

public import PeriodRelativeBettiCone.Cone

@[expose] public section

/-!
# Comparison of mapping cones
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

variable {C D E F : Complex}

@[simp] theorem Map.neg (f : Map C D) (x : C.V) : f (-x) = -f x := f.toLinear.map_neg _

namespace Square

variable {f : Map C D} {g : Map E F} (S : Square f g)
  (ha : S.a.Quasi) (hb : S.b.Quasi) {k : ℤ}

include ha hb

theorem inj {x : f.cone.V} (hx : x ∈ f.cone.cycles k) (h : S.map x ∈ g.cone.bounds k) :
    x ∈ f.cone.bounds k := by
  obtain ⟨⟨t,u⟩,⟨ht,hu⟩,he⟩ := h
  have ht' : F.d t + g u = S.b x.1 := congrArg Prod.fst he
  have hu' : -E.d u = S.a x.2 := congrArg Prod.snd he
  change u ∈ E.grade (k+1-1) at hu
  rw [show k+1-1 = k-1+1 by omega] at hu
  obtain ⟨v,hv,hv',hv''⟩ := ha.lift ((C.cycles _).neg_mem (Map.cone_snd hx)) hu (by rw [Map.neg,← hu',neg_neg])
  rw [sub_add_cancel] at hv hv''
  have hz : x.1 - f v ∈ D.cycles k := ⟨(D.grade _).sub_mem hx.1.1 (f.graded hv),by
    change D.d _ = 0
    rw [map_sub,f.commutes,hv',Map.neg,Map.cone_fst hx,sub_self]⟩
  have hg : S.b (x.1 - f v) ∈ F.bounds k := by
    rw [Map.sub,S.law,← ht',add_sub_assoc,← Map.sub]
    exact (F.bounds k).add_mem ⟨_,ht,rfl⟩ (g.bound hv'')
  obtain ⟨w,hw,hw'⟩ := (hb k).inj hz hg
  exact ⟨(w,v),⟨hw,by simpa using hv⟩,Prod.ext (eq_sub_iff_add_eq.mp hw') (neg_eq_iff_eq_neg.mpr hv')⟩

theorem surj {y : g.cone.V} (hy : y ∈ g.cone.cycles k) :
    ∃ x ∈ f.cone.cycles k, y - S.map x ∈ g.cone.bounds k := by
  obtain ⟨v,hv,u,hu,he⟩ := (ha _).surj (Map.cone_snd hy)
  rw [sub_add_cancel] at hu
  have hu' : y.1 + g u ∈ F.grade (k-1+1) := by
    rw [sub_add_cancel]
    exact (F.grade _).add_mem hy.1.1 (g.graded hu)
  have hq : F.d (y.1 + g u) = S.b (-f v) := by
    rw [map_add,Map.cone_fst hy,g.commutes,he,Map.sub,Map.neg,S.law]
    abel
  obtain ⟨w,hw,hh,ht⟩ := hb.lift ((D.cycles _).neg_mem (f.cycle hv)) hu' hq
  rw [sub_add_cancel] at hw ht
  obtain ⟨t,ht,hd⟩ := ht
  refine ⟨(w,v),Map.cone_cycle hw hv hh,(t,-u),⟨ht,by simpa using (E.grade k).neg_mem hu⟩,?_⟩
  change (F.d t + g (-u),-E.d (-u)) = (y.1-S.b w,y.2-S.a v)
  rw [Map.neg,map_neg,neg_neg,he,hd]
  congr 1
  abel

theorem quasi : S.map.Quasi := fun _ => ⟨S.inj ha hb,S.surj ha hb⟩

end Square

end SharpPeriods.Hyperdescent
