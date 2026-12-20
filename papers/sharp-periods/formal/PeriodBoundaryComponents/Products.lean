module

public import PeriodBoundaryComponents.Source

@[expose] public section

/-!
# Properness of the combined normalization map
-/

namespace SharpPeriods.BoundaryComponents

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Simultaneous motion of the individual normalized components
-/

section d51act

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable (A:ι→Motion.Action S ℂ)

abbrev Matches (x y:S):=∀i,(F i).Matches x y ((A i).e y)
abbrev act (y:S)(b:ι × ℂ):ι × ℂ:=(b.1,(A b.1).e y b.2)
abbrev rev (y:S)(b:ι × ℂ):ι × ℂ:=(b.1,((A b.1).e y).symm b.2)

theorem forward {a:X→S}{b:X→ι × ℂ}(ha:Continuous a)(hb:Continuous b):
    Continuous (fun z=>act A (a z) (b z)):=by
  have h:=continuous_fst.comp hb
  exact h.prodMk (BoundaryDisjoint.vary h (fun i=>(A i).apply ha (continuous_snd.comp hb)))

theorem reverse {a:X→S}{b:X→ι × ℂ}(ha:Continuous a)(hb:Continuous b):
    Continuous (fun z=>rev A (a z) (b z)):=by
  have h:=continuous_fst.comp hb
  exact h.prodMk (BoundaryDisjoint.vary h (fun i=>(A i).reverse.comp (ha.prodMk (continuous_snd.comp hb))))

def homeo (y:S):ι × ℂ ≃ₜ ι × ℂ where
  toFun:=act A y
  invFun:=rev A y
  left_inv z:=Prod.ext rfl (((A z.1).e y).symm_apply_apply _)
  right_inv z:=Prod.ext rfl (((A z.1).e y).apply_symm_apply _)
  continuous_toFun:=forward A continuous_const continuous_id
  continuous_invFun:=reverse A continuous_const continuous_id

def lift {x y:S}(h:Matches F A x y):domain F x≃ₜdomain F y:=
  (homeo A y).subtype fun b=>((F b.1).permitted (h b.1) b.2).symm

theorem carry {x y:S}(h:Matches F A x y)(l:Label m):lift F A h (dot F x l)=dot F y l:=
  Subtype.ext (Prod.ext rfl (h l.1 (.inl l.2)))

theorem label {x y:S}(h:Matches F A x y)(z:domain F x)(l:Label m):
    lift F A h z=dot F y l ↔ z=dot F x l:=by rw [←carry _ _ h,(lift F A h).injective.eq_iff]

omit [TopologicalSpace ι][DiscreteTopology ι] in
theorem action [Finite ι](x:S):∃a:ι→Motion.Action S ℂ,∀ᶠy in 𝓝 x,Matches F a x y:=by
  choose a ha using fun i=>(F i).action x
  exact ⟨a,Filter.eventually_all.mpr ha⟩

end d51act

/-!
## Local products for the pinched reducible family
-/

section d51frames

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable {B:Family S X}

structure Labeled (B:Family S X) extends Cover (bundle F) B.bundle where
  collision:S→Label m→Label m→Prop
  retained:S→Label m→Prop
  constant x : ∀ᶠy in 𝓝 x,collision y=collision x ∧ retained y=retained x
  same:∀x z w,f x z=f x w ↔ z=w ∨ ∃i j,z=dot F x i ∧ w=dot F x j ∧ collision x i j
  picks:∀x z,(f x z).val∈B.bundle.boundary x ↔ ∃i,z=dot F x i ∧ retained x i

def original:Labeled F (union F) where
  f _:=id
  proper:=isProperMap_id
  onto _:=surjective_id
  collision _ _ _:=False
  retained _ _:=True
  constant _:=.of_forall fun _=>⟨rfl,rfl⟩
  same _ _ _:=by simp
  picks x z:=by
    change z∈marked F x ↔ _
    rw [marks_eq]
    simp only [mem_range,and_true,eq_comm]

namespace Labeled
variable {F}(q:Labeled F B)[Finite ι]
theorem frames (x:S):∃U∈𝓝 x,Nonempty (q.toCover.Frame x U):=by
  obtain ⟨A,h⟩:=action F x
  let U:={y|Matches F A x y ∧ q.collision y=q.collision x ∧ q.retained y=q.retained x}
  refine ⟨U,h.and (q.constant x),⟨fun _ hy=>lift F A hy.1,?_,?_,?_,?_⟩⟩
  · exact forward A (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  · exact (reverse A (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  · intro y hy v w
    rw [q.same,q.same]
    simp only [hy.2.1,label,(lift F A hy.1).injective.eq_iff]
  intro y hy z
  rw [q.picks,q.picks]
  simp only [hy.2.2,label]
include q in
theorem trivializes:B.Trivializes:=BoundaryPinching.products B q.toCover q.frames
include q in
theorem stable:Local.Stable B:=Local.of_product q.trivializes
end Labeled

end d51frames

/-!
## Properness of the combined normalization map
-/

section d51merge

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable {B:Family S X}

variable (f:∀i,Hom (F i).bundle B.bundle)
abbrev merge:Hom (bundle F) B.bundle:=fun x z=>f z.val.1 x ⟨z.val.2,z.prop⟩

omit [TopologicalSpace ι][DiscreteTopology ι] in
theorem entered (x:S)(i:ι)(z:line F x i):merge F f x (put F x i z)=f i x z:=rfl

theorem proper [Finite ι](h:∀i,IsProperMap (total (f i))):IsProperMap (total (merge F f)):=by
  let u:=fun i=>total (j F i).f
  let v:=fun i=>total (p F i).f
  let t:Graph (bundle F)→ι:=fun z=>z.val.2.1
  have ht:Continuous t:=continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have he:total (merge F f)=fun z=>total (f (t z)) (v (t z) z):=by
    funext z
    rcases z with ⟨⟨x,i,z⟩,hz⟩
    change total (f i) ⟨(x,z),hz⟩=total (f i) (v i (u i ⟨(x,z),hz⟩))
    apply congrArg
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg Subtype.val (get_put F x i ⟨z,hz⟩).symm
  have c:Continuous (total (merge F f)):=by
    rw [he]
    exact BoundaryDisjoint.vary ht (fun i=>(h i).continuous.comp (get_total F i))
  apply BoundaryDisjoint.proper u (put_total F) _ _ c h
  rintro ⟨⟨x,i,z⟩,hz⟩
  exact ⟨i,⟨(x,z),hz⟩,rfl⟩

end d51merge

end
end SharpPeriods.BoundaryComponents
