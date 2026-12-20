module

public import PeriodAlgebraicBundleLine.Projection

@[expose] public section

/-! # Products and relative cones of complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {K : Type} [Field K] {k l m n : ℕ}
namespace Map

def identity (C : Complex K n) : Map C C := ⟨.id,fun _ => rfl⟩
variable (C : Complex K n) (D : Complex K m) (E : Complex K l)

abbrev product : Complex K 0 :=
  unmarked (C.d.prodMap D.d) (fun v => Prod.ext (C.square v.1) (D.square v.2))

def first : Map (product C D) C := ⟨LinearMap.fst _ _ _,fun _ => rfl⟩
def second : Map (product C D) D := ⟨LinearMap.snd _ _ _,fun _ => rfl⟩
def both : (product C D).H →ₗ[K] C.H × D.H := ((first C D).h).prod ((second C D).h)
theorem both_bijective : Bijective (both C D) := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro v h
    obtain ⟨z,rfl⟩ := (product C D).onto v
    obtain ⟨x,hx⟩ := (C.exact ((first C D).z z)).mp (congrArg Prod.fst h)
    obtain ⟨y,hy⟩ := (D.exact ((second C D).z z)).mp (congrArg Prod.snd h)
    exact ((product C D).exact z).mpr ⟨(x,y),Prod.ext hx hy⟩
  rintro ⟨x,y⟩
  obtain ⟨v,rfl⟩ := C.onto x
  obtain ⟨w,rfl⟩ := D.onto y
  exact ⟨(product C D).cls ⟨(v.val,w.val),Prod.ext v.property w.property⟩,rfl⟩

variable {C D E} (p : Map C D)
def diff : Module.End K (C.E × D.E) :=
  (C.d.comp (LinearMap.fst _ _ _)).prod (p.f.comp (LinearMap.fst _ _ _) - D.d.comp (LinearMap.snd _ _ _))
theorem diff_apply (v) : p.diff v = (C.d v.1,p.f v.1-D.d v.2) := rfl
abbrev cone : Complex K 0 := unmarked p.diff (by
  intro v
  rw [diff_apply,diff_apply,C.square,map_sub,p.chain,D.square,sub_zero,sub_self]; rfl)

def proj : Map p.cone C := ⟨LinearMap.fst _ _ _,fun _ => rfl⟩
abbrev project := p.proj.h
abbrev inr : D.E →ₗ[K] p.cone.E := LinearMap.inr _ _ _
theorem closed (v) (h : v ∈ D.Z) : p.inr v ∈ p.cone.Z := by
  change (C.d 0, p.f 0 - D.d v) = 0
  rw [map_zero,map_zero,show D.d v = 0 from h,sub_self]; rfl

theorem boundary (v) : p.inr (D.d v) ∈ p.cone.d.range := by
  refine ⟨(0,-v),?_⟩
  change (C.d 0, p.f 0 - D.d (-v)) = (0,D.d v)
  rw [map_zero,map_zero,map_neg,zero_sub,neg_neg]

def insert := D.map p.cone p.inr p.closed p.boundary
theorem project_eq (v : p.cone.Z) : p.project (p.cone.cls v) = C.cls (p.proj.z v) := rfl
theorem insert_eq (v : D.Z) : p.insert (D.cls v) = p.cone.cls ⟨(0,v.val),p.closed v v.property⟩ := rfl

def pair (q : Map C E) : Map C (product D E) :=
  ⟨p.f.prod q.f,fun v => Prod.ext (p.chain v) (q.chain v)⟩
def difference (q : Map E D) : Map (product C E) D where
  f := p.f.comp (first C E).f - q.f.comp (second C E).f
  chain v := by
    change D.d (p.f v.1-q.f v.2) = _
    rw [map_sub,p.chain,q.chain]; rfl

def include' (q : Map E C) (h : ∀ v, p.f (q.f v) = 0) : Map E p.cone where
  f := q.f.prod 0
  chain v := by
    change (C.d (q.f v),p.f (q.f v)-D.d 0) = (q.f (E.d v),0)
    rw [q.chain,h,map_zero,sub_zero]

theorem lift (x : C.Z) (y : D.E) (h : p.f x.val = D.d y) : (x.val,y) ∈ p.cone.Z := by
  change (C.d x.val, p.f x.val - D.d y) = 0
  rw [show C.d x.val = 0 from x.property,h,sub_self]; rfl

theorem balance (v : p.cone.Z) : p.f v.val.1 = D.d v.val.2 := sub_eq_zero.mp (congrArg Prod.snd v.property)

theorem range_project : p.project.range = (p.h).ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := p.cone.onto v
    rw [LinearMap.mem_ker,p.project_eq,cls,D.exact]
    exact ⟨x.val.2,(p.balance x).symm⟩
  intro v hv
  obtain ⟨x,rfl⟩ := C.onto v
  rw [LinearMap.mem_ker,cls,D.exact] at hv
  obtain ⟨y,hy⟩ := hv
  let z : p.cone.Z := ⟨_,p.lift x y hy.symm⟩
  exact ⟨p.cone.cls z,p.project_eq z⟩

theorem ker_insert : p.insert.ker = (p.h).range := by
  symm
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := C.onto v
    rw [LinearMap.mem_ker,cls,p.insert_eq,p.cone.exact]
    refine ⟨(x.val,0),?_⟩
    change (C.d x.val,p.f x.val - D.d 0) = (0,p.f x.val)
    rw [show C.d x.val = 0 from x.property,map_zero,sub_zero]
  intro v hv
  obtain ⟨x,rfl⟩ := D.onto v
  rw [LinearMap.mem_ker,p.insert_eq,p.cone.exact] at hv
  obtain ⟨⟨a,b⟩,e⟩ := hv
  have ha : a ∈ C.Z := congrArg Prod.fst e
  have hb : p.f a - D.d b = x.val := congrArg Prod.snd e
  refine ⟨C.cls ⟨a,ha⟩,?_⟩
  rw [cls,D.equality]
  exact ⟨b,by change D.d b = p.f a - x.val; rw [← hb,sub_sub_cancel]⟩

theorem ker_project : p.project.ker = p.insert.range := by
  symm
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := D.onto v
    rw [LinearMap.mem_ker,p.insert_eq,p.project_eq]
    exact map_zero _
  intro v hv
  obtain ⟨x,rfl⟩ := p.cone.onto v
  rw [LinearMap.mem_ker,p.project_eq,C.exact] at hv
  obtain ⟨t,ht⟩ := hv
  change C.d t = x.val.1 at ht
  let w := x.val.2 - p.f t
  have hw : w ∈ D.Z := by
    change D.d (x.val.2 - p.f t) = 0
    rw [map_sub,p.chain,ht,p.balance,sub_self]
  refine ⟨D.cls ⟨w,hw⟩,?_⟩
  symm
  rw [insert_eq,p.cone.equality]
  refine ⟨(t,0),?_⟩
  change (C.d t,p.f t - D.d 0) = (x.val.1-0,x.val.2-w)
  simp only [w,ht,map_zero,sub_zero,sub_sub_cancel]

end Map

end SharpPeriods.AlgebraicBundleLine
