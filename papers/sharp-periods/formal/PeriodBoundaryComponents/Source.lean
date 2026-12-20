module

public import PeriodBoundaryDisjoint.Theorem

@[expose] public section

/-!
# Component restriction and retraction respecting the moving marks
-/

namespace SharpPeriods.BoundaryComponents

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Disjoint punctured lines and their moving sections
-/

section d51base

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

abbrev bundle:Bundle S (ι × ℂ) where
  locus x:={z|z.2∈(F z.1).bundle.locus x}
  boundary x:={z|z.2∈(F z.1).bundle.boundary x}

abbrev domain (x:S):=(bundle F).space x
abbrev marked (x:S):Set (domain F x):={z|z.val∈(bundle F).boundary x}
abbrev line (x:S)(i:ι):=(F i).bundle.space x
abbrev marks (x:S)(i:ι):Set (line F x i):={z|z.val∈(F i).bundle.boundary x}
abbrev put (x:S)(i:ι)(z:line F x i):domain F x:=⟨(i,z.val),z.2⟩
abbrev Label (m:ι→ℕ):=Σi,Fin (m i+1)
abbrev dot (x:S)(l:Label m):domain F x:=put F x l.1 (((F l.1).distinct x).mark l.2)

theorem marks_eq (x:S):marked F x=range (dot F x):=by
  ext ⟨⟨i,z⟩,hz⟩
  constructor
  · rintro ⟨j,e⟩
    exact ⟨⟨i,j⟩,Subtype.ext (Prod.ext rfl e.symm)⟩
  rintro ⟨⟨b,j⟩,e⟩
  have a:b=i:=congrArg (fun u=>u.val.1) e
  subst b
  exact ⟨j,(congrArg (fun u=>u.val.2) e).symm⟩

def get (x:S)(i:ι)(z:domain F x):line F x i:=
  if h:z.val.1=i then ⟨z.val.2,h ▸ z.prop⟩ else ((F i).distinct x).mark 0

theorem get_eq (x:S)(i:ι)(z:domain F x):
    (get F x i z).val=if z.val.1=i then z.val.2 else (F i).b x 0:=by
  unfold get
  split_ifs <;> rfl
theorem get_put (x:S)(i:ι)(z:line F x i):get F x i (put F x i z)=z:=by
  apply Subtype.ext
  rw [get_eq,ite_eq_left rfl]
theorem put_get (x:S)(z:domain F x):put F x z.val.1 (get F x z.val.1 z)=z:=by
  refine Subtype.ext (Prod.ext rfl ?_)
  exact (get_eq _ _ _ _).trans (ite_eq_left rfl)
theorem off (x:S)(i:ι)(z:domain F x)(h:z.val.1≠i):get F x i z∈marks F x i:=
  ⟨0,(get_eq _ _ _ _).trans (ite_eq_right h)⟩

end d51base

/-!
## Component restriction and retraction respecting the moving marks
-/

section d51cont

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

abbrev union:Family S (ι × ℂ) where
  bundle:=bundle F
  pair:=(bundle F).fiber
  iso _:=Iso.refl _

omit [DiscreteTopology ι] in
theorem put_total (i:ι):Continuous (total (A:=(F i).bundle) (B:=bundle F) (fun x=>put F x i)):=by
  have h:Continuous (fun z:Graph (F i).bundle=>(z.val.1,i,z.val.2)):=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
  exact h.subtype_mk _

theorem get_total (i:ι):Continuous (total (A:=bundle F) (B:=(F i).bundle) (fun x=>get F x i)):=by
  let X:=Graph (bundle F)
  have a:Continuous (fun z:X=>z.val.1):=continuous_fst.comp continuous_subtype_val
  have b:Continuous (fun z:X=>z.val.2):=continuous_snd.comp continuous_subtype_val
  let f:=fun j (z:X)=>if j=i then z.val.2.2 else (F i).b z.val.1 0
  have c (j):Continuous (f j):=by
    unfold f
    split_ifs
    · exact continuous_snd.comp b
    exact ((F i).marks _).comp a
  have d:Continuous (fun z:X=>(get F z.val.1 i ⟨z.val.2,z.2⟩).val):=by
    simp_rw [get_eq]
    exact BoundaryDisjoint.vary (continuous_fst.comp b) c
  exact (a.prodMk d).subtype_mk _

def j (i:ι):Arrow (F i).space (union F) where
  f x:=put F x i
  continuous_total:=put_total F i
  maps _ _ h:=h
def p (i:ι):Arrow (union F) (F i).space where
  f x:=get F x i
  continuous_total:=get_total F i
  maps x z h:=by
    by_cases e:z.val.1=i
    · subst i
      have he:put F x z.val.1 (get F x z.val.1 z)∈marked F x:=by rw [put_get]; exact h
      exact he
    exact off _ _ _ _ e

def pieces (x:S):BoundaryDisjoint.Pieces (marked F x) (marks F x) where
  tag:=⟨_,continuous_fst.comp continuous_subtype_val⟩
  incl i:=(j F i).continuous x
  proj i:=(p F i).continuous x
  label _ _:=rfl
  right:=put_get F x
  left:=get_put F x
  marks _ _:=Iff.rfl
  off:=off F x

theorem injects (x:S)(i:ι):(j F i).pair x=(pieces F x).j i:=by ext <;> rfl
theorem retracts (x:S)(i:ι):(p F i).pair x=(pieces F x).d i:=by ext <;> rfl

theorem deforms [Finite ι](x:S):Hyperdescent.Deforms (marked F x):=by
  apply (pieces F x).deforms
  intro i
  refine BoundaryPinching.deforms ((F i).distinct x) ((finite_range ((F i).distinct x).mark).subset ?_)
  rintro z ⟨a,ha⟩
  exact ⟨a,Subtype.ext ha.symm⟩

end d51cont

end
end SharpPeriods.BoundaryComponents
