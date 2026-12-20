module

public import PeriodBoundaryPinching.Maps

@[expose] public section

/-!
# The local product downstairs and joint continuity in both directions
-/

namespace SharpPeriods.BoundaryPinching

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Descending a trivialization across a proper quotient
-/

section d32homeo

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
variable {A:Bundle S X}{B:Bundle S Y}

theorem descend {p:S→X}{q:Z→Y}(hp:IsQuotientMap p)(hq:IsQuotientMap q)
    (s:S≃ₜZ)(h:∀i j,p i=p j ↔ q (s i)=q (s j)) :
    ∃t:X≃ₜY,∀x,t (p x)=q (s x) := by
  choose r hr using hp.surjective
  let f:=fun x=>q (s (r x))
  have eqn (x):f (p x)=q (s x):=(h _ _).mp (hr _)
  have b:Bijective f:=by
    refine ⟨fun x y e=>(hr x).symm.trans (((h _ _).mpr e).trans (hr y)),?_⟩
    intro y
    obtain ⟨x,rfl⟩:=hq.surjective y
    exact ⟨p (s.symm x),by rw [eqn,s.apply_symm_apply]⟩
  let e:=Equiv.ofBijective f b
  have forward:Continuous e:=by
    rw [hp.continuous_iff,show e ∘ p=q ∘ s from funext eqn]
    exact hq.continuous.comp s.continuous
  have back:Continuous e.symm:=by
    have he:e.symm ∘ q=p ∘ s.symm:=by
      funext z
      apply e.injective
      change e (e.symm (q z))=f (p (s.symm z))
      rw [e.apply_symm_apply,eqn,s.apply_symm_apply]
    rw [hq.continuous_iff,he]
    exact hp.continuous.comp s.symm.continuous
  exact ⟨⟨e,forward,back⟩,eqn⟩

structure Cover (A:Bundle S X)(B:Bundle S Y) where
  f : Hom A B
  proper : IsProperMap (total f)
  onto : ∀x,Surjective (f x)

namespace Cover
variable (q:Cover A B)
theorem fiber (x:S) : IsQuotientMap (q.f x):=quotient (fiber_proper _ q.proper x) (q.onto x)
theorem sub (U:Set S) : IsQuotientMap (parts q.f U):=by
  apply quotient (parts_proper _ q.proper _)
  rintro ⟨⟨x,y⟩,hx,hy⟩
  obtain ⟨a,ha⟩:=q.onto x ⟨y,hy⟩
  exact ⟨⟨(x,a.val),hx,a.2⟩,Subtype.ext (Prod.ext rfl (congrArg Subtype.val ha))⟩
theorem prod (x:S)(U:Set S) : IsQuotientMap (Prod.map (id:U→U) (q.f x)) := by
  apply quotient (isProperMap_id.prodMap (fiber_proper _ q.proper _))
  rintro ⟨y,b⟩
  obtain ⟨a,rfl⟩:=q.onto x b
  exact ⟨(y,a),rfl⟩
theorem joint {p:Z→S}(hp:Continuous p)(f:∀z,A.space (p z))(hf:Continuous (fun z=>(f z).val)) :
    Continuous (fun z=>(q.f (p z) (f z)).val) :=
  (continuous_snd.comp continuous_subtype_val).comp
    (q.proper.continuous.comp ((hp.prodMk hf).subtype_mk (fun z=>(f z).2)))

variable {x:S}{U:Set S}
structure Frame (x:S)(U:Set S) where
  g : ∀y∈U,A.space x≃ₜA.space y
  forward : Continuous (fun z:U×A.space x=>(g z.1.val z.1.2 z.2).val)
  backward : Continuous (fun z:A.total U=>(g z.val.1 z.2.1).symm ⟨z.val.2,z.2.2⟩)
  kernel : ∀y h a b,q.f x a=q.f x b ↔ q.f y (g y h a)=q.f y (g y h b)
  relative : ∀y h a,(q.f x a).val∈B.boundary x ↔ (q.f y (g y h a)).val∈B.boundary y
end Cover

end d32homeo

/-!
## The local product downstairs and joint continuity in both directions
-/

section d32prod

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
variable {A:Bundle S X}{B:Bundle S Y}

namespace Cover.Frame
variable {q:Cover A B}{x:S}{U:Set S}(t:q.Frame x U)
def image (y:S)(h:y∈U) : B.space x≃ₜB.space y :=
  (descend (q.fiber x) (q.fiber y) (t.g y h) (t.kernel y h)).choose
theorem apply (y:S)(h:y∈U)(v:A.space x) : t.image y h (q.f x v)=q.f y (t.g y h v) :=
  (descend (q.fiber x) (q.fiber y) (t.g y h) (t.kernel y h)).choose_spec v
theorem reverse (y:S)(h:y∈U)(v:A.space y) : (t.image y h).symm (q.f y v)=q.f x ((t.g y h).symm v) := by
  apply (t.image y h).injective
  rw [Homeomorph.apply_symm_apply,t.apply,Homeomorph.apply_symm_apply]
def projection : B.total U→B.space x := fun z=>(t.image z.val.1 z.2.1).symm ⟨z.val.2,z.2.2⟩

theorem continuous : Continuous t.projection := by
  apply (q.sub U).continuous_iff.mpr
  have he:t.projection ∘ parts q.f U=fun z=>q.f x ((t.g z.val.1 z.2.1).symm ⟨z.val.2,z.2.2⟩) :=
    funext fun _=>t.reverse _ _ _
  rw [he]
  exact (q.fiber x).continuous.comp t.backward

def product : Product B U where
  Model := B.space x
  relative := {y|y.val∈B.boundary x}
  iso := t.image
  preserves y h a := by
    obtain ⟨v,rfl⟩:=q.onto x a
    rw [t.apply]
    exact t.relative y h v
  projection := ⟨t.projection,t.continuous⟩
  inverse _ _ _ := rfl

theorem joint : t.product.Joint := by
  let g:U×B.space x→Y := fun z=>(t.image z.1.val z.1.2 z.2).val
  change Continuous g
  apply (q.prod x U).continuous_iff.mpr
  let f:U×A.space x→Y:=fun z=>(q.f z.1.val (t.g z.1.val z.1.2 z.2)).val
  rw [show g ∘ Prod.map id (q.f x)=f from funext fun z=>congrArg Subtype.val (t.apply _ _ z.2)]
  exact q.joint (continuous_subtype_val.comp continuous_fst) _ t.forward
end Cover.Frame

theorem products (B:Family S Y)(q:Cover A B.bundle)
    (h:∀x,∃U∈𝓝 x,Nonempty (q.Frame x U)) : B.Trivializes := by
  intro x
  obtain ⟨U,hU,⟨t⟩⟩:=h x
  exact ⟨U,t.product,hU,t.joint⟩

end d32prod

end
end SharpPeriods.BoundaryPinching
