module

public import PeriodBettiModel.Transport
public import PeriodMarkedMotion.Product

@[expose] public section

/-!
# Joint maps of families preserve actual transport through the path pullback
-/

namespace SharpPeriods.BoundaryPinching

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Proper quotient maps on the total spaces and on each fiber
-/

section d32proper

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

theorem restricted {u:S→X}{v:Z→Y}{f:X→Y}{g:S→Z}(p:IsProperMap f)
    (hu:IsEmbedding u)(hv:IsEmbedding v)(h:∀x,f (u x)=v (g x))(hr:range u=f ⁻¹' range v) :
    IsProperMap g := by
  let a:=hu.toHomeomorph.trans (Homeomorph.setCongr hr)
  let b:=hv.toHomeomorph
  let t:↥(f ⁻¹' range v)→ ↥(range v):=(range v).restrictPreimage f
  have e : g=b.symm ∘ t ∘ a:=by
    funext x
    apply b.injective
    rw [Function.comp_apply,Function.comp_apply,Homeomorph.apply_symm_apply]
    exact Subtype.ext (h x).symm
  rw [e]
  exact b.symm.isProperMap.comp ((p.restrictPreimage _).comp a.isProperMap)

theorem quotient {f:X→Y}(p:IsProperMap f)(s:Surjective f) : IsQuotientMap f :=
  p.isClosedMap.isQuotientMap p.continuous s

abbrev Graph (B:Bundle S X) := {z:S×X // z.2∈B.locus z.1}
abbrev Hom (B:Bundle S X) (D:Bundle S Y) := ∀x,B.space x→D.space x
variable {A:Bundle S X}{B:Bundle S Y}
def total (f:Hom A B) : Graph A→Graph B :=
  fun z=>⟨(z.val.1,(f z.val.1 ⟨z.val.2,z.2⟩).val),(f _ _).property⟩
def parts (f:Hom A B)(U:Set S) : A.total U→B.total U :=
  fun z=>⟨(z.val.1,(f z.val.1 ⟨z.val.2,z.2.2⟩).val),z.2.1,(f _ _).property⟩
def ofPart (A:Bundle S X)(U:Set S) : A.total U→Graph A := fun z=>⟨z.val,z.2.2⟩
def ofFiber (A:Bundle S X)(x:S) : A.space x→Graph A := fun z=>⟨(x,z.val),z.2⟩

theorem part_emb (A:Bundle S X)(U:Set S) : IsEmbedding (ofPart A U) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
theorem fiber_emb (A:Bundle S X)(x:S) : IsEmbedding (ofFiber A x) :=
  IsEmbedding.of_comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
    (continuous_snd.comp continuous_subtype_val) IsEmbedding.subtypeVal
omit [TopologicalSpace S] [TopologicalSpace X] in
theorem part_range (A:Bundle S X)(U:Set S)(z:Graph A) : z∈range (ofPart A U) ↔ z.val.1∈U :=
  ⟨fun ⟨v,h⟩=>h ▸ v.2.1,fun h=>⟨⟨z.val,h,z.2⟩,rfl⟩⟩
omit [TopologicalSpace S] [TopologicalSpace X] in
theorem fiber_range (A:Bundle S X)(x:S)(z:Graph A) : z∈range (ofFiber A x) ↔ z.val.1=x:=by
  constructor
  · rintro ⟨a,rfl⟩;rfl
  rintro rfl;exact ⟨⟨z.val.2,z.2⟩,rfl⟩

theorem parts_proper (f:Hom A B)(h:IsProperMap (total f))(U:Set S) : IsProperMap (parts f U) := by
  refine restricted h (part_emb A U) (part_emb B U) (fun _=>rfl) ?_
  ext z
  rw [mem_preimage,part_range,part_range]
  rfl

theorem fiber_proper (f:Hom A B)(h:IsProperMap (total f))(x:S) : IsProperMap (f x) := by
  refine restricted h (fiber_emb A x) (fiber_emb B x) (fun _=>rfl) ?_
  ext z
  rw [mem_preimage,fiber_range,fiber_range]
  rfl

end d32proper

/-!
## Joint maps of families preserve actual transport through the path pullback
-/

section d32arrow

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
open unitInterval
variable {A:Family S X}{B:Family S Y}

structure Arrow (A:Family S X)(B:Family S Y) where
  f : Hom A.bundle B.bundle
  continuous_total : Continuous (total f)
  maps : ∀x z,z.val∈A.bundle.boundary x → (f x z).val∈B.bundle.boundary x

namespace Arrow
variable (a:Arrow A B)
theorem joint {p:Z→S}{z:Z→X}(hp:Continuous p)(hz:Continuous z)(h:∀i,z i∈A.bundle.locus (p i)) :
    Continuous (fun i=>(a.f (p i) ⟨z i,h i⟩).val) :=
  (continuous_snd.comp continuous_subtype_val).comp (a.continuous_total.comp ((hp.prodMk hz).subtype_mk h))

def continuous (x:S) : C(A.bundle.space x,B.bundle.space x) :=
  ⟨a.f x,(a.joint continuous_const continuous_subtype_val (fun z=>z.2)).subtype_mk _⟩
def map (x:S) : A.bundle.fiber x⟶B.bundle.fiber x := ofMap (a.continuous x) (a.maps x)
def pair (x:S) : A.pair x⟶B.pair x := (A.iso x).hom ≫ a.map x ≫ (B.iso x).inv
variable {s t:S}(γ:Path s t)
def interval : C((A.bundle.pull γ).right,(B.bundle.pull γ).right) where
  toFun z := ⟨(z.val.1,(a.f (γ z.val.1) ⟨z.val.2,z.2⟩).val),(a.f _ _).property⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (a.joint (γ.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val) (fun z : (A.bundle.pull γ).right => z.2))).subtype_mk _

def morphism : A.bundle.pull γ ⟶ B.bundle.pull γ :=
  ofMap (a.interval γ) (fun z q => a.maps (γ z.val.1) ⟨z.val.2,z.2⟩ q)

variable (i:I){x:S}(hx:γ i=x)

theorem commute : A.bundle.includeAt γ i hx ≫ a.morphism γ=a.map x ≫ B.bundle.includeAt γ i hx := by
  subst x
  ext <;> rfl
theorem square : Monodromy.entry A γ i hx ≫ a.morphism γ=a.pair x ≫ Monodromy.entry B γ i hx := by
  simp only [Monodromy.entry,pair,Category.assoc,Iso.inv_hom_id_assoc,commute]

abbrev push (k:ℕ)(x:S) : A.hom k x→ₗ[ℂ]B.hom k x := ((singular k).map (a.pair x)).hom
theorem enters (k:ℕ)(v:A.hom k x) :
    B.enter k γ i hx (a.push k x v)=(singular k).map (a.morphism γ) (A.enter k γ i hx v) := by
  have he:=congrArg (singular k).map (a.square γ i hx)
  rw [Functor.map_comp,Functor.map_comp] at he
  rw [Monodromy.entering,Monodromy.entering]
  exact ConcreteCategory.congr_hom he.symm v

theorem travels (k:ℕ){v:A.hom k s}{w:A.hom k t}(h:A.Travels k γ v w) :
    B.Travels k γ (a.push k s v) (a.push k t w) := by
  change B.enter k γ 0 γ.source _=B.enter k γ 1 γ.target _
  rw [a.enters,a.enters]
  exact congrArg _ h
end Arrow

end d32arrow

end
end SharpPeriods.BoundaryPinching
