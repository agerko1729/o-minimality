module

public import PeriodPureIsotopy
public import PeriodGraphProduct

@[expose] public section

/-! # Local trivializations of the punctured space with both kinds of labels -/

noncomputable section
open Set Function Filter CategoryTheory Metric
open scoped Classical Topology
namespace SharpPeriods.PureGraphBundle
open PureMoving (Labels uniform freeze)
open PureDisk (Atlas)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S] {p:S}

open PureIsotopy (Trivial)
open Cycles.Transport (Bundle Product)
variable {ι Y:Type}[TopologicalSpace Y]{B:Bundle S Y}
    {b:Labels S X ι}{D M:Set ι}

def zone (b:Labels S X ι)(D:Set ι)(s:S):=(fun i=>b i s) '' D
abbrev surface (b:Labels S X ι)(D:Set ι):Set (S×X):={z |z.2∉zone b D z.1}
structure Presentation (B:Bundle S Y)(b:Labels S X ι)(D M:Set ι) where
  e:Y≃ₜsurface b D
  first:∀s w,w∈B.locus s ↔(e w).val.1=s
  second:∀s w,w∈B.locus s → (w∈B.boundary s ↔(e w).val.2∈zone b M s)

variable (a:Trivial b p)
theorem zone_iff (D:Set ι)(s:a.U)(w:X):a.e s w∈zone b D s.val ↔ w∈zone b D p:=by
  constructor
  · rintro ⟨j,h,k⟩
    exact ⟨j,h,(a.e s).injective ((a.marks s j).trans k)⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨j,h,(a.marks s j).symm⟩

variable (E:Presentation B b D M)
abbrev model (b:Labels S X ι)(D:Set ι)(p:S):Type:=↥(zone b D p)ᶜ
def point (s:a.U)(w:model b D p):surface b D :=
  ⟨(s.val,a.e s w.val),fun k=>w.prop ((zone_iff a D s _).mp k)⟩

def go (s:a.U)(w:model b D p):B.space s.val:=
  ⟨E.e.symm (point a s w),(E.first _ _).mpr (by rw [E.e.apply_symm_apply];rfl)⟩
theorem into (s:a.U)(w:model b D p):E.e (go a E s w).val=point a s w:=E.e.apply_symm_apply _

def leave (s:a.U)(y:B.space s.val):model b D p:=by
  refine ⟨(a.e s).symm (E.e y.val).val.2,fun k=>?_⟩
  have z:=(zone_iff a D s _).mpr k
  rw [(a.e s).apply_symm_apply] at z
  have h:(E.e y.val).val.2∈zone b D (E.e y.val).val.1:=by rw [(E.first _ _).mp y.prop];exact z
  exact (E.e y.val).prop h

theorem enters (s:a.U)(w:model b D p):leave a E s (go a E s w)=w:=by
  apply Subtype.ext
  change (a.e s).symm (E.e (go a E s w).val).val.2=w.val
  rw [into]
  exact (a.e s).symm_apply_apply _

theorem exits (s:a.U)(y:B.space s.val):go a E s (leave a E s y)=y:=by
  apply Subtype.ext
  apply E.e.injective
  rw [into]
  exact Subtype.ext (Prod.ext ((E.first _ _).mp y.prop).symm ((a.e s).apply_symm_apply _))

def travel:C(a.U×model b D p,Y):=by
  let g:=fun z:a.U×model b D p=>point a z.1 z.2
  have k:Continuous g:=((continuous_subtype_val.comp continuous_fst).prodMk
    (a.forward.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  exact ⟨E.e.symm ∘g,E.e.symm.continuous.comp k⟩

def project:C(B.total a.U,model b D p):=by
  let g:=fun z:B.total a.U=>(⟨z.val.1,z.prop.1⟩:a.U)
  have r:Continuous g:=(continuous_fst.comp continuous_subtype_val).subtype_mk _
  have h:Continuous (fun z:B.total a.U=>(E.e z.val.2).val.2):=continuous_snd.comp
    (continuous_subtype_val.comp (E.e.continuous.comp (continuous_snd.comp continuous_subtype_val)))
  exact ⟨fun z=>leave a E (g z) ⟨z.val.2,z.prop.2⟩,(a.backward.comp (r.prodMk h)).subtype_mk _⟩

end SharpPeriods.PureGraphBundle
