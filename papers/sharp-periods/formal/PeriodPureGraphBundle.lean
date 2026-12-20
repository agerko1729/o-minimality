module

public import PeriodPureGraphBundle.Fiber

@[expose] public section

/-! # Stability of the singular family of the graph complement -/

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

variable (a:Trivial b p)(E:Presentation B b D M)

def fiber (s:a.U):model b D p≃ₜ B.space s.val where
  toFun:=go a E s
  invFun:=leave a E s
  left_inv:=enters a E s
  right_inv:=exits a E s
  continuous_toFun:=((travel a E).continuous.comp ((continuous_const (y:=s)).prodMk continuous_id)).subtype_mk _
  continuous_invFun:=((a.e s).symm.continuous.comp (continuous_snd.comp
    (continuous_subtype_val.comp (E.e.continuous.comp continuous_subtype_val)))).subtype_mk _

def product:Product B a.U where
  Model:=model b D p
  relative:={w |w.val∈zone b M p}
  iso s t:=fiber a E ⟨s,t⟩
  preserves s t w:=by
    let u:a.U:=⟨s,t⟩
    change w.val∈zone b M p ↔(go a E u w).val∈B.boundary u.val
    rw [E.second _ _ (go a E u w).prop,into]
    exact (zone_iff a M _ _).symm
  projection:=project a E
  inverse _ _ _:=rfl

theorem trivial [Fintype ι][T2Space X][CompactSpace X](A:Atlas X)(q:∀p,Injective (fun i=>b i p))
    (G:RelativeBetti.Family S Y)(g:Presentation G.bundle b D M):G.Trivializes:=by
  intro s
  obtain ⟨a⟩:=PureIsotopy.joint A b s (q s)
  exact ⟨_,product a g,a.nhds,(travel a g).continuous⟩

structure Claims :Prop where
  stable:∀{S ι Y:Type}[TopologicalSpace S][TopologicalSpace Y][Fintype ι]{X:TopCat.{0}}[T2Space X][CompactSpace X]
    (_A:Atlas X)(b:Labels S X ι)(D M:Set ι)(G:RelativeBetti.Family S Y),
    (∀p,Injective (fun i=>b i p))→Presentation G.bundle b D M→G.Trivializes∧RelativeBetti.Local.Stable G

theorem verified:Claims where
  stable A _ _ _ G q g:=⟨trivial A q G g,Or.inl (trivial A q G g)⟩
end SharpPeriods.PureGraphBundle
