module

public import PeriodPureLinkEndpoint
public import PeriodPureLinkHodge
public import PeriodPureLinkIntegral
public import PeriodPureCompactPair

@[expose] public section

/-! # Nondegeneracy of the Riemann form and dimensions of annihilators -/

noncomputable section
open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureLinkDual
open RationalHodge FiniteHodge PureDegeneration PureRotation
variable {V H:Type}[AddCommGroup V][Module ℂ V][AddCommGroup H][Module ℂ H]
variable {L:Set V}{h:Hodge.Full L}{U:Submodule ℂ V}{B:Bil V}

theorem nondegenerate (b:Riemann h U B){v:V}(t:∀w,B w v=0):v=0:=by
  obtain ⟨x,u,y,s,rfl⟩:=Submodule.mem_sup.mp (show v∈U ⊔ PureRotation.bar h U by rw [b.opposed.sup_eq_top];trivial)
  have j:PureRotation.cc h x∈PureRotation.bar h U:=by change PureRotation.cc h (PureRotation.cc h x)∈U;rw [involution];exact u
  have n:x=0:=by
    by_contra! p
    have l:=t (PureRotation.cc h x)
    rw [map_add,b.lower _ _ j s,add_zero,b.skew,neg_eq_zero] at l
    have r:=b.positive _ u p
    rw [l,mul_zero] at r
    exact lt_irrefl _ r
  rw [n,zero_add] at t ⊢
  by_contra! q
  have r:=b.positive _ (show PureRotation.cc h y∈U from s) (fun e=>q ((involution h).injective (e.trans (map_zero _).symm)))
  rw [involution,t,mul_zero] at r
  exact lt_irrefl _ r

variable (e:H≃ₗ[ℂ]Module.Dual ℂ V)
abbrev ann (U:Submodule ℂ V):=U.dualAnnihilator.comap e.toLinearMap
theorem test (U:Submodule ℂ V)(x:H):x∈ann e U↔∀y∈U,e x y=0:=Submodule.mem_dualAnnihilator _
theorem ann_top:ann e ⊤=⊥:=by
  rw [ann,Submodule.dualAnnihilator_top,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr e.injective]
theorem ann_bot:ann e ⊥=⊤:=by rw [ann,Submodule.dualAnnihilator_bot,Submodule.comap_top]

theorem identify [Module.Finite ℂ V](P:Submodule ℂ H)(Q:Submodule ℂ V)
    (k:Module.finrank ℂ P + Module.finrank ℂ Q=Module.finrank ℂ V)
    (t:∀x∈P,∀y∈Q,e x y=0):P=ann e Q:=by
  have h:P.map e.toLinearMap=Q.dualAnnihilator:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v,hv,rfl⟩;exact (test e Q v).mpr (t v hv)
    rw [LinearEquiv.finrank_map_eq]
    have l:=Subspace.finrank_add_finrank_dualAnnihilator_eq Q
    omega
  rw [ann,←h,Submodule.comap_map_eq_of_injective e.injective]

end SharpPeriods.PureLinkDual
