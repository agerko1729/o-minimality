module

public import PeriodAdmissibleWeights

@[expose] public section

/-!
# The two sides of the obstruction commute with filtered intertwiners
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}


structure Respects (N : Module.End K V) (A : Module.End L Z)
    (W : Fin (l+1) → Submodule K V) (U : Fin (l+1) → Submodule L Z) (f : V →+ Z) : Prop where
  operator : ∀ v, A (f v) = f (N v)
  weights : ∀ i, MapsTo f (W i) (U i)

namespace Respects

variable {f : V →+ Z} (h : Respects N A W U f) (c : Fin l → ℤ)
include h

theorem stages (j : Fin (l+1)) (k : ℤ) :
    MapsTo f (tower N W c j k) (tower A U c j k) :=
  natural f h.operator c h.weights j k

theorem power (j : Fin (l+1)) (r : ℕ) :
    MapsTo f ((W j).map (N^r)) ((U j).map (A^r)) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f x,h.weights j hx,RelativeMonodromy.commute N A f h.operator r x⟩

theorem left (i : Fin l) (r : ℕ) :
    MapsTo f (↑(W i.castSucc ⊓ (W i.succ).map (N^r)))
      (↑(U i.castSucc ⊓ (U i.succ).map (A^r))) :=
  fun _ hx => ⟨h.weights _ hx.1,h.power _ _ hx.2⟩

theorem right (i : Fin l) (r : ℕ) :
    MapsTo f (↑(tower N W c i.castSucc (c i-r-1) ⊔ (W i.castSucc).map (N^r)))
      (↑(tower A U c i.castSucc (c i-r-1) ⊔ (U i.castSucc).map (A^r))) := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (h.stages _ _ _ hx) (h.power _ _ hy)

end Respects


end SharpPeriods.AdmissibleScalars
