module

public import PeriodSaitoDegree.Balance

@[expose] public section

/-!
# A single punctured neighbourhood suffices for the whole dimension profile
-/

noncomputable section

namespace SharpPeriods.SaitoDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open FiltrationDegree (weight rank delta reverse degree Ends mono)
open KashiwaraWeights (Chain steps)
open KashiwaraNumbers (Balanced)
variable {l : ℕ} {U : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}


open Filter
theorem stable {α : Type} (u : Filter α) (F : α → Flag ℂ V) (w : Bounded W)
    (t : ∀ᶠ a in u,Monotone (F a)) (p : ∀ k,∀ᶠ a in u,dim (F a k)=dim (W k)) :
    ∀ᶠ a in u,Bounded (F a) ∧ weight (F a) ⊤=weight W ⊤ := by
  obtain ⟨i,hi⟩ := w.first
  obtain ⟨j,hj⟩ := w.last
  have r : ∀ᶠ a in u,∀ k∈Icc i j,dim (F a k)=dim (W k) :=
    (eventually_all_finite (finite_Icc _ _)).mpr (fun k _ => p k)
  filter_upwards [t,p i,p j,r] with a t' b c' r'
  rw [hi] at b
  rw [hj] at c'
  have d := (FiltrationDegree.equality bot_le b.le).symm
  have e := FiltrationDegree.equality le_top c'.ge
  refine ⟨⟨t',⟨i,d⟩,j,e⟩,congrArg degree (funext fun k => ?_)⟩
  simp only [rank,top_inf_eq]
  by_cases v : k≤ i
  · rw [bot_unique ((t' v).trans d.le),bot_unique ((w.mono v).trans hi.le)]
  by_cases z : j≤k
  · rw [top_unique (e.ge.trans (t' z)),top_unique (hj.ge.trans (w.mono z))]
  exact r' k ⟨by omega,by omega⟩

omit [FiniteDimensional ℂ E] in
theorem transfer (f : V ≃ₗ[ℂ] E) (U' : Flag ℂ E) (t : ∀ k,(W k).map f.toLinearMap=U' k) :
    weight W ⊤=weight U' ⊤ := by
  apply congrArg degree
  ext k
  rw [rank,rank,top_inf_eq,top_inf_eq,←t,SaitoExact.dimension_map f.toLinearMap _ f.injective]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem transfer_steps (f : V →ₗ[ℂ] E) (U' : Fin (l+1) → Submodule ℂ E) (t : ∀ k,(U k).map f=U' k) (i : ℤ) :
    (steps U c i).map f=steps U' c i := by
  simp only [steps,Submodule.map_iSup,t]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem chain_of (f : V ≃ₗ[ℂ] E) (U' : Fin (l+1) → Submodule ℂ E)
    (t : ∀ k,(U k).map f.toLinearMap=U' k) (w : Chain U' c) : Chain U c := by
  have p (i) : U i=(U' i).comap f.toLinearMap := by
    rw [←t,Submodule.comap_map_eq,LinearMap.ker_eq_bot.mpr f.injective,sup_bot_eq]
  exact ⟨by rw [p,w.first];simp,by rw [p,w.last,Submodule.comap_top],
    fun i j u => by rw [p,p];exact Submodule.comap_mono (w.mono u),w.strict⟩


end SharpPeriods.SaitoDegree
