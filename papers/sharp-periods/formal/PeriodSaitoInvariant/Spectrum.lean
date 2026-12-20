module

public import PeriodSaitoInvariant.Fitting

@[expose] public section

/-!
# Restriction to the eigenvalue one on the original disc
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Function Set Module
open Module.End (maxGenEigenspace)
open scoped Classical
set_option autoImplicit false
variable {K V L E : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Field L] [AddCommGroup E] [Module L E] [FiniteDimensional L E] (A : End K V) (B : End L E)


theorem keep (W : Submodule K V) (t : MapsTo A W W) : MapsTo (part A) W W := by
  intro x hx
  let P : End K W := A.restrict t
  have r := natural P A W.subtype.toAddMonoidHom (fun _ => rfl) ⟨x,hx⟩
  exact r.symm ▸ (part P ⟨x,hx⟩).prop

theorem commutes (N : End K V) (e : Commute A N) : Commute (part A) N :=
  LinearMap.ext (fun x => natural A A N.toAddMonoidHom (fun v => DFunLike.congr_fun e.eq v) x)

theorem different {c : K} (t : c≠1) {x : V} (e : x∈maxGenEigenspace A c) : part A x=0 := by
  have j := End.mapsTo_maxGenEigenspace_of_comm (commutes A A (Commute.refl A)).symm c e
  exact Submodule.disjoint_def.mp (End.disjoint_genEigenspace A t ⊤ ⊤) _ j (belongs A _)

theorem character {c : K} {x : V} (e : x∈maxGenEigenspace A c) :
    part A x=x ∨ part A x=0 := by
  by_cases t : c=1
  · subst c;exact Or.inl (self A e)
  exact Or.inr (different A t e)

theorem restrict_image (N : End K V) (c : Commute (part A) N) {X : Submodule K V}
    (f : MapsTo (part A) X X) :
    (fixed A⊓X).map N=fixed A⊓X.map N := by
  have v (x : V) : part A (N x)=N (part A x) := DFunLike.congr_fun c.eq x
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨(Submodule.projection_eq_self_iff (split A) _).mp (by change part A _=_;rw [v,self A hx]),x,hx',rfl⟩
  rintro _ ⟨z,x,hx,rfl⟩
  exact ⟨part A x,⟨belongs A x,f hx⟩,by rw [← v,self A z]⟩

theorem summands {X Y : Submodule K V} (f : MapsTo (part A) X X) (g : MapsTo (part A) Y Y) :
    (fixed A⊓X)⊔(fixed A⊓Y)=fixed A⊓(X⊔Y) := by
  refine le_antisymm (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)) ?_
  rintro _ ⟨u,v⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp v
  rw [← self A u,map_add]
  exact Submodule.add_mem_sup ⟨belongs A _,f hx⟩ ⟨belongs A _,g hy⟩


end SharpPeriods.SaitoInvariant
