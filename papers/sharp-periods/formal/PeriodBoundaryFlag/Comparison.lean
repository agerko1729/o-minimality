module

public import PeriodBoundaryFlag.Bases
public import PeriodBoundaryFlag.Ramification

@[expose] public section

/-!
# Change of an integral frame
-/

namespace SharpPeriods.BoundaryFlag

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## A splitting test for mixed extension classes
-/

section d1proj

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {l : ℕ} (F : ℤ → Submodule R M) (W : Fin (l+1) → Submodule R M)
def Projects (P : Submodule R M) (e : Module.End R M) :=
  e.range ≤ P ∧ (∀v∈P,e v = v) ∧ ∀p,MapsTo e (F p) (F p)
def Splits := ∀i,∃e, Projects F (W i) e

theorem projects_sum (P : Submodule R M) {e : Module.End R M} (h : Projects F P e)
    (p : ℤ) (k : Saturated (F p)) : Saturated (F p⊔P) := by
  intro a ha x hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
  refine Submodule.mem_sup.mpr ⟨x - e x,k a ha _ ?_,e x,h.1 (e.mem_range_self x),sub_add_cancel ..⟩
  rw [smul_sub,←map_smul,←he,map_add,h.2.1 _ hz,add_sub_add_right_eq_sub]
  exact (F p).sub_mem hy (h.2.2 p hy)

theorem splits_compatible (s : Splits F W) (h : ∀p,Saturated (F p)) : Compatible F W := by
  intro i p
  obtain ⟨e,he⟩ := s i
  exact projects_sum F _ he p (h p)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι R M) (P : Submodule R M)
def projector := b.constr R (fun j => if b j ∈ P then b j else 0)
theorem projects (h : Fits (range b) P) (f : ∀p,Fits (range b) (F p)) : Projects F P (projector b P) := by
  let e := projector b P
  have he (i) : e (b i) = if b i∈P then b i else 0 := Module.Basis.constr_basis _ _ _ _
  have hp (i) : e (b i)∈P := by rw [he];split <;> simp_all
  have hs (L : Submodule R M) (i) (hi : b i∈L) : e (b i)∈L := by rw [he];split <;> simp_all
  constructor
  · rintro x ⟨y,rfl⟩
    rw [←b.sum_repr y,map_sum]
    exact P.sum_mem fun i _ => by rw [map_smul];exact P.smul_mem _ (hp i)
  constructor
  · intro v hv
    rw [←b.sum_repr v,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    by_cases k : b i∈P
    · rw [he,ite_eq_left k]
    rw [(h.coordinates v).mp hv i k,zero_smul,zero_smul]
  intro p v hv
  change e v∈F p
  rw [←b.sum_repr v,map_sum]
  refine (F p).sum_mem fun i _ => ?_
  rw [map_smul]
  by_cases k : b i∈F p
  · exact (F p).smul_mem _ (hs _ _ k)
  rw [((f p).coordinates v).mp hv i k,zero_smul]
  exact (F p).zero_mem

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
theorem splits_iff (d : Antitone F) (w : Monotone W) (hf : ∃p,F p=⊤) (hf' : ∃p,F p=⊥)
    (h₀ : W 0=⊥) (h₁ : W (Fin.last l)=⊤) (hs : ∀p,Saturated (F p)) :
    FreeGrades F W ↔ Splits F W := by
  refine ⟨fun h => ?_,fun s => sufficient F W w (splits_compatible _ _ s hs)⟩
  obtain ⟨b,hb⟩ := (basis_iff _ _ d w hf hf' h₀ h₁).mp h
  obtain ⟨lo,hl⟩ := hf
  intro i
  refine ⟨projector b _,projects _ _ _ ?_ (fun p => ?_)⟩
  · simpa only [hl,inf_top_eq] using hb i lo
  simpa only [h₁,top_inf_eq] using hb (Fin.last l) p

end d1proj

/-!
## Positive cases from retractions and nested subspaces
-/

section d1stable

open scoped Classical
variable {R M K V : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  (g : M →ₛₗ[algebraMap R K] V)
variable [IsPrincipalIdealRing R] [Module.Finite R M]
  {l : ℕ} (F : ℤ → Submodule K V) (W : Fin (l+1) → Submodule K V)
def RegularSplit :=
  ∀i,∃ (a : Module.End R M) (b : Module.End K V), (∀ v,g (a v)= b (g v)) ∧ Projects F (W i) b
def Nested := ∀i p,F p ≤ W i ∨ W i ≤ F p

theorem regular_split (w : Monotone W) (h : Injective g) (hs : RegularSplit g F W) :
    FreeGrades (closure g ∘ F) (closure g ∘ W) := by
  refine sufficient _ _ (fun _ _ he => Submodule.comap_mono (w he)) (splits_compatible _ _ ?_ (fun _ => stable _ _))
  intro i
  obtain ⟨a,b,hab,hr,hb,hf⟩ := hs i
  refine ⟨a,fun _ he => ?_,fun v hv => h ((hab v).trans (hb _ hv)),fun p x hx => ?_⟩
  · obtain ⟨v,rfl⟩ := he
    exact hr ⟨g v,(hab v).symm⟩
  change g (a x) ∈ F p
  rw [hab]
  exact hf p hx

theorem nested (w : Monotone W) (hs : Nested F W) :
    FreeGrades (closure g ∘ F) (closure g ∘ W) := by
  refine sufficient _ _ (fun _ _ he => Submodule.comap_mono (w he)) fun i p => ?_
  change Saturated (closure g (F p) ⊔ closure g (W i))
  rcases hs i p with h|h
  · rw [sup_eq_right.mpr (Submodule.comap_mono h)];exact stable _ _
  rw [sup_eq_left.mpr (Submodule.comap_mono h)];exact stable _ _

theorem pure (w : Monotone W) (h : ∀i,W i=⊥ ∨ W i=⊤) :
    FreeGrades (closure g ∘ F) (closure g ∘ W) := by
  refine nested _ _ _ w fun i p => ?_
  rcases h i with h|h
  · exact Or.inr (h.le.trans bot_le)
  exact Or.inl (le_top.trans h.ge)

end d1stable

/-!
## Change of an integral frame
-/

section d1frame

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]
abbrev act (e : M ≃ₗ[R] N) (P : Submodule R M) := P.map e.toLinearMap
theorem preserves (e : M ≃ₗ[R] N) (P : Submodule R M) : Saturated (act e P) ↔ Saturated P := by
  constructor
  · intro h a ha x hx
    have ht := h a ha (e x) ⟨_,hx,e.map_smul a x⟩
    obtain ⟨v,hv,he⟩ := ht
    exact e.injective he ▸ hv
  intro h a ha y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨z,hz,he⟩ := hy
  exact ⟨x,h a ha _ (e.injective (he.trans (e.map_smul _ _).symm) ▸ hz),rfl⟩

theorem conjugate [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.Finite R N] (e : M ≃ₗ[R] N)
    {l : ℕ} (F : ℤ → Submodule R M) (W : Fin (l+1) → Submodule R M)
    (f : Antitone F) (w : Monotone W) (p : ∃i,F i=⊤) (q : W (Fin.last l)=⊤) :
    FreeGrades (act e ∘ F) (act e ∘ W) ↔ FreeGrades F W := by
  have ha : Monotone (act e) := fun _ _ h => Submodule.map_mono h
  have ht : act e ⊤=⊤ := by rw [act,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
  rw [criterion _ _ w f p q,criterion _ _ (ha.comp w) (ha.comp_antitone f)
    ⟨_,(congrArg (act e) p.choose_spec).trans ht⟩ ((congrArg (act e) q).trans ht)]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change Saturated ((F j).map e.toLinearMap ⊔ (W i).map e.toLinearMap) ↔ _
  rw [←Submodule.map_sup]
  exact preserves e _

variable {K : Type} [Field K] [Algebra R K] {r : ℕ}
  (e : Row R r ≃ₗ[R] Row R r) (u : Row K r ≃ₗ[K] Row K r)
  (h : ∀x,inc R K r (e x) = u (inc R K r x))
include h
theorem lattice_act (P : Submodule K (Row K r)) : lattice R (act u P) = act e (lattice R P) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change inc R K r (e x)∈P.map u.toLinearMap ↔ e x∈(lattice R P).map e.toLinearMap
  rw [h,Submodule.mem_map_equiv,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem moves [IsDomain R] [IsPrincipalIdealRing R] {l : ℕ}
    (F : ℤ → Submodule K (Row K r)) (W : Fin (l+1) → Submodule K (Row K r))
    (f : Antitone F) (w : Monotone W) (p : ∃i,F i=⊤) (q : W (Fin.last l)=⊤) :
    C1 R (act u ∘ F) (act u ∘ W) ↔ C1 R F W := by
  unfold C1
  rw [show lattice R ∘ act u ∘ F = act e ∘ lattice R ∘ F from funext fun _ => lattice_act e u h _,
      show lattice R ∘ act u ∘ W = act e ∘ lattice R ∘ W from funext fun _ => lattice_act e u h _]
  exact conjugate e _ _ (fun _ _ a => Submodule.comap_mono (f a)) (fun _ _ a => Submodule.comap_mono (w a))
    ⟨p.choose,by simp [p.choose_spec]⟩ (by simp [q])

end d1frame

end
end SharpPeriods.BoundaryFlag
