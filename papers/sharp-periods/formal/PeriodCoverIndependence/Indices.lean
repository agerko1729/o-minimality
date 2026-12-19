module

public import PeriodRefinement.Change
public import PeriodSubcover.Model

@[expose] public section

/-! # Composition of signed changes of Čech indices -/

noncomputable section
set_option autoImplicit false
open Function
open scoped Classical
namespace SharpPeriods.Cech.Change

variable {l m n : ℕ} (f : Fin m → Fin l) (g : Fin n → Fin m)

theorem place_id : place (id : Fin m → Fin m) = id := by
  funext i
  refine Fin.cases ?_ (fun a => ?_) i <;> simp

theorem place_comp : place (f ∘ g) = place f ∘ place g := by
  funext i
  refine Fin.cases ?_ (fun a => ?_) i <;> simp

theorem target_id (i : Index m) : target id i = i := by
  apply setAt_injective
  rw [set_target,place_id,Finset.image_id]

theorem target_comp (i : Index n) : target (f ∘ g) i = target f (target g i) := by
  apply setAt_injective
  rw [set_target,set_target,set_target,place_comp,Finset.image_image]

theorem predecessor (j : Index l) (h : level j ≠ 0) : ∃ i, coefficient i j ≠ 0 := by
  obtain ⟨b,hb,hv⟩ := active j
  have ht := level_eq j
  have hn : ((setAt j).erase b).Nonempty := Finset.card_pos.mp (by
    have hh := Finset.card_erase_add_one hb
    omega)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
  let i := index ((setAt j).erase a) ⟨b,Finset.mem_erase.mpr ⟨hne.symm,hb⟩,hv⟩
  have he : setAt i = (setAt j).erase a := setAt_index _ _
  refine ⟨i,?_⟩
  rw [coefficient_eq (a:=a) (by simp [he]) (by rw [he,Finset.insert_erase hm])]
  intro hz
  have e := Cube.parity_sq (setAt i) a
  rw [hz,zero_mul] at e
  exact zero_ne_one e

def Restricts (w : Index m → ℂ) :=
  ∀ (j : Index m) (u : Index l → ℂ), w j * (∑ i,coefficient i (target f j) * u i) =
    ∑ a,coefficient a j * (w a * u (target f a))

theorem weight_restricts : Restricts f (weight f) := by
  intro j u
  simpa only [Algebra.algebraMap_self_apply,smul_eq_mul,mul_assoc] using Refinement.signed_sum (K:=ℂ) f j u

theorem characterize {w : Index m → ℂ}
    (h : Restricts f w) (hz : ∀ i, w (single i) = 1)
    (hs : ∀ j, w j ≠ 0 → level (target f j) = level j) (j : Index m) : w j = weight f j := by
  induction hd : level j using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases hj : level j = 0
    · obtain ⟨i,rfl⟩ := zero_level hj
      rw [hz,weight_single]
    by_cases he : level (target f j) = level j
    · obtain ⟨p,hp⟩ := predecessor (target f j) (he ▸ hj)
      let u (i : Index l) : ℂ := if i = p then 1 else 0
      have hu : ∑ i,coefficient i (target f j) * u i = coefficient p (target f j) := by simp [u]
      apply mul_right_cancel₀ hp
      rw [← hu,h,weight_restricts f j u]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hh : Adj i j
      · have ht := hh.order
        rw [ih (level i) (by omega) i rfl]
      simp only [coefficient_zero hh,zero_mul]
    have h₁ := not_ne_iff.mp (mt (hs j) he)
    have h₂ : weight f j = 0 := not_ne_iff.mp (fun hh => he (entry_support f hh).2)
    rw [h₁,h₂]

theorem weight_id (j : Index m) : weight id j = 1 := by
  symm
  apply characterize id (w:=fun _ => 1) _ (fun _ => rfl) (by simp [target_id])
  intro i u
  simp only [target_id,one_mul]

theorem weight_comp (i : Index n) : weight (f ∘ g) i = weight g i * weight f (target g i) := by
  symm
  apply characterize (f ∘ g) (w:=fun j => weight g j * weight f (target g j))
  · intro j u
    simp only [target_comp,mul_assoc]
    rw [weight_restricts f (target g j) u]
    exact weight_restricts g j (fun a => weight f a * u (target f a))
  · simp
  intro j hj
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hj
  rw [target_comp,(entry_support f hv).2,(entry_support g hu).2]

end SharpPeriods.Cech.Change


end

/-! # Functoriality of completed cohomology in the cover indices -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Refinement

variable {K : Type} [CommRing K] {l m n : ℕ} (A : Covering l K)
    (f : Fin m → Fin l) (g : Fin n → Fin m)

theorem one_le (i : Index l) : Le (Change.target id i) i := by rw [Change.target_id]

def one : Hom (shift A id) A where
  map i := A.restrict _ _ (one_le i)
  comm i j e := (A.comp _ _ _ (one_le i) e).trans (A.comp _ _ _ (mono id e) (one_le j)).symm
  along i := A.along _ _ (one_le i)

theorem two_le (i : Index n) : Le (Change.target (f ∘ g) i) (Change.target f (Change.target g i)) := by
  rw [Change.target_comp]

def two : Hom (shift A (f ∘ g)) (shift (shift A f) g) where
  map i := A.restrict _ _ (two_le f g i)
  comm i j e := (A.comp _ _ _ (two_le f g i) (mono f (mono g e))).trans
    (A.comp _ _ _ (mono (f ∘ g) e) (two_le f g j)).symm
  along i := A.along _ _ (two_le f g i)

variable {A} {B : Covering l K} (b : Hom A B)

theorem one_map : b.comp (one A) = (one B).comp (shiftMap id b) :=
  Hom.ext (funext fun i => (b.comm _ _ (one_le i)).symm)

theorem two_map : (shiftMap g (shiftMap f b)).comp (two A f g) =
    (two B f g).comp (shiftMap (f ∘ g) b) :=
  Hom.ext (funext fun i => (b.comm _ _ (two_le f g i)).symm)

variable [Algebra ℂ K] (A : Covering l K) (x : A.cochains.Cochain)

theorem transfer_at (d : ℕ) (i j : Index l) (e : Le i j) (he : i = j) :
    transferMap A d i j e (x d i) = x d j := by
  subst j
  exact DFunLike.congr_fun ((dite_eq_left e).symm.trans (res_self A d i)) (x d i)

theorem total_one : (one A).total (total A id x) = x := by
  funext d i
  have he : (one A).cell d i = transferMap A d _ _ (one_le i) := rfl
  rw [Hom.total_apply,total_apply,he,map_smul,transfer_at A x d _ _ _ (Change.target_id i)]
  simp only [Change.weight_id,map_one,one_smul]

theorem total_two : (two A f g).total (total A (f ∘ g) x) = total (shift A f) g (total A f x) := by
  funext d i
  simp only [Hom.total_apply,total_apply,Change.weight_comp,map_smul,map_mul,mul_smul]
  exact congrArg (fun u => algebraMap ℂ K (Change.weight g i) •
    algebraMap ℂ K (Change.weight f (Change.target g i)) • u)
    (transfer_at A x d _ _ (two_le f g i) (Change.target_comp f g i))

variable (k : ℕ) (z : A.cochains.Cohomology k)

theorem pull_one : pull id k (one A) z = z := by
  obtain ⟨v,rfl⟩ := A.cochains.surj k z
  simp only [pull,LinearMap.comp_apply,induced_class,Hom.induced_class]
  exact congrArg _ (Subtype.ext (total_one A v.val))

theorem pull_two : pull (f ∘ g) k (two A f g) z = induced (shift A f) g k (induced A f k z) := by
  obtain ⟨v,rfl⟩ := A.cochains.surj k z
  simp only [pull,LinearMap.comp_apply,induced_class,Hom.induced_class]
  exact congrArg _ (Subtype.ext (total_two f g A v.val))

end SharpPeriods.Refinement


end

/-! # Functoriality of intrinsic cohomology in the cover indices -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Refinement

variable {K : Type} [CommRing K] [Algebra ℂ K] {l m n k : ℕ} {A B C : Covering l K}
    (f : Fin m → Fin l) (g : Fin n → Fin m)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra.FiniteType K (C.ring i)]

theorem action_comp (b : Hom A B) (c : Hom B C) (z : Homotopy.Cohomology A k) :
    Homotopy.functor (c.comp b) k z = Homotopy.functor c k (Homotopy.functor b k z) :=
  DFunLike.congr_fun ((generators A).action_comp (generators B) (generators C) b c) z

theorem restriction_compares [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    [∀ i, Algebra.FormallySmooth K (B.ring i)] (p : Hom B A) (hp : p.Closed)
    (x : B.cochains.Cohomology k) :
    Subcover.restrict A f k (FormalSmooth.identify p hp k x) =
      FormalSmooth.identify (shiftMap f p) (shift_closed f _ hp) k (induced B f k x) := by
  have he := intrinsic_compares f (Hom.id (shift A f)) p hp (shiftMap f p) (shift_closed f _ hp)
    (Hom.id (shift B f)) (Hom.self _) x
  rw [pull,Hom.id_induced,LinearMap.id_comp] at he
  exact he.symm

theorem intrinsic_one (z : Homotopy.Cohomology A k) : intrinsic id (one A) k z = z := by
  let P := generators A
  obtain ⟨x,rfl⟩ := (FormalSmooth.identify P.π P.closed k).surjective z
  have ha : (P.π.comp (one P.ambient)).Agrees ((one A).comp (shiftMap id P.π)) := by
    rw [one_map]
    exact Hom.self _
  have he := intrinsic_compares id (one A) P.π P.closed P.π P.closed (one P.ambient) ha x
  rw [pull_one] at he
  exact he.symm

theorem restriction_natural (b : Hom A B) (z : Homotopy.Cohomology A k) :
    Subcover.restrict B f k (Homotopy.functor b k z) =
      Homotopy.functor (shiftMap f b) k (Subcover.restrict A f k z) := by
  let P := generators A
  let Q := generators B
  let v := P.lifted Q b
  have hp : Q.π.comp v = b.comp P.π := P.realizes Q b
  have hq : (shiftMap f Q.π).comp (shiftMap f v) = (shiftMap f b).comp (shiftMap f P.π) :=
    congrArg (shiftMap f) hp
  obtain ⟨x,rfl⟩ := (FormalSmooth.identify P.π P.closed k).surjective z
  rw [← FormalSmooth.natural P.π P.closed Q.π Q.closed b v (hp ▸ Hom.self _) x,
    restriction_compares,restriction_compares,← induced_shift]
  exact FormalSmooth.natural _ _ _ _ (shiftMap f b) (shiftMap f v) (hq ▸ Hom.self _) _

theorem intrinsic_two (z : Homotopy.Cohomology A k) :
    intrinsic (f ∘ g) (two A f g) k z =
      Subcover.restrict (shift A f) g k (Subcover.restrict A f k z) := by
  let P := generators A
  obtain ⟨x,rfl⟩ := (FormalSmooth.identify P.π P.closed k).surjective z
  have ha : ((shiftMap g (shiftMap f P.π)).comp (two P.ambient f g)).Agrees
      ((two A f g).comp (shiftMap (f ∘ g) P.π)) := by
    rw [two_map]
    exact Hom.self _
  have he := intrinsic_compares (f ∘ g) (two A f g) P.π P.closed (shiftMap g (shiftMap f P.π))
    (shift_closed g _ (shift_closed f _ P.closed)) (two P.ambient f g) ha x
  rw [restriction_compares,restriction_compares,← he,pull_two]

end SharpPeriods.Refinement
