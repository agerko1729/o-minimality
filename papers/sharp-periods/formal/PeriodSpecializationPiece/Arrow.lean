module

public import PeriodSpecializationAffine.Theorem

@[expose] public section

/-!
# Jets on a single rational grade
-/

namespace SharpPeriods.SpecializationPiece

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## The tangential connection of the graph module
-/

section i7base

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  (F : FormalConnection.Flat R M) (g : R) (d e : Derivation ℂ R R)

theorem along_up (v : Jet M) : along F g d (up R M v) = up R M (along F g d v) := by
  ext j
  cases j with
  | zero => rw [apply_along,up_zero,up_zero,up_zero,map_zero,smul_zero,sub_zero]
  | succ j => rw [apply_along,up_next,up_next,up_next,apply_along]

theorem along_target (v : Jet M) : along F g d (target M g v) = target M g (along F g d v) := by
  ext j
  have h : up R M (target M g v) j = target M g (up R M v) j + v j :=
    DFunLike.congr_fun (weyl g v) j
  rw [apply_along,h,target_at,target_at,target_at,apply_along,apply_along,
    map_sub,F.leibniz,F.leibniz,Derivation.map_natCast,zero_smul,zero_add]
  module

theorem along_step (a : ℚ) (v : Jet M) :
    along F g d (step M g a v) = step M g a (along F g d v) := by
  simp only [step,euler,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    Module.End.mul_apply,map_sub,along_up,along_target,leibniz,Derivation.map_algebraMap,zero_smul,zero_add]

def graph : FormalConnection.Flat R (Jet M) where
  apply := {
    toFun := along F g
    map_add' d e := by
      refine AddMonoidHom.ext fun v => Finsupp.ext fun j => ?_
      change along F g (d+e) v j = along F g d v j + along F g e v j
      simp only [apply_along,map_add,Derivation.add_apply,AddMonoidHom.add_apply,add_smul]
      abel
    map_smul' r d := by
      refine AddMonoidHom.ext fun v => Finsupp.ext fun j => ?_
      change along F g (r • d) v j = r • along F g d v j
      simp only [apply_along,map_smul,Derivation.smul_apply,AddMonoidHom.smul_apply,smul_eq_mul,mul_smul,smul_sub] }
  leibniz d r v := leibniz g F d r v
  bracket d e r h v := by
    change along F g r v = along F g d (along F g e v) - along F g e (along F g d v)
    ext j
    simp only [Finsupp.sub_apply,apply_along,← along_up,map_sub,F.leibniz,h g,F.bracket _ _ _ h]
    module

end i7base

/-!
## Jets on a single rational grade
-/

section i7quot

variable {R M N : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {F : FormalConnection.Flat R M} {G : FormalConnection.Flat R N} {g : R}
  (A : KM F g) (B : KM G g) (a b : ℚ)

def piece := (A.V a).map (above A a).mkQ
abbrev Piece := ↥(piece A a)
def mark (v : Jet M) (h : v ∈ A.V a) : Piece A a := ⟨(above A a).mkQ v,v,h,rfl⟩

theorem surjective (w : Piece A a) : ∃ v h,mark A a v h = w := by
  obtain ⟨v,hv,he⟩ := w.prop
  exact ⟨v,hv,Subtype.ext he⟩

theorem zero {v : Jet M} (h : v ∈ A.V a) : mark A a v h = 0 ↔ v ∈ above A a :=
  Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

def induced (U : Submodule R (Jet M)) := ((U ⊓ A.V a).map (above A a).mkQ).comap (piece A a).subtype

theorem marked {U : Submodule R (Jet M)} {v : Jet M} (h : v ∈ A.V a) (k : v ∈ U) :
    mark A a v h ∈ induced A a U := ⟨v,⟨k,h⟩,rfl⟩
theorem lift {U : Submodule R (Jet M)} {w : Piece A a} (h : w ∈ induced A a U) :
    ∃ v ∈ U, ∃ hv : v ∈ A.V a,mark A a v hv = w := by
  obtain ⟨v,⟨hu,hv⟩,he⟩ := h
  exact ⟨v,hu,hv,Subtype.ext he⟩

structure Arrow (f : Jet M →ₗ[R] Jet N) : Prop where
  low : MapsTo f (A.V a) (B.V b)
  high : MapsTo f (above A a) (above B b)
variable {A B a b} {f : Jet M →ₗ[R] Jet N} (h : Arrow A B a b f)

def Arrow.map : Piece A a →ₗ[R] Piece B b :=
  ((above A a).mapQ (above B b) f h.high).restrict (by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨f v,h.low hv,rfl⟩)

theorem Arrow.on {v : Jet M} (hv : v ∈ A.V a) : h.map (mark A a v hv) = mark B b _ (h.low hv) := rfl

theorem Arrow.into {U : Submodule R (Jet M)} {V : Submodule R (Jet N)} (he : MapsTo f U V) :
    MapsTo h.map (induced A a U) (induced B b V) := by
  intro w hw
  obtain ⟨v,hu,hv,rfl⟩ := lift A a hw
  exact marked B b (h.low hv) (he hu)

theorem moving (k : ℚ) (h : ∀ a,MapsTo f (A.V a) (B.V (a+k))) (hk : a+k=b) : Arrow A B a b f := by
  subst b
  obtain ⟨c,hc,he⟩ := gap A a
  refine ⟨h _,?_⟩
  rw [he]
  exact fun _ hv => enter B (add_lt_add_left hc _) (h c hv)

end i7quot

end
end SharpPeriods.SpecializationPiece
