module

public import PeriodDeligne.Flags

@[expose] public section

/-! # Real structures and opposed filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
open RationalHodge

variable (V : Type) [AddCommGroup V] [Module ℂ V]

structure Conjugation where
  bar : Anti V V
  invol : Involutive bar

namespace Conjugation

variable {V} {U : Type} [AddCommGroup U] [Module ℂ U]
  (J : Conjugation V) (K : Conjugation U) (f : V →ₗ[ℂ] U)

def Real := ∀ x, f (J.bar x) = K.bar (f x)

def transfer (e : V ≃ₗ[ℂ] U) : Conjugation U where
  bar := e.toLinearMap.comp (J.bar.comp e.symm.toLinearMap)
  invol x := by
    change e (J.bar (e.symm (e (J.bar (e.symm x))))) = x
    rw [e.symm_apply_apply,J.invol,e.apply_symm_apply]

theorem real_transfer (e : V ≃ₗ[ℂ] U) : J.Real (J.transfer e) e.toLinearMap := by
  intro v; change e _ = e (J.bar (e.symm (e v)))
  rw [e.symm_apply_apply]

theorem Real.symm {e : V ≃ₗ[ℂ] U} (h : J.Real K e.toLinearMap) :
    K.Real J e.symm.toLinearMap := by
  intro y
  apply e.injective
  change e (e.symm (K.bar y)) = e (J.bar (e.symm y))
  have hh := h (e.symm y)
  change e (J.bar (e.symm y)) = K.bar (e (e.symm y)) at hh
  rw [hh,e.apply_symm_apply,e.apply_symm_apply]

def flags (F : ℤ → Submodule ℂ V) (hf : Antitone F) : Flags V where
  flag s j := if s then (F j).comap J.bar else F j
  down s := by
    cases s
    · exact hf
    exact fun _ _ e => Submodule.comap_mono (hf e)

variable {J K f} {F : ℤ → Submodule ℂ V} {G : ℤ → Submodule ℂ U}
  {hf : Antitone F} {hg : Antitone G}

theorem finite (h : (∃ a,F a=⊤) ∧ (∃ a,F a=⊥)) : (J.flags F hf).Finite := by
  intro s
  cases s
  · exact h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  change (∃ a, (F a).comap J.bar = ⊤) ∧ (∃ b, (F b).comap J.bar = ⊥)
  exact ⟨⟨a,by rw [ha,Submodule.comap_top]⟩,⟨b,by
    rw [hb,Submodule.comap_bot,LinearMap.ker_eq_bot]
    exact J.invol.injective⟩⟩

theorem pure_iff (n : ℤ) : (J.flags F hf).Pure n ↔
    ((∃ a,F a=⊤) ∧ (∃ a,F a=⊥)) ∧ ∀ p, IsCompl (F p) ((F (n+1-p)).comap J.bar) := by
  constructor
  · exact fun h => ⟨h.finite false,h.opposed false⟩
  rintro ⟨h,g⟩
  refine ⟨finite h,?_⟩
  rintro (_|_) p
  · exact g p
  have e := (g (n+1-p)).symm
  rw [show n+1-(n+1-p)=p by omega] at e
  exact e

theorem Real.maps (h : J.Real K f) (m : ∀ p,F p ≤ (G p).comap f) :
    (J.flags F hf).Maps (K.flags G hg) f := by
  rintro (_|_) p
  · exact m p
  intro v hv
  change K.bar (f v) ∈ G p
  rw [← h v]; exact m p hv

theorem Real.strict (h : J.Real K f) (m : ∀ p x, f x ∈ G p → ∃ y ∈ F p,f y=f x) :
    (J.flags F hf).Strict (K.flags G hg) f := by
  rintro (_|_) p
  · exact m p
  intro v hv
  obtain ⟨w,hw,e⟩ := m p (J.bar v) (by rw [h]; exact hv)
  exact ⟨J.bar w, by change J.bar (J.bar w) ∈ F p; rw [J.invol]; exact hw,
    by rw [h,e,h,K.invol]⟩

def lattice {L : Set V} (h : Hodge.Full L) : Conjugation V := ⟨conjugate h,involution h⟩

end Conjugation

end SharpPeriods.Deligne


end

/-! ## Functoriality and independence of filtered realizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
namespace Flags

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (X : Flags V) (Y : Flags U) (e : V ≃ₗ[ℂ] U)

def Identifies := ∀ s j x, e x ∈ Y.flag s j ↔ x ∈ X.flag s j

variable {X Y e} {W : ℕ → Submodule ℂ V} {T : ℕ → Submodule ℂ U}
  {b : ℤ} {l : ℕ}

theorem Identifies.symm (t : X.Identifies Y e) : Y.Identifies X e.symm := by
  intro s j y
  rw [← t,e.apply_symm_apply]

theorem Identifies.map (t : X.Identifies Y e) (s : Bool) (j : ℤ) :
    (X.flag s j).map e.toLinearMap = Y.flag s j := by
  ext x
  obtain ⟨v,rfl⟩ := e.surjective x
  exact ⟨by rintro ⟨u,hu,he⟩; exact (t s j _).mpr (e.injective he ▸ hu),
    fun h => ⟨v,(t s j _).mp h,rfl⟩⟩

theorem Finite.move (h : X.Finite) (t : X.Identifies Y e) : Y.Finite := by
  intro s
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h s
  exact ⟨⟨a,by rw [← t.map,ha,Submodule.map_top,e.range]⟩,
    ⟨b,by rw [← t.map,hb,Submodule.map_bot]⟩⟩

theorem Pure.move (h : X.Pure b) (t : X.Identifies Y e) : Y.Pure b where
  finite := h.finite.move t
  opposed s p := by
    rw [← t.map,← t.map]
    exact (h.opposed s p).map (Submodule.orderIsoMapComap e)

theorem Mixed.move (h : X.Mixed W b l) (t : X.Identifies Y e)
    (hw : ∀ j ≤ l, (W j).map e.toLinearMap = T j) : Y.Mixed T b l := by
  have eq (j) (hj : j ≤ l) (v) : e v ∈ T j ↔ v ∈ W j := by
    rw [← hw j hj]
    exact ⟨by rintro ⟨u,hu,he⟩; exact e.injective he ▸ hu,fun h => ⟨v,h,rfl⟩⟩
  refine ⟨h.finite.move t,by rw [← hw _ (Nat.zero_le _),h.first,Submodule.map_bot],
    by rw [← hw _ le_rfl,h.last,Submodule.map_top,e.range],?_,?_,?_⟩
  · intro j hj
    rw [← hw j hj.le,← hw (j+1) hj]
    exact Submodule.map_mono (h.inc j hj)
  · intro j hj s p
    rw [← hw j hj.le,← hw (j+1) hj,← t.map,← t.map]
    refine (Submodule.map_mono (h.spans j hj s p)).trans ?_
    rw [Submodule.map_sup,Submodule.map_sup]
    exact sup_le_sup (sup_le_sup (Submodule.map_inf_le ..) (Submodule.map_inf_le ..)) le_rfl
  intro j hj s p u hu v hv he
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  rw [← map_add,eq j hj.le] at he
  exact (eq _ hj.le _).mpr (h.disjoint j hj s p x ⟨(t _ _ _).mp hu.1,(eq _ hj _).mp hu.2⟩
    y ⟨(t _ _ _).mp hv.1,(eq _ hj _).mp hv.2⟩ he)

theorem Mixed.identifies (h : X.Mixed W b l) (g : Y.Mixed T b l)
    (m : X.Maps Y e.toLinearMap) (w : ∀ i ≤ l,W i ≤ (T i).comap e.toLinearMap) :
    X.Identifies Y e ∧ ∀ i ≤ l,(W i).map e.toLinearMap = T i := by
  obtain ⟨sf,sw⟩ := h.strict g m w
  refine ⟨fun s j x => ⟨?_,fun hx => m s j hx⟩,fun i hi => ?_⟩
  · intro hx
    obtain ⟨y,hy,he⟩ := sf s j x hx
    exact e.injective he ▸ hy
  rw [sw i hi,e.range,inf_top_eq]

end Flags

end SharpPeriods.Deligne
