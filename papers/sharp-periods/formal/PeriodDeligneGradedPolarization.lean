module

public import PeriodDelignePolarizedSub

@[expose] public section

/-! # Integral polarizations of the zero and Tate grades -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedPolarization
open Hodge Hodge.Decomposition RationalHodge PureDegeneration DeligneGeometry DeligneEffective
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {u:Full P} (M:Mixed L)

def Polarizable (k:ℕ) := Nonempty (Polarized (M.gr_full k) k (M.grF k))
def All := ∀k,Polarizable M k

theorem unchanged (k:ℕ) (e:M.W k=M.prev k) : Polarizable M k := by
  have : Subsingleton (M.gr k) := by
    apply _root_.subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v,rfl⟩ := (low (M.prev k) (M.W k)).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (e.le v.prop)
  exact ⟨PureDegeneration.empty ..⟩

theorem neutral (e:Effective M) : Polarizable M 0 := by
  apply diagonal_polarized _ _ 0
  intro p
  split
  · rw [Mixed.grF,show M.F p=⊤ from top_unique (e.zero.ge.trans (M.down ‹_›)),
      Submodule.comap_top,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  apply bot_unique
  rintro _ ⟨v,h,rfl⟩
  have w : v.val∈M.flags.flag false p ⊓ M.W 0 := ⟨h,v.prop⟩
  rw [e.neutral M false (show 0<p by omega)] at w
  rw [show v=0 from Subtype.ext w,map_zero]
  exact Submodule.zero_mem _

theorem immediate (e:Effective M) (b:M.W 0=⊤) : All M := by
  rintro (_|k)
  · exact neutral M e
  exact unchanged M _ (le_antisymm (le_top.trans (b.ge.trans (M.up (by omega)))) (M.up (by omega)))

end SharpPeriods.DeligneGradedPolarization


end

/-! ## A graded restriction to a pure comparison space -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedPolarization
open Hodge Hodge.Decomposition RationalHodge PureDegeneration DeligneGeometry DeligneEffective
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {u:Full P} (M:Mixed L)

variable {k:ℕ} {G:ℤ→Submodule ℂ U} (A:Polarized u k G)
    (f:V→ₗ[ℂ]U) (q:M.prev k≤f.ker)

def induced : M.gr k→ₗ[ℂ]U :=
  (low _ _).liftQ (f.comp (M.W k).subtype) (fun _ h => q h)
theorem apply (v:M.W k) : induced M f q (M.pr k v)=f v.val := rfl

include q in
theorem inherits (a:M.W k ⊓ f.ker≤M.prev k) (r:MapsTo f L (fractions P))
    (s:∀p,M.F p ⊓ M.W k≤(G p).comap f) :
    ∃(B:Polarized (M.gr_full k) k (M.grF k)) (n:ℕ),0<n ∧
      ∀x y:M.W k,B.H.B (M.pr k x) (M.pr k y)=n • A.H.B (f x.val) (f y.val) := by
  let g := induced M f q
  have i : Injective g := LinearMap.ker_eq_bot.mp (bot_unique (by
    intro x hx
    obtain ⟨v,rfl⟩ := (low _ _).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (a ⟨v.prop,hx⟩)))
  have e : DelignePolarizedSub.Embeds A g (M.gr_full k) (M.grF k) :=
    ⟨(M.pure k).opposed false,i,by rintro _ ⟨x,h,rfl⟩;exact r h,
      by rintro p _ ⟨x,h,rfl⟩;exact s p ⟨h,x.prop⟩⟩
  obtain ⟨B,n,t,_,_,j⟩ := e.polarized
  exact ⟨B,n,t,fun x y => j _ _⟩

theorem highest {N:Mixed P} (x:M.Maps N f) (u:M.prev k=f.ker)
    (h:Nonempty (Polarized N.full k N.F)) : Polarizable M k :=
  let ⟨B,_,_,_⟩ := inherits M h.some f u.le (inf_le_right.trans u.ge) x.rational
    (fun p => inf_le_left.trans (x.hodge p))
  ⟨B⟩

end SharpPeriods.DeligneGradedPolarization


end

/-! ## Integrality is inherited up to a positive integer factor -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedPolarization
open Hodge Hodge.Decomposition RationalHodge PureDegeneration DeligneGeometry DeligneEffective
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {u:Full P} (M:Mixed L)

structure Claims : Prop where
  neutral : ∀ {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} (M:Mixed L), Effective M → Polarizable M 0
  top : ∀{V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {u:Full P} (M:Mixed L) {k:ℕ} {G:ℤ→Submodule ℂ U} (A:Polarized u k G)
    (f:V→ₗ[ℂ]U),M.prev k≤f.ker → M.W k ⊓ f.ker≤M.prev k → MapsTo f L (fractions P) →
    (∀p,M.F p ⊓ M.W k≤(G p).comap f) →
    ∃(B:Polarized (M.gr_full k) k (M.grF k)) (n:ℕ),0<n ∧
      ∀x y:M.W k,B.H.B (M.pr k x) (M.pr k y)=n • A.H.B (f x.val) (f y.val)
theorem verified : Claims := ⟨@neutral,@inherits⟩

end SharpPeriods.DeligneGradedPolarization
