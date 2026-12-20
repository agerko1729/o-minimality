module

public import PeriodBoundarySpreadUnion.Theorem

@[expose] public section

/-!
# Reduction and semilinear invariance of the surviving component condition
-/

namespace SharpPeriods.BoundarySupport

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Keeping only components generically outside the relative marking
-/

section d57support

open scoped Classical
variable {R S:Type}[CommRing R][CommRing S]
/-- Minimal primes meeting the complement of a closed subset. -/
abbrev OpenParts (V:Ideal R):={p:BoundaryBranches.Index R//¬ V≤p.val}
abbrev ideal (V:Ideal R):=⨅p:OpenParts V,p.val.val
abbrev support (V:Ideal R):=R⧸ideal V

def Clean (V:Ideal R):Prop:=∀p∈minimalPrimes R, ¬ V≤p

theorem includes {V p:Ideal R}[p.IsPrime](h:¬ V≤p):ideal V≤p:=by
  obtain ⟨q,hq,hp⟩:=Ideal.exists_minimalPrimes_le (I:=(⊥:Ideal R)) (J:=p) bot_le
  exact (iInf_le _ (⟨⟨q,hq⟩,fun t=>h (t.trans hp)⟩:OpenParts V)).trans hp

/-- Every surviving component is generically outside the marking. -/
theorem clean [IsNoetherianRing R](V:Ideal R):Clean (V.map (Ideal.Quotient.mk (ideal V))):=by
  intro p hp
  have hi:=hp.isPrime
  let f:=Ideal.Quotient.mk (ideal V)
  let q:=p.comap f
  have hq:q∈(ideal V).minimalPrimes:=by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨_,hp,rfl⟩
  let _ := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  have:=hq.isPrime
  obtain ⟨i,ht⟩:=BoundaryUnion.contains _ q hq.1.2
  have h':q ≤ i.val.val:=hq.2 ⟨i.val.prop.isPrime,iInf_le _ i⟩ ht
  exact fun e=>i.prop ((Ideal.map_le_iff_le_comap.mp e).trans h')

theorem below [Algebra R S][Module.Flat R S](p:Ideal S)(h:p∈minimalPrimes S):
    p.under R∈minimalPrimes R:=by
  have:=h.isPrime
  have :Algebra.HasGoingDown R S:=Algebra.HasGoingDown.of_flat
  refine ⟨⟨inferInstance,bot_le⟩,?_⟩
  intro q hq a
  have:=hq.1
  obtain ⟨v,hv,hv',hb⟩:=Ideal.exists_ideal_le_liesOver_of_le p a
  have e:p=v:=le_antisymm (h.2 ⟨hv',bot_le⟩ hv) hv
  exact (e ▸ hb.over.symm.le)

theorem Clean.flat [Algebra R S][Module.Flat R S]{V:Ideal R}(h:Clean V):
    Clean (V.map (algebraMap R S)):=fun p hp k=>h _ (below p hp) (Ideal.map_le_iff_le_comap.mp k)

end d57support

/-!
## Surjective maps preserving all components off the marking
-/

section d57rat

open scoped Classical
variable {R S:Type}[CommRing R][CommRing S]
open BoundaryPoints (Line)
variable {E:Type}[Field E][Algebra E R][Algebra E S]
variable (E) in
def Off (V:Ideal R):Prop:=∀p∈minimalPrimes R, (¬ V≤p) → Line E (R⧸p)

theorem good {V:Ideal R}(h:Off E V)(c:Clean V):BoundaryBranches.Good E R V:=
  fun p hp=>⟨h p hp (c p hp),c p hp⟩

variable (f:R→ₐ[E]S)(hf:Surjective f)

include hf in
def residue (p:Ideal S):(R⧸(p.comap f)) ≃ₐ[E] (S⧸p):=by
  let a:=(Ideal.Quotient.mkₐ E p).comp f
  have e (z:R):a z=0 ↔ z∈p.comap f:=Ideal.Quotient.eq_zero_iff_mem
  let b:=Ideal.Quotient.liftₐ (p.comap f) a (fun z h=>(e z).mpr h)
  refine AlgEquiv.ofBijective b ⟨?_,?_⟩
  · intro x y ht
    obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr ((e _).mp ((map_sub a x y).trans (sub_eq_zero.mpr ht)))
  intro v
  obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective v
  obtain ⟨z,rfl⟩:=hf r
  exact ⟨Ideal.Quotient.mk _ z,rfl⟩

def Within (V:Ideal R):Prop:=∀p:Ideal R,p.IsPrime→(¬ V≤p)→ RingHom.ker f≤p

variable {V:Ideal R}(hk:Within f V)
include hf hk

theorem pull_min {p:Ideal S}(hp:p∈minimalPrimes S)(ha:¬ V.map f≤p):p.comap f∈minimalPrimes R:=by
  have:=hp.isPrime
  have t:=Ideal.minimalPrimes_comap_of_surjective (f:=f.toRingHom) hf hp
  refine ⟨⟨t.1.1,bot_le⟩,fun q hq e=>?_⟩
  apply t.2 _ e
  exact ⟨hq.1,hk _ hq.1 (fun h=>ha (Ideal.map_le_iff_le_comap.mpr (h.trans e)))⟩

theorem push_min {p:Ideal R}(hp:p∈minimalPrimes R)(ha:¬ V≤p):
    p.map f∈minimalPrimes S ∧ (p.map f).comap f=p:=by
  have:=hp.isPrime
  have h:=hk p hp.isPrime ha
  have e:(p.map f).comap f=p:=(Ideal.comap_map_of_surjective' f hf p).trans (sup_eq_left.mpr h)
  refine ⟨⟨⟨Ideal.map_isPrime_of_surjective hf h,bot_le⟩,fun q hq hle=>?_⟩,e⟩
  have:=hq.1
  apply Ideal.map_le_iff_le_comap.mpr
  exact hp.2 ⟨inferInstance,bot_le⟩ ((Ideal.comap_mono hle).trans e.le)

theorem off_iff:Off E (V.map f) ↔ Off E V:=by
  constructor
  · intro h p hp v
    obtain ⟨a,b⟩:=push_min f hf hk hp v
    have t:=h _ a (fun q=>v ((Ideal.map_le_iff_le_comap.mp q).trans b.le))
    let g:=(residue f hf (p.map f)).symm.trans (Ideal.quotientEquivAlgOfEq E b)
    exact t.transfer (RingEquiv.refl E) g.toRingEquiv g.commutes
  intro h p hp v
  have t:=h _ (pull_min f hf hk hp v) (mt Ideal.map_le_iff_le_comap.mpr v)
  let g:=residue f hf p
  exact t.transfer (RingEquiv.refl E) g.toRingEquiv g.commutes

end d57rat

/-!
## Reduction and semilinear invariance of the surviving component condition
-/

section d57red

open scoped Classical
variable {R S:Type}[CommRing R][CommRing S]
open BoundaryPoints (Line)
variable {E:Type}[Field E][Algebra E R][Algebra E S]
variable (f:R→ₐ[E]S)(hf:Surjective f)
include hf in
theorem Clean.descend {I:Ideal R}(hc:Clean I)(ht:Within f ⊤):Clean (I.map f):=by
  intro p hp h
  have hn: ¬ (⊤:Ideal R).map f ≤ p:=by rw [Ideal.map_top];exact fun a=>hp.isPrime.ne_top (top_unique a)
  exact hc _ (pull_min f hf ht hp hn) (Ideal.map_le_iff_le_comap.mp h)

theorem injective_within (hi:Injective f)(I:Ideal R):Within f I:=
  fun p _ _ _ hv=>(hi (hv.trans (map_zero f).symm)) ▸ p.zero_mem

variable (E R)
abbrev red := R⧸(⊥:Ideal R).radical
abbrev project :R→ₐ[E]red R:=Ideal.Quotient.mkₐ E _
theorem reduce (I:Ideal R):Within (project R E) I:=by
  intro p hp _ v hv
  exact ((Ideal.radical_mono bot_le).trans (Ideal.IsPrime.radical hp).le) (Ideal.Quotient.eq_zero_iff_mem.mp hv)

theorem off_reduce (I:Ideal R):Off E (I.map (project R E)) ↔ Off E I:=
  off_iff _ Ideal.Quotient.mk_surjective (reduce R E I)

theorem clean_reduce (I:Ideal R)(h:Clean I):Clean (I.map (project R E)):=
  Clean.descend (project R E) Ideal.Quotient.mk_surjective h (reduce R E ⊤)

variable {E R}{F L:Type}[Field F][CommRing L][Algebra F L]
  {H:Ideal R}(g:Off E H)(a:E≃+*F)(b:R≃+*L)
  (h:∀x,b (algebraMap E R x)=algebraMap F L (a x))

include g h in
theorem Off.transfer:Off F (H.map b.toRingHom):=by
  intro p hp ht
  let q:=p.comap b.toRingHom
  have hq:q∈minimalPrimes R:=by
    have v:=Ideal.minimalPrimes_comap_of_surjective (f:=b.toRingHom) b.surjective hp
    rw [Ideal.comap_bot_of_injective b.toRingHom b.injective] at v
    exact v
  let w:=Ideal.quotientEquiv q p b (Ideal.map_comap_of_surjective b.toRingHom b.surjective p).symm
  refine (g q hq (mt Ideal.map_le_iff_le_comap.mpr ht)).transfer a w (fun x=>?_ )
  dsimp only [w]
  erw [←Ideal.Quotient.mk_algebraMap E q,Ideal.quotientEquiv_mk,h,Ideal.Quotient.mk_algebraMap]

end d57red

end
end SharpPeriods.BoundarySupport
