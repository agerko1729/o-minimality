module

public import PeriodPureGerms.Gluing

@[expose] public section

/-! # Naturality on ordinary integral and complex Betti cohomology -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureGerms
open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

variable (p:C(Y,X))
abbrev hom:P Y⟶P X:=ofMap p fun _ h=>h
abbrev map (n:ℕ):V X n →ₗ[ℂ] V Y n:=RelativeBetti.pull n (hom p)

theorem read {n:ℕ}{f:Raw X n}{u:V X n}(h:Reads f u):Reads (pull p f) (map p n u):=by
  have e:extend (pull p f)=(extend f).comp (mapping p n):=by
    apply ext_atoms
    intro σ;rw [extend_atom,LinearMap.comp_apply,mapping_atom,extend_atom];rfl
  intro c z t
  rw [e,LinearMap.comp_apply]
  exact h _ _ (t.map (hom p))

theorem integral {n:ℕ}{u:V X n}(h:u∈RelativeBetti.lattice (P X) n):map p n u∈RelativeBetti.lattice (P Y) n:=by
  obtain ⟨f,a,b⟩:=exists_integral h
  exact (lattice_iff _).mpr ⟨_,read p a,fun σ=>b (p.comp σ)⟩

theorem real (u:V X 1):map p 1 (conjugation X 1 u)=conjugation Y 1 (map p 1 u):=by
  obtain ⟨f,h⟩:=exists_rep u
  exact unique (read p (h.post conj)) ((read p h).post conj)

theorem Near.map {y:Y}(h:Near f (p y) a):Near (pull p f) y (a ∘ p):=by
  obtain ⟨U,k,l⟩:=h
  exact ⟨_,p.continuous.continuousAt.preimage_mem_nhds k,fun σ s=>l (p.comp σ) s⟩

abbrev Part (U:Set X):=TopCat.of ↥U
abbrev i (U:Set X):C(Part U,X):=incl U
abbrev cut (U:Set X) (n:ℕ):=map (i U) n
abbrev raw (U:Set X){n:ℕ}(f:Raw X n):=pull (i U) f

def lift {n:ℕ}(σ:Simp X n)(h:σ∈within U n):Simp (Part U) n:=⟨fun x=>⟨σ x,h x⟩,σ.continuous.subtype_mk h⟩
def up {n:ℕ}(f:Raw (Part U) n) : Raw X n:=fun σ=>if h:σ∈within U n then f (lift σ h) else 0

@[simp] theorem raw_up {n:ℕ}(f:Raw (Part U) n):raw U (up f)=f:=by
  funext σ
  have k:(i U).comp σ∈within U n:=fun x=>(σ x).prop
  change up f ((i U).comp σ)=_
  rw [up,dite_eq_left k]
  rfl

def ClosedIn (U:Set X) (f:Raw X 1):=∀σ∈within U 2,diff f σ=0

theorem closed_iff : ClosedIn U f ↔diff (raw U f)=0:=
  ⟨fun h=>funext fun σ=>h ((i U).comp σ) fun j=>(σ j).prop,fun h σ t=>congrFun h (lift σ t)⟩

theorem pulls (h:ClosedIn U f)(t:∀x∈U,Near f x a):Pulls f a U:=by
  have e:raw U f=delta (a ∘ i U):=coincide (closed_iff.mp h) (coboundary _).closed
    (fun x=>((t x x.prop).map (i U)).agree ⟨univ,univ_mem,fun _ _=>rfl⟩)
  exact fun σ k=>congrFun e (lift σ k)

end SharpPeriods.PureGerms
