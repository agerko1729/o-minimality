module

public import PeriodCartan.Coherent

@[expose] public section

/-!
# Localization followed by an invertible frame change
-/

namespace SharpPeriods.Proper

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Locally finite modules of homogeneous alternating forms
-/

section Degree

open Cartan
open scoped Classical

def forms (I R : Type*) [CommRing R] (d : ℕ) := Cartan.forms I R ⊓ homogeneous I R d

abbrev Ω (I R : Type*) [CommRing R] (d : ℕ) := ↥(forms I R d)

variable {I J R S : Type*} [CommRing R] [CommRing S] (d : ℕ)

theorem finite_words [Finite I] : {v : List I | v.length = d}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin d → I) → List I)).subset ?_
  intro v hv
  change v.length = d at hv
  subst d
  exact ⟨v.get,List.ofFn_get v⟩

def project : Ω I R d →ₗ[R] ((Fin d → I) → R) where
  toFun x f := x.val (List.ofFn f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_injective : Function.Injective (project (I := I) (R := R) d) := by
  intro x y h
  apply Subtype.ext
  funext v
  by_cases e : v.length = d
  · subst d
    have he := congrFun h v.get
    change x.val (List.ofFn v.get) = y.val (List.ofFn v.get) at he
    rwa [List.ofFn_get] at he
  · rw [x.2.2 _ e,y.2.2 _ e]

theorem finite_forms [Fintype I] [IsNoetherianRing R] : Module.Finite R (Ω I R d) :=
  Module.Finite.of_injective (project d) (project_injective d)

def transfer (f : R →+* S) : Form I R →+ Form I S :=
  Cartan.combine fun _ => f.toAddMonoidHom

theorem transfer_forms (f : R →+* S) {x : Form I R} (hx : x ∈ forms I R d) : transfer f x ∈ forms I S d :=
  ⟨fun u v i j => (congrArg f (hx.1 u v i j)).trans (map_neg ..),fun t ht => (congrArg f (hx.2 t ht)).trans (map_zero f)⟩

theorem pull_forms [Fintype I] (f : Cartan.Map I J R S) {x : Form I R} (hx : x ∈ forms I R d) :
    f.pull x ∈ forms J S d :=
  ⟨f.skew hx.1,fun t ht => f.degree _ t (fun u hu => hx.2 u (hu ▸ ht))⟩

def change (f : Cartan.Map I J R S) : Cartan.Map I J S S := ⟨RingHom.id _,f.matrix⟩

theorem pull_eq [Fintype I] (f : Cartan.Map I J R S) (x : Form I R) :
    f.pull x = (change f).pull (transfer f.ring x) := by
  funext t
  induction t generalizing x with
  | nil => rfl
  | cons j v ih =>
    rw [Map.pull_cons,Map.pull_cons]
    exact Finset.sum_congr rfl fun i _ => congrArg (f.matrix j i * ·) (ih (ins i x))

def Inverse [Fintype I] [Fintype J] (M : J → I → S) (N : I → J → S) :=
  (∀ i l, ∑ j, N i j * M j l = if i=l then 1 else 0) ∧
    (∀ j k, ∑ i, M j i * N i k = if j=k then 1 else 0)

def Reversible [Fintype I] [Fintype J] (f : Cartan.Map I J R S) := ∃ N, Inverse f.matrix N

theorem Reversible.reverse [Fintype I] [Fintype J] {f : Cartan.Map I J R S} (h : Reversible f) :
    ∃ g : Cartan.Map J I S S, g.compose (change f) = Cartan.Map.identity I S ∧
      (change f).compose g = Cartan.Map.identity J S := by
  obtain ⟨N,hn,hm⟩ := h
  refine ⟨⟨RingHom.id S,N⟩,?_,?_⟩
  · exact congrArg (Cartan.Map.mk (RingHom.id S)) (funext fun i => funext fun j => hn i j)
  · exact congrArg (Cartan.Map.mk (RingHom.id S)) (funext fun i => funext fun j => hm i j)

end Degree

/-!
## Extending and localizing alternating forms
-/

section Localize

open Cartan
open scoped Classical

variable {I J R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R)

def Lifts := ∀ y : S, ∃ (n : ℕ) (x : R), f x = (f q)^n * y

def Kills := ∀ x, f x = 0 → ∃ n : ℕ, q^n*x = 0

variable {f q}

theorem Lifts.eventual (h : Lifts f q) (y : S) : ∀ᶠ n : ℕ in atTop, ∃ x, f x = (f q)^n * y := by
  obtain ⟨a,b,hb⟩ := h y
  filter_upwards [eventually_ge_atTop a] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨q^m*b,by rw [map_mul,map_pow,hb,add_comm a m,pow_add,mul_assoc]⟩

theorem Kills.eventual (h : Kills f q) (x : R) : ∀ᶠ n : ℕ in atTop, f x = 0 → q^n*x = 0 := by
  by_cases e : f x = 0
  · obtain ⟨a,ha⟩ := h x e
    filter_upwards [eventually_ge_atTop a] with n hn _
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm a m,pow_add,mul_assoc,ha,mul_zero]
  · exact Eventually.of_forall fun _ h => (e h).elim

variable [Fintype I] {d : ℕ}

theorem Kills.vanish (h : Kills f q) (x : Ω I R d) (hx : transfer f x.val = 0) : ∃ n : ℕ, q^n • x = 0 := by
  obtain ⟨n,hn⟩ := ((finite_words d).eventually_all.mpr (fun t _ => h.eventual (x.val t))).exists
  refine ⟨n,Subtype.ext (funext fun t => ?_)⟩
  change q^n * x.val t = 0
  by_cases e : t.length=d
  · exact hn t e (congrFun hx t)
  · rw [x.2.2 _ e,mul_zero]

theorem Lifts.homogeneous (h : Lifts f q) (y : Ω I S d) :
    ∃ n : ℕ, ∃ x ∈ Cartan.homogeneous I R d, transfer f x = (f q)^n • y.val := by
  obtain ⟨n,hn⟩ := ((finite_words d).eventually_all.mpr (fun t _ => h.eventual (y.val t))).exists
  have he (t : List I) : ∃ x, (t.length ≠ d → x=0) ∧ f x = (f q)^n * y.val t := by
    by_cases ht : t.length = d
    · obtain ⟨x,hx⟩ := hn t ht
      exact ⟨x,fun k => (k ht).elim,hx⟩
    · exact ⟨0,fun _ => rfl,by rw [y.2.2 _ ht,map_zero,mul_zero]⟩
  choose x hx he using he
  exact ⟨n,x,hx,funext he⟩

theorem Kills.skew (h : Kills f q) {x : Form I R} (hx : x ∈ Cartan.homogeneous I R d)
    (ha : Skew (transfer f x)) : ∃ n : ℕ, Skew (q^n • x) := by
  let W := finite_words (I := I) d
  obtain ⟨n,hn⟩ := (W.eventually_all.mpr fun a _ => W.eventually_all.mpr fun b _ => h.eventual (x a + x b)).exists
  refine ⟨n,fun u v i j => ?_⟩
  let a := u ++ i::j::v
  let b := u ++ j::i::v
  have he : a.length = b.length := by simp [a,b]
  change q^n * x a = -(q^n * x b)
  rw [eq_neg_iff_add_eq_zero,← mul_add]
  by_cases h₁ : a.length = d
  · refine hn a h₁ b (he.symm.trans h₁) ?_
    rw [map_add,← eq_neg_iff_add_eq_zero]
    exact ha u v i j
  · rw [hx _ h₁,hx _ (ne_of_eq_of_ne he.symm h₁),add_zero,mul_zero]

theorem Lifts.alternating (h : Lifts f q) (hk : Kills f q) (y : Ω I S d) :
    ∃ (n : ℕ) (x : Ω I R d), transfer f x.val = (f q)^n • y.val := by
  obtain ⟨n,x,hx,he⟩ := h.homogeneous y
  obtain ⟨m,hm⟩ := hk.skew hx (he.symm ▸ (Cartan.forms I S).smul_mem _ y.2.1)
  refine ⟨m+n,⟨q^m • x,hm,(Cartan.homogeneous _ _ _).smul_mem _ hx⟩,?_⟩
  funext t
  change f (q^m * x t) = (f q)^(m+n) * y.val t
  have ht : f (x t) = (f q)^n * y.val t := congrFun he t
  rw [map_mul,map_pow,ht,pow_add,mul_assoc]

end Localize

/-!
## Localization followed by an invertible frame change
-/

section Inverse

open Cartan
open scoped Classical

variable {I J R S : Type*} [Fintype I] [Fintype J] [CommRing R] [CommRing S] {P : Cartan.Map I J R S}
  (h : Reversible P) {d : ℕ} {q : R}

include h in
theorem Reversible.vanish (hk : Kills P.ring q) (x : Ω I R d) (hx : P.pull x.val = 0) :
    ∃ n : ℕ, q^n • x = 0 := by
  obtain ⟨g,hg,_⟩ := h.reverse
  have he := congrArg g.pull hx
  rw [pull_eq P,Cartan.Map.composition,hg,Cartan.Map.identity_pull,map_zero] at he
  exact hk.vanish x he

include h in
theorem Reversible.lift (hf : Lifts P.ring q) (hk : Kills P.ring q) (y : Ω J S d) :
    ∃ (n : ℕ) (x : Ω I R d), P.pull x.val = (P.ring q)^n • y.val := by
  obtain ⟨g,_,hg⟩ := h.reverse
  obtain ⟨n,x,hx⟩ := hf.alternating hk (⟨g.pull y.val,pull_forms d g y.2⟩ : Ω I S d)
  refine ⟨n,x,?_⟩
  rw [pull_eq,hx,Map.pull_smul]
  change (P.ring q)^n • (change P).pull (g.pull y.val) = _
  rw [Map.composition,hg,Map.identity_pull]

theorem inverse_descent {T : Type*} [CommRing T] (f : T →+* S) (hf : Function.Injective f)
    {M : J → I → T} {N : I → J → T} (hn : Inverse (fun i j => f (M i j)) (fun i j => f (N i j))) :
    Inverse M N := by
  refine ⟨fun i j => hf ?_,fun i j => hf ?_⟩
  · simpa only [map_sum,map_mul,apply_ite f,map_one,map_zero] using hn.1 i j
  · simpa only [map_sum,map_mul,apply_ite f,map_one,map_zero] using hn.2 i j

end Inverse

end
end SharpPeriods.Proper
