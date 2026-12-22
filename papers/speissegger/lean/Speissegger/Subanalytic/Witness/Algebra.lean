module

public import Speissegger.Subanalytic.Witness.Place
public import Speissegger.Subanalytic.Cuts

/-!
# Pulling back the base algebra

Only agreement on the lifted coarse filter is required. The projection
identity ensures that a convergent lifted tuple of base functions
already has the corresponding limit on the original coarse filter.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Witness


def Pulled (K : Algebra p) (v : X → ℝ) (g : X × ℝ → ℝ) :=
  ∃ f, K.mem f ∧ g =ᶠ[(place K v).l] f ∘ Prod.fst

namespace Pulled
variable {F G : X × ℝ → ℝ}

lemma basic (hf : K.mem f) : Pulled K v (f ∘ Prod.fst) := ⟨f,hf,.rfl⟩

lemma congr (hf : Pulled K v F) (he : F =ᶠ[(place K v).l] G) : Pulled K v G := by
  obtain ⟨f,hf,h⟩ := hf
  exact ⟨f,hf,he.symm.trans h⟩

lemma add (hf : Pulled K v F) (hg : Pulled K v G) : Pulled K v (F+G) := by
  obtain ⟨f,hf,h⟩ := hf
  obtain ⟨g,hg,h'⟩ := hg
  exact ⟨f+g,K.add hf hg,h.add h'⟩

lemma mul (hf : Pulled K v F) (hg : Pulled K v G) : Pulled K v (F*G) := by
  obtain ⟨f,hf,h⟩ := hf
  obtain ⟨g,hg,h'⟩ := hg
  exact ⟨f*g,K.mul hf hg,h.mul h'⟩

lemma div (hf : Pulled K v F) (hg : Pulled K v G) : Pulled K v (F/G) := by
  obtain ⟨f,hf,h⟩ := hf
  obtain ⟨g,hg,h'⟩ := hg
  exact ⟨f/g,K.div hf hg,h.div h'⟩

lemma power (hf : Pulled K v F) (q : ℚ) : Pulled K v (fun x => |F x| ^ (q:ℝ)) := by
  obtain ⟨f,hf,h⟩ := hf
  exact ⟨_,K.power hf q,h.mono fun _ he => congrArg (fun a => |a| ^ (q:ℝ)) he⟩

lemma comp {ι : Type} [Fintype ι] {F : X × ℝ → ι → ℝ} {a : ι → ℝ} {φ : (ι → ℝ) → ℝ}
    (hf : ∀ i, Pulled K v (fun x => F x i)) (ht : Tendsto F (place K v).l (𝓝 a))
    (hφ : AnalyticAt ℝ φ a) : Pulled K v (φ ∘ F) := by
  choose g hg he using hf
  let m := fun x i => g i x
  have he' : F =ᶠ[(place K v).l] m ∘ Prod.fst := (eventually_all.mpr he).mono fun _ hx => funext hx
  have ht' : Tendsto m p.l (𝓝 a) := by
    rw [← project K v,tendsto_map'_iff]
    exact ht.congr' he'
  exact ⟨φ ∘ m,K.comp hg ht' hφ,he'.mono fun _ h => congrArg φ h⟩

lemma positive (hf : Pulled K v F) (hp : ∀ᶠ z : X × ℝ in (place K v).u, 0 < F z) :
    ∀ᶠ z in (place K v).l, 0 < F z := by
  obtain ⟨f,hf,he⟩ := hf
  have h : ∀ᶠ z : X × ℝ in (place K v).u, 0 < f z.1 := by
    filter_upwards [hp,he.filter_mono (place K v).le] with z hp he
    rw [he] at hp
    exact hp
  filter_upwards [he,(proj K v).eventually (K.positive hf (actual.mp h))] with z he hh
  exact he.symm ▸ hh

lemma zero (hf : Pulled K v F) (hp : F =ᶠ[(place K v).u] 0) : F =ᶠ[(place K v).l] 0 := by
  obtain ⟨f,hf,he⟩ := hf
  have h : ∀ᶠ z : X × ℝ in (place K v).u, f z.1 = 0 := (he.filter_mono (place K v).le).symm.trans hp
  exact he.trans ((proj K v).eventually (K.zero hf (actual.mp h)))

end Pulled

def pull (K : Algebra p) (v : X → ℝ) : Algebra (place K v) where
  mem := Pulled K v
  congr := Pulled.congr
  const c := Pulled.basic (K.const c)
  add := Pulled.add
  mul := Pulled.mul
  div := Pulled.div
  power := Pulled.power
  comp := Pulled.comp
  positive := Pulled.positive
  zero := Pulled.zero

theorem cuts (K : Algebra p) (v : X → ℝ) : Cuts (pull K v) Prod.snd where
  below := by
    rintro g ⟨f,hf,he⟩ hh
    have h : ∀ᶠ z : X × ℝ in (place K v).u, z.2 < f z.1 := by
      filter_upwards [hh,he.filter_mono (place K v).le] with z hh he
      rw [he] at hh
      exact hh
    filter_upwards [he,above hf (actual.mp h)] with z he hh
    exact he.symm ▸ hh
  above := by
    rintro g ⟨f,hf,he⟩ hh
    have h : ∀ᶠ z : X × ℝ in (place K v).u, f z.1 < z.2 := by
      filter_upwards [hh,he.filter_mono (place K v).le] with z hh he
      rw [he] at hh
      exact hh
    filter_upwards [he,below hf (actual.mp h)] with z he hh
    exact he.symm ▸ hh

theorem distinct (h : ∀ f, K.mem f → ¬v =ᶠ[p.u] f) :
    ∀ g, (pull K v).mem g → ¬ Prod.snd =ᶠ[(place K v).u] g := by
  rintro g ⟨f,hf,hg⟩ he
  exact h f hf (actual.mp (he.trans (hg.filter_mono (place K v).le)))

end Witness
end Speissegger.Subanalytic
