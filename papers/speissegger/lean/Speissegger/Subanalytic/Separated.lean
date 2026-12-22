module

public import Speissegger.Subanalytic.Compression

@[expose] public section

/-! # The extension by one variable at a gap is a local algebra -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {w f g : X → ℝ}

theorem Graded.add_le {H : Gap K w} (h : Graded H f) (k : Graded H g)
    (hle : ∀ᶠ t in p.u, |g t| ≤ |f t|) : Graded H (f+g) := by
  rcases h.either with hh | hh
  · exact k.congr (hh.mono fun _ hz => by simp [hz])
  obtain ⟨l,hl⟩ := h.divided k hle
  refine (h.mul (((Profiled.const K w 1).add hl).graded H)).congr ?_
  filter_upwards [hh] with z hz
  change f z*(1+g z/f z) = f z+g z
  field_simp

theorem Graded.add {H : Gap K w} (h : Graded H f) (k : Graded H g) : Graded H (f+g) := by
  by_cases he : ∀ᶠ t in p.u, |g t| ≤ |f t|
  · exact h.add_le k he
  rw [add_comm]
  exact k.add_le h ((Ultrafilter.eventually_not.mpr he).mono fun _ ht => le_of_not_ge ht)

def Gap.extension (H : Gap K w) : Algebra p where
  mem := Graded H
  congr := Graded.congr
  const := Graded.const H
  add := Graded.add
  mul := Graded.mul
  div := Graded.div
  power hf q := (hf.choose_spec.absPower q).graded
  comp hf ht hF := by
    have hh := Profiled.pi fun i =>
      (hf i).choose_spec.profile (tendsto_pi_nhds.mp (ht.mono_left p.le) i)
    exact (hh.comp hF).graded H
  positive hf hp := hf.choose_spec.positive hp
  zero hf hz := by
    rcases hf.either with he | hn
    · exact he
    obtain ⟨x,he,hn⟩ := (hz.and (hn.filter_mono p.le)).exists
    exact (hn he).elim

theorem Gap.includes (h : Gap K w) (hf : K.mem f) : h.extension.mem f := Graded.base h hf

theorem Gap.member (h : Gap K w) : h.extension.mem w := by
  refine (Carries.mono h (K.const 1) 1).graded.congr (.of_forall fun x => ?_)
  simp [mon]

end Speissegger.Subanalytic
