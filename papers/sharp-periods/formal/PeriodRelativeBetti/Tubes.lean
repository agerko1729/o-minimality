module

public import PeriodRelativeBetti.Rule

@[expose] public section

/-!
# Restricting cohomology of a total pair to its fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport TopologicalSpace

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)

abbrev part (U : Set S) := {z : F.bundle.total U | z.val.2 ∈ F.bundle.boundary z.val.1}
abbrev tube (U : Set S) := Cycles.Transport.pair (F.part U)

variable {U W : Set S} {x y : S}

def enlarge (h : U ⊆ W) : F.tube U ⟶ F.tube W :=
  ofMap ⟨fun z => ⟨z.val,h z.2.1,z.2.2⟩,continuous_subtype_val.subtype_mk _⟩ (fun _ hz => hz)

def tubes : Opens S ⥤ TopPair.{0} where
  obj U := F.tube U
  map f := F.enlarge (leOfHom f)
  map_id _ := by apply pair_ext;ext z;rfl
  map_comp _ _ := by apply pair_ext;ext z;rfl

def ins (hx : x ∈ U) : F.bundle.fiber x ⟶ F.tube U :=
  ofMap ⟨fun z => ⟨(x,z.val),hx,z.2⟩,(continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    (fun _ hz => hz)

def insert (hx : x ∈ U) : F.pair x ⟶ F.tube U := (F.iso x).hom ≫ F.ins hx

theorem insert_enlarge (hx : x ∈ U) (h : U ⊆ W) : F.insert hx ≫ F.enlarge h = F.insert (h hx) := by
  unfold insert
  rw [Category.assoc, show F.ins hx ≫ F.enlarge h = F.ins (h hx) by apply pair_ext;ext z;rfl]

def pathMap (γ : Path x y) (hγ : ∀ i, γ i ∈ U) : F.bundle.pull γ ⟶ F.tube U :=
  ofMap ⟨fun z => ⟨(γ z.val.1,z.val.2),hγ _,z.2⟩,by fun_prop⟩ (fun _ hz => hz)

theorem insert_path (γ : Path x y) (hγ : ∀ i, γ i ∈ U) (i : unitInterval)
    {s : S} (he : γ i = s) (hs : s ∈ U) :
    F.bundle.includeAt γ i he ≫ F.pathMap γ hγ = F.ins hs := by
  subst s
  apply pair_ext
  ext z
  rfl

theorem common_image (k : ℕ) (γ : Path x y) (hγ : ∀ i, γ i ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (a : F.hom k x) (b : F.hom k y) (h : F.Travels k γ a b) :
    (singular k).map (F.insert hx) a = (singular k).map (F.insert hy) b := by
  unfold insert
  rw [← F.insert_path γ hγ 0 γ.source hx,← F.insert_path γ hγ 1 γ.target hy]
  simp only [Functor.map_comp]
  exact congrArg ((singular k).map (F.pathMap γ hγ)) h

def trace (k : ℕ) (U : Set S) : Cohomology (F.tube U) k →ₗ[ℂ] ∀ s, F.V k s :=
  LinearMap.pi fun x => if h : x ∈ U then pull k (F.insert h) else 0

theorem trace_at (k : ℕ) (hx : x ∈ U) (a : Cohomology (F.tube U) k) :
    F.trace k U a x = pull k (F.insert hx) a := by simp [trace,hx]

theorem trace_flat (k : ℕ) (U : Set S) (a : Cohomology (F.tube U) k) :
    F.Flat k U (F.trace k U a) := by
  intro x y γ hγ v w h
  have hx : x ∈ U := by simpa using hγ 0
  have hy : y ∈ U := by simpa using hγ 1
  rw [F.trace_at k hx,F.trace_at k hy]
  exact congrArg a (F.common_image k γ hγ hx hy v w h)

def restrictTo (k : ℕ) (U : Opens S) :
    Cohomology (F.tube U) k →ₗ[ℂ] (F.rule k).sections U :=
  (F.trace k U).codRestrict _ fun a =>
    ⟨fun x hx => ⟨U,U.2.mem_nhds hx,F.trace_flat k U a⟩,fun x hx => by simp [trace,hx]⟩

theorem restrict_value (k : ℕ) (U : Opens S) (hx : x ∈ U) (a : Cohomology (F.tube U) k) :
    (F.restrictTo k U a).val x = pull k (F.insert hx) a := F.trace_at k hx a

theorem restrict_natural (k : ℕ) (L M : Opens S) (h : L ≤ M) (a : Cohomology (F.tube M) k) :
    F.restrictTo k L (pull k (F.enlarge h) a) = (F.rule k).res h (F.restrictTo k M a) := by
  refine (F.rule k).ext fun _ hx => ?_
  rw [(F.rule k).res_eq h _ hx,F.restrict_value k L hx,F.restrict_value k M (h hx)]
  unfold pull
  rw [← F.insert_enlarge hx h,Functor.map_comp]
  rfl

end Family

end SharpPeriods.RelativeBetti
