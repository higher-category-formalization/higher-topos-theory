module

public import HigherToposTheory.Chapter7.StrictLocalLifting
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Finite-parameter refinement of hypercovers

Let `(C, J)` be a small site, `X : C`, and `p : U ⟶ yX` a strict local acyclic fibration of
simplicial presheaves (for instance a hypercover), where `yX` is the representable presheaf
viewed as a degreewise discrete simplicial presheaf. Let `f : F ⟶ G` be a strict local acyclic
fibration and `i : K ⟶ L` a monomorphism of simplicial sets with `L` finite. A commutative square
```
U ⊗ K ──top──→ F
  │            │ f
U ⊗ L ──bot──→ G
```
(tensors objectwise, `presheafTensor`) is the input of the strict refinement lemma of
[Dugger–Hollander–Isaksen, Proposition 5.1](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/DHI.pdf#page=13)
used in the hypercover description of the shape in
[HTT Example 7.1.6.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733)
(April 2017, printed p. 715) via
[Hoyois, *Higher Galois theory*, §5](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13).

## Main results

- `refinementObject`: the pullback `B = U ×_{F^K ×_{G^K} G^L} F^L` of the square, formed in
  simplicial presheaves with Mathlib's internal hom of simplicial sets.
- `strictLocalAcyclic_refinementProj`: `B ⟶ U` is a strict local acyclic fibration. Its
  boundary lifting problems are the lifting problems of `f` against the finite pushout-product
  `∂Δ[n] ⊗ L ∪ Δ[n] ⊗ K ⟶ Δ[n] ⊗ L` (`StrictLocalLifting.localLift_finite_mono`).
- `strictLocalAcyclic_refinementProj_comp`: hence `B ⟶ U ⟶ yX` is strict local acyclic.
- `liftOfMap`, `liftOfMap_spec`: any map `W ⟶ B` gives a refinement `W ⟶ U` and a map `W ⊗ L ⟶ F`
  solving the square on the nose.
- `refinement_local`: both statements together, unconditionally.
- `exists_split_refinement`: the DHI refinement, assuming `HasSplitResolutions J X`.

## Boundary

The construction of a split representable hypercover mapping to a given strict local acyclic
fibration over `yX` (DHI §5, the cell-by-cell resolution in steps 2–3 of Hub #4070) is not
proved in this module. It is the explicit hypothesis `HasSplitResolutions J X` of
`exists_split_refinement`, discharged for every small site in
`HigherToposTheory/Chapter7/SplitHypercoverResolution.lean`
(`SplitHypercoverResolution.hasSplitResolutions`). Everything else in the refinement lemma is proved, at full
generality: arbitrary small site, arbitrary `U`, `F`, `G`, finite monomorphism `K ⟶ L`.

This follows the sketch on Hub #4070.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace HigherToposTheory.HypercoverFiniteRefinement

open StrictLocalLifting

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)


/-! ### Currying with the parameter on the right -/

section Curry

variable {A A' K L X Y : SSet.{u}}

/-- Curry a map `A ⊗ L ⟶ X` (parameter on the right, as in `presheafTensor`). -/
def rcurry (φ : A ⊗ L ⟶ X) : A ⟶ (ihom L).obj X := curry ((β_ L A).hom ≫ φ)

/-- Uncurry to a map `A ⊗ L ⟶ X`. -/
def runcurry (ψ : A ⟶ (ihom L).obj X) : A ⊗ L ⟶ X := (β_ A L).hom ≫ uncurry ψ

@[simp] theorem runcurry_rcurry (φ : A ⊗ L ⟶ X) : runcurry (rcurry φ) = φ := by
  simp [runcurry, rcurry]

@[simp] theorem rcurry_runcurry (ψ : A ⟶ (ihom L).obj X) : rcurry (runcurry ψ) = ψ := by
  simp [runcurry, rcurry]

theorem runcurry_injective : Function.Injective (runcurry : (A ⟶ (ihom L).obj X) → _) :=
  fun a b h => by simpa using congrArg rcurry h

theorem runcurry_comp_left (g : A' ⟶ A) (ψ : A ⟶ (ihom L).obj X) :
    runcurry (g ≫ ψ) = (g ▷ L) ≫ runcurry ψ := by
  simp [runcurry, uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

theorem runcurry_comp_ihom (ψ : A ⟶ (ihom L).obj X) (h : X ⟶ Y) :
    runcurry (ψ ≫ (ihom L).map h) = runcurry ψ ≫ h := by
  simp [runcurry, uncurry_natural_right]

theorem runcurry_comp_pre (ψ : A ⟶ (ihom L).obj X) (i : K ⟶ L) :
    runcurry (ψ ≫ (pre i).app X) = (A ◁ i) ≫ runcurry ψ := by
  simp [runcurry, uncurry_pre_app, BraidedCategory.braiding_naturality_right_assoc]

end Curry

/-! ### The pullback-cotensor object -/

section Refinement

variable {U F G : Cᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}} (i : K ⟶ L) (f : F ⟶ G)

/-- The adjunct `U ⟶ F^K` of a map `U ⊗ K ⟶ F`. -/
def flat (φ : presheafTensor U K ⟶ F) : U ⟶ F ⋙ ihom K where
  app T := rcurry (show U.obj T ⊗ K ⟶ F.obj T from φ.app T)
  naturality T V g := by
    apply runcurry_injective
    change runcurry (U.map g ≫ rcurry (show U.obj V ⊗ K ⟶ F.obj V from φ.app V)) =
      runcurry (rcurry (show U.obj T ⊗ K ⟶ F.obj T from φ.app T) ≫ (ihom K).map (F.map g))
    rw [runcurry_comp_ihom, runcurry_comp_left, runcurry_rcurry, runcurry_rcurry]
    exact φ.naturality g

theorem runcurry_flat_app (φ : presheafTensor U K ⟶ F) (T : Cᵒᵖ) :
    runcurry ((flat φ).app T) = φ.app T :=
  runcurry_rcurry _

/-- A component of a map out of an objectwise tensor, typed as a map out of `U(T) ⊗ K`. -/
def tensorApp (φ : presheafTensor U K ⟶ F) (T : Cᵒᵖ) : U.obj T ⊗ K ⟶ F.obj T := φ.app T

theorem tensorApp_naturality (φ : presheafTensor U K ⟶ F) {T V : Cᵒᵖ} (g : T ⟶ V) :
    (U.map g ▷ K) ≫ tensorApp φ V = tensorApp φ T ≫ F.map g :=
  φ.naturality g

theorem runcurry_flat_app' (φ : presheafTensor U K ⟶ F) (T : Cᵒᵖ) :
    runcurry ((flat φ).app T) = tensorApp φ T :=
  runcurry_rcurry _

/-- The matching object `F^K ×_{G^K} G^L`. -/
abbrev matching : Cᵒᵖ ⥤ SSet.{u} :=
  pullback (Functor.whiskerRight f (ihom K)) (Functor.whiskerLeft G (pre i))

/-- The comparison map `F^L ⟶ F^K ×_{G^K} G^L`. -/
abbrev matchingComparison : F ⋙ ihom L ⟶ matching i f :=
  pullback.lift (Functor.whiskerLeft F (pre i)) (Functor.whiskerRight f (ihom L)) (by
    ext T : 2
    exact ((pre i).naturality (f.app T)).symm)

variable {i f} (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
  (w : top ≫ f = presheafTensorMapRight U i ≫ bot)

/-- The map `U ⟶ F^K ×_{G^K} G^L` given by a commutative square. -/
abbrev squareMap (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) : U ⟶ matching i f :=
  pullback.lift (flat top) (flat bot) (by
    ext T : 2
    apply runcurry_injective
    change runcurry ((flat top).app T ≫ (ihom K).map (f.app T)) =
      runcurry ((flat bot).app T ≫ (pre i).app (G.obj T))
    rw [runcurry_comp_ihom, runcurry_comp_pre, runcurry_flat_app, runcurry_flat_app]
    exact congrArg (fun φ => φ.app T) w)

/-- **The refinement object** `B = U ×_{F^K ×_{G^K} G^L} F^L` of a square. -/
abbrev refinementObject (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) : Cᵒᵖ ⥤ SSet.{u} :=
  pullback (squareMap top bot w) (matchingComparison i f)

/-- The projection `B ⟶ U`. -/
abbrev refinementProj (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) : refinementObject top bot w ⟶ U := pullback.fst _ _

/-- The projection `B ⟶ F^L`. -/
abbrev refinementCotensor (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) : refinementObject top bot w ⟶ F ⋙ ihom L := pullback.snd _ _

theorem matchingComparison_fst :
    matchingComparison i f ≫ pullback.fst _ _ = Functor.whiskerLeft F (pre i) :=
  pullback.lift_fst _ _ _

theorem matchingComparison_snd :
    matchingComparison i f ≫ pullback.snd _ _ = Functor.whiskerRight f (ihom L) :=
  pullback.lift_snd _ _ _

theorem squareMap_fst : squareMap top bot w ≫ pullback.fst _ _ = flat top :=
  pullback.lift_fst _ _ _

theorem squareMap_snd : squareMap top bot w ≫ pullback.snd _ _ = flat bot :=
  pullback.lift_snd _ _ _

/-- The lift `W ⊗ L ⟶ F` determined by a map `W ⟶ B`. -/
def liftOfMap {W : Cᵒᵖ ⥤ SSet.{u}} (r : W ⟶ refinementObject top bot w) :
    presheafTensor W L ⟶ F where
  app T := runcurry ((r ≫ refinementCotensor top bot w).app T)
  naturality T V g := by
    change (W.map g ▷ L) ≫ _ = _ ≫ F.map g
    rw [← runcurry_comp_left, ← runcurry_comp_ihom]
    congr 1
    exact ((r ≫ refinementCotensor top bot w).naturality g)

/-- **Solution of the square from a map into `B`.** For `r : W ⟶ B` the composite `W ⟶ U` and
the lift `W ⊗ L ⟶ F` satisfy both original equations. -/
theorem liftOfMap_spec {W : Cᵒᵖ ⥤ SSet.{u}} (r : W ⟶ refinementObject top bot w) :
    presheafTensorMapRight W i ≫ liftOfMap top bot w r =
        presheafTensorMapLeft (r ≫ refinementProj top bot w) K ≫ top ∧
      liftOfMap top bot w r ≫ f =
        presheafTensorMapLeft (r ≫ refinementProj top bot w) L ≫ bot := by
  have hc := pullback.condition (f := squareMap top bot w) (g := matchingComparison i f)
  constructor
  · ext T : 2
    change (W.obj T ◁ i) ≫ runcurry _ = ((r ≫ refinementProj top bot w).app T ▷ K) ≫ top.app T
    rw [← runcurry_comp_pre]
    have := congrArg (fun φ => (r ≫ φ ≫ pullback.fst _ _).app T) hc
    simp only [Category.assoc, squareMap_fst, matchingComparison_fst] at this
    change _ = (r ≫ refinementCotensor top bot w).app T ≫ (pre i).app (F.obj T) at this
    rw [← this]
    simp only [NatTrans.comp_app, runcurry_comp_left, runcurry_flat_app, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm
  · ext T : 2
    change runcurry _ ≫ f.app T = ((r ≫ refinementProj top bot w).app T ▷ L) ≫ bot.app T
    rw [← runcurry_comp_ihom]
    have := congrArg (fun φ => (r ≫ φ ≫ pullback.snd _ _).app T) hc
    simp only [Category.assoc, squareMap_snd, matchingComparison_snd] at this
    change _ = (r ≫ refinementCotensor top bot w).app T ≫ (ihom L).map (f.app T) at this
    rw [← this]
    simp only [NatTrans.comp_app, runcurry_comp_left, runcurry_flat_app, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm

theorem refinementCotensor_pre (V : Cᵒᵖ) :
    (refinementCotensor top bot w).app V ≫ (pre i).app (F.obj V) =
      (refinementProj top bot w).app V ≫ (flat top).app V := by
  have := NatTrans.congr_app
    ((pullback.condition (f := squareMap top bot w) (g := matchingComparison i f)) =≫
      pullback.fst _ _) V
  simp only [Category.assoc, squareMap_fst, matchingComparison_fst] at this
  exact this.symm

theorem refinementCotensor_map (V : Cᵒᵖ) :
    (refinementCotensor top bot w).app V ≫ (ihom L).map (f.app V) =
      (refinementProj top bot w).app V ≫ (flat bot).app V := by
  have := NatTrans.congr_app
    ((pullback.condition (f := squareMap top bot w) (g := matchingComparison i f)) =≫
      pullback.snd _ _) V
  simp only [Category.assoc, squareMap_snd, matchingComparison_snd] at this
  exact this.symm

theorem isPullback_refinementObject_app (V : Cᵒᵖ) :
    IsPullback ((refinementProj top bot w).app V) ((refinementCotensor top bot w).app V)
      ((squareMap top bot w).app V) ((matchingComparison i f).app V) :=
  (IsPullback.of_hasPullback (squareMap top bot w) (matchingComparison i f)).map
    ((evaluation _ _).obj V)

theorem isPullback_matching_app (V : Cᵒᵖ) :
    IsPullback
      ((pullback.fst (Functor.whiskerRight f (ihom K)) (Functor.whiskerLeft G (pre i))).app V)
      ((pullback.snd (Functor.whiskerRight f (ihom K)) (Functor.whiskerLeft G (pre i))).app V)
      ((ihom K).map (f.app V)) ((pre i).app (G.obj V)) :=
  (IsPullback.of_hasPullback (Functor.whiskerRight f (ihom K))
    (Functor.whiskerLeft G (pre i))).map ((evaluation _ _).obj V)

/-- The refinement projection is strict local acyclic if `f` lifts locally against the
pushout-products of the boundaries with the given inclusion. -/
theorem strictLocalAcyclic_refinementProj_of_localLift [Mono i]
    (hf : ∀ n : ℕ, LocallyLift J
      (Subcomplex.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (Subcomplex.range i)).ι f) :
    StrictLocalAcyclic J (refinementProj top bot w) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b hab
  let R := Subcomplex.range i
  let e : K ⟶ R := Subcomplex.toRange i
  have he : e ≫ R.ι = i := rfl
  have hRι : R.ι = inv e ≫ i := (IsIso.inv_hom_id_assoc e R.ι).symm
  let Q := Subcomplex.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) R
  have hQ := Subcomplex.unionProd.isPushout (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) R
  let α : (∂Δ[n] : SSet.{u}) ⊗ L ⟶ F.obj (op T) :=
    runcurry (a ≫ (refinementCotensor top bot w).app _)
  let β : Δ[n] ⊗ (R : SSet.{u}) ⟶ F.obj (op T) :=
    (Δ[n] ◁ inv e) ≫ (b ▷ K) ≫ tensorApp top _
  have hα : ((∂Δ[n] : SSet.{u}) ◁ i) ≫ α = ((∂Δ[n].ι ≫ b) ▷ K) ≫ tensorApp top _ := by
    rw [← runcurry_comp_pre, Category.assoc, refinementCotensor_pre, ← Category.assoc, hab,
      runcurry_comp_left, runcurry_flat_app']
  have compat : (∂Δ[n].ι ▷ (R : SSet.{u})) ≫ β = ((∂Δ[n] : SSet.{u}) ◁ R.ι) ≫ α := by
    rw [hRι, MonoidalCategory.whiskerLeft_comp, Category.assoc, hα]
    dsimp only [β]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc]
  let top' : (Q : SSet.{u}) ⟶ F.obj (op T) := hQ.desc β α compat
  let bot' : Δ[n] ⊗ L ⟶ G.obj (op T) := (b ▷ L) ≫ tensorApp bot _
  have hw (V : Cᵒᵖ) : tensorApp top V ≫ f.app V = (U.obj V ◁ i) ≫ tensorApp bot V :=
    congrArg (fun φ => φ.app V) w
  have hsq : top' ≫ f.app _ = Q.ι ≫ bot' := by
    apply hQ.hom_ext
    · rw [← Category.assoc, hQ.inl_desc, Subcomplex.unionProd.ι₁_ι_assoc]
      dsimp only [β, bot']
      simp only [Category.assoc]
      rw [hw]
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hRι]
      exact (whisker_exchange_assoc _ _ _).symm
    · rw [← Category.assoc, hQ.inr_desc, Subcomplex.unionProd.ι₂_ι_assoc]
      simp only [α, bot']
      rw [← runcurry_comp_ihom, Category.assoc, refinementCotensor_map, ← Category.assoc, hab,
        runcurry_comp_left, runcurry_flat_app', ← comp_whiskerRight_assoc]
  obtain ⟨S, hS, hl⟩ := (locallyLift_iff_exists J Q.ι f).1
    (hf n) T top' bot' hsq
  refine ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := hl g hg
  have hlK : (Δ[n] ◁ i) ≫ l = ((b ≫ U.map g.op) ▷ K) ≫ tensorApp top (op V) := by
    rw [← he, MonoidalCategory.whiskerLeft_comp_assoc, ← Subcomplex.unionProd.ι₁_ι_assoc, h₁,
      ← Category.assoc (Subcomplex.unionProd.ι₁ _ _), hQ.inl_desc]
    simp only [β, Category.assoc, comp_whiskerRight]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [tensorApp_naturality]
  have hlB : (∂Δ[n].ι ▷ L) ≫ l = α ≫ F.map g.op := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, h₁, ← Category.assoc, hQ.inr_desc]
  have hcond : (b ≫ U.map g.op) ≫ (squareMap top bot w).app (op V) =
      rcurry l ≫ (matchingComparison i f).app (op V) := by
    apply (isPullback_matching_app (i := i) (f := f) (op V)).hom_ext
    · have e₁ := congrArg (fun φ => φ.app (op V)) (squareMap_fst top bot w)
      have e₂ := congrArg (fun φ => φ.app (op V)) (matchingComparison_fst (i := i) (f := f))
      simp only [NatTrans.comp_app] at e₁ e₂
      rw [Category.assoc, Category.assoc, e₁, Category.assoc, e₂]
      apply runcurry_injective
      rw [runcurry_comp_left, runcurry_comp_left, runcurry_flat_app', ← comp_whiskerRight_assoc]
      change _ = runcurry (rcurry l ≫ (pre i).app (F.obj (op V)))
      rw [runcurry_comp_pre, runcurry_rcurry, hlK]
    · have e₁ := congrArg (fun φ => φ.app (op V)) (squareMap_snd top bot w)
      have e₂ := congrArg (fun φ => φ.app (op V)) (matchingComparison_snd (i := i) (f := f))
      simp only [NatTrans.comp_app] at e₁ e₂
      rw [Category.assoc, Category.assoc, e₁, Category.assoc, e₂]
      apply runcurry_injective
      rw [runcurry_comp_left, runcurry_comp_left, runcurry_flat_app']
      change _ = runcurry (rcurry l ≫ (ihom L).map (f.app (op V)))
      rw [runcurry_comp_ihom, runcurry_rcurry, h₂]
      simp only [bot', Category.assoc]
      rw [tensorApp_naturality]
  refine ⟨(isPullback_refinementObject_app top bot w (op V)).lift _ _ hcond, ?_,
    (isPullback_refinementObject_app top bot w (op V)).lift_fst _ _ _⟩
  apply (isPullback_refinementObject_app top bot w (op V)).hom_ext
  · rw [Category.assoc, IsPullback.lift_fst, Category.assoc,
      (refinementProj top bot w).naturality, ← Category.assoc, ← Category.assoc, hab]
  · rw [Category.assoc, IsPullback.lift_snd, Category.assoc,
      (refinementCotensor top bot w).naturality]
    apply runcurry_injective
    rw [runcurry_comp_left, runcurry_rcurry, hlB]
    change _ = runcurry ((a ≫ (refinementCotensor top bot w).app (op T)) ≫
      (ihom L).map (F.map g.op))
    rw [runcurry_comp_ihom]

/-- The pullback-cotensor projection for a finite monomorphism against a strict local
acyclic fibration is strict local acyclic. -/
theorem strictLocalAcyclic_refinementProj [Mono i] [L.Finite] (hf : StrictLocalAcyclic J f) :
    StrictLocalAcyclic J (refinementProj top bot w) :=
  strictLocalAcyclic_refinementProj_of_localLift J top bot w (fun _ ↦ localLift_finite_mono J _ hf)

/-- Composite with a strict local acyclic `p : U ⟶ yX`: `B ⟶ yX` is strict local acyclic. -/
theorem strictLocalAcyclic_refinementProj_comp [Mono i] [L.Finite] {Y : Cᵒᵖ ⥤ SSet.{u}}
    {p : U ⟶ Y} (hp : StrictLocalAcyclic J p) (hf : StrictLocalAcyclic J f) :
    StrictLocalAcyclic J (refinementProj top bot w ≫ p) :=
  (strictLocalAcyclic_refinementProj J top bot w hf).comp hp

end Refinement


/-! ### Hypercovers and the refinement lemma -/

section Hypercover

/-- The representable presheaf `yX`, as a degreewise discrete simplicial presheaf. -/
abbrev representableSSet (X : C) : Cᵒᵖ ⥤ SSet.{u} :=
  yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A simplicial presheaf as a simplicial object in presheaves of sets. -/
@[simps]
def levels (W : Cᵒᵖ ⥤ SSet.{u}) : SimplicialObject (Cᵒᵖ ⥤ Type u) where
  obj Δ :=
    { obj V := (W.obj V).obj Δ
      map g := (W.map g).app Δ
      map_id V := by simp
      map_comp g h := by simp }
  map θ :=
    { app V := (W.obj V).map θ
      naturality V V' g := ((W.map g).naturality θ).symm }
  map_id Δ := by ext V : 2; simp
  map_comp θ θ' := by ext V : 2; simp

/-- A presheaf of sets is a coproduct of representables. -/
def IsCoproductOfRepresentables (P : Cᵒᵖ ⥤ Type u) : Prop :=
  ∃ (ι : Type u) (T : ι → C), Nonempty (P ≅ ∐ fun k => yoneda.obj (T k))

/-- **Hypercover** of `X` (DHI Definition 4.2 in its strict form): a strict local acyclic
fibration `W ⟶ yX` whose levels are coproducts of representables. -/
def IsHypercover {X : C} {W : Cᵒᵖ ⥤ SSet.{u}} (p : W ⟶ representableSSet X) : Prop :=
  StrictLocalAcyclic J p ∧ ∀ n : ℕ, IsCoproductOfRepresentables ((levels W).obj (op ⦋n⦌))

/-- **Split hypercover.** A hypercover with a splitting (Mathlib's
`SimplicialObject.Splitting`) whose nondegenerate summands are coproducts of representables. -/
def IsSplitHypercover {X : C} {W : Cᵒᵖ ⥤ SSet.{u}} (p : W ⟶ representableSSet X) : Prop :=
  IsHypercover J p ∧ ∃ s : (levels W).Splitting, ∀ n, IsCoproductOfRepresentables (s.N n)

/-- **Split resolutions over `X`** (DHI §5): every strict local acyclic fibration `E ⟶ yX`
receives a map over `yX` from a split hypercover. This is the cell-by-cell construction of
steps 2–3 of Hub #4070; it enters `exists_split_refinement` as a hypothesis and is proved for
every small site by `SplitHypercoverResolution.hasSplitResolutions`. -/
def HasSplitResolutions (X : C) : Prop :=
  ∀ (E : Cᵒᵖ ⥤ SSet.{u}) (q : E ⟶ representableSSet X), StrictLocalAcyclic J q →
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (p : W ⟶ representableSSet X) (r : W ⟶ E),
      IsSplitHypercover J p ∧ r ≫ q = p

variable {X : C} {U F G : Cᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}}

/-- **The local refinement lemma.** For a strict local acyclic `p : U ⟶ yX` (for instance a
hypercover), a strict local acyclic `f : F ⟶ G`, a monomorphism `i : K ⟶ L` with `L` finite and a
commutative square `U ⊗ K ⟶ F`, `U ⊗ L ⟶ G`, the object `B` of the square is strict local
acyclic over `yX`, and every map `W ⟶ B` yields a map `W ⟶ U` together with an actual lift
`W ⊗ L ⟶ F` satisfying both original equations. -/
theorem refinement_local (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hf : StrictLocalAcyclic J f) (i : K ⟶ L) [Mono i] [L.Finite]
    (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) :
    StrictLocalAcyclic J (refinementProj top bot w ≫ p) ∧
      ∀ {W : Cᵒᵖ ⥤ SSet.{u}} (r : W ⟶ refinementObject top bot w),
        presheafTensorMapRight W i ≫ liftOfMap top bot w r =
            presheafTensorMapLeft (r ≫ refinementProj top bot w) K ≫ top ∧
          liftOfMap top bot w r ≫ f =
            presheafTensorMapLeft (r ≫ refinementProj top bot w) L ≫ bot :=
  ⟨strictLocalAcyclic_refinementProj_comp J top bot w hp hf, fun r => liftOfMap_spec top bot w r⟩

/-- **Strict finite-parameter hypercover refinement** (DHI Proposition 5.1, the input to
HTT Example 7.1.6.9(2)), assuming split resolutions over `X`. Given `p : U ⟶ yX` strict local
acyclic, `f : F ⟶ G` strict local acyclic, a monomorphism `i : K ⟶ L` with `L` finite and a
commutative square `U ⊗ K ⟶ F`, `U ⊗ L ⟶ G`, there are a split hypercover `q : W ⟶ yX`, a
refinement `r : W ⟶ U` over `yX` and a map `ℓ : W ⊗ L ⟶ F` with `ℓ ∘ (W ⊗ i) = top ∘ (r ⊗ K)` and
`f ∘ ℓ = bot ∘ (r ⊗ L)`. -/
theorem exists_split_refinement (hres : HasSplitResolutions J X)
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hf : StrictLocalAcyclic J f) (i : K ⟶ L) [Mono i] [L.Finite]
    (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) :
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (q : W ⟶ representableSSet X) (r : W ⟶ U)
      (ℓ : presheafTensor W L ⟶ F),
      IsSplitHypercover J q ∧ r ≫ p = q ∧
        presheafTensorMapRight W i ≫ ℓ = presheafTensorMapLeft r K ≫ top ∧
        ℓ ≫ f = presheafTensorMapLeft r L ≫ bot := by
  obtain ⟨hB, hlift⟩ := refinement_local J p hp f hf i top bot w
  obtain ⟨W, q, r, hq, hr⟩ := hres _ _ hB
  refine ⟨W, q, r ≫ refinementProj top bot w, liftOfMap top bot w r, hq, ?_, hlift r⟩
  rw [Category.assoc, hr]

end Hypercover

end

end HigherToposTheory.HypercoverFiniteRefinement
