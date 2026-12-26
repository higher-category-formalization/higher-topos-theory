module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.SmallObjectPreservation
public import HigherToposTheory.Chapter1.SmithAccessibleArrowClasses
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Homotopy limit diagrams are stable under `κ`-filtered colimits

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 2017,
printed p. 905, step (2) of its proof, cites the proof of Proposition A.2.8.2 for a small regular
cardinal `κ` such that homotopy limit diagrams in `Fun(A, Cat_S)` are stable under `κ`-filtered
colimits.

This file proves the statement for an arbitrary combinatorial model category `M` and an arbitrary
small indexing category `K` (`exists_isHomotopyLimit_stable_cardinalFiltered`). The cardinal
depends only on `M` and `K`, and every larger regular cardinal also works. The argument is the
one implicit in the proof of Proposition A.2.8.2 (printed pp. 830–832):

* the injective model structure on `Fun(K, M)` has a small set `L` of generating trivial
  cofibrations (`exists_diagramWeakSaturationGenerators`, Lemma A.2.8.3), so the small object
  argument gives a functorial injectively fibrant replacement that preserves `κ`-filtered colimits
  once the endpoints of `L` are `κ`-presentable (Proposition A.1.2.5,
  `exists_smallObjectFactorization`);
* `lim : Fun(K, M) ⥤ M` preserves `κ`-filtered colimits when `M` is locally `κ`-presentable and
  `K` has fewer than `κ` arrows (`preservesColimitsOfShape_lim_of_isCardinalFiltered`);
* the weak equivalences of `M` are stable under `κ`-filtered colimits for `κ` large (Corollary
  A.2.6.8, `smith_accessible_arrowClasses`).

A cone is a homotopy limit when its comparison map into the limit of an injectively fibrant
replacement is a weak equivalence (`IsHomotopyLimit`); the test does not depend on the replacement
(`isHomotopyLimit_iff_of_injectiveReplacement`). For the functorial replacement the comparison
map of a colimit of cones is the colimit of the comparison maps.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite

universe w u

namespace HigherToposTheory

noncomputable section

/-! ### Limits commute with `κ`-filtered colimits in a locally `κ`-presentable category -/

section LimitsCommute

variable {M : Type u} [Category.{w} M] {K : Type w} [SmallCategory K] [HasLimitsOfShape K M]

/-- The projection `lim F ⟶ F(k)`, natural in `F`. -/
private def limπ (k : K) : (lim : (K ⥤ M) ⥤ M) ⟶ (evaluation K M).obj k where
  app F := limit.π F k
  naturality F F' f := by simp

/-- The functors `F ↦ Hom(G, F(k))`. -/
private abbrev homEval (G : M) : K ⥤ (K ⥤ M) ⥤ Type w :=
  evaluation K M ⋙ (Functor.whiskeringRight _ _ _).obj (coyoneda.obj (op G))

/-- The cone over `k ↦ Hom(G, F(k))`, natural in `F`, with point `F ↦ Hom(G, lim F)`. -/
private def homLimCone (G : M) : Cone (homEval (K := K) G) where
  pt := lim ⋙ coyoneda.obj (op G)
  π :=
    { app k := Functor.whiskerRight (limπ k) (coyoneda.obj (op G))
      naturality k k' f := by
        ext F x
        simp [limπ] }

private def isLimit_homLimCone_eval (G : M) (Y : K ⥤ M) :
    IsLimit (((evaluation _ _).obj Y).mapCone (homLimCone (K := K) G)) :=
  isLimitOfPreserves (coyoneda.obj (op G)) (limit.isLimit Y)

/-- In a locally `κ`-presentable category, limits indexed by a category with fewer than `κ`
arrows commute with `κ`-filtered colimits: `lim : Fun(K, M) ⥤ M` preserves them. -/
theorem preservesColimitsOfShape_lim_of_isCardinalFiltered (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable M κ] (hK : HasCardinalLT (Arrow K) κ)
    (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (lim : (K ⥤ M) ⥤ M) := by
  constructor
  intro X
  constructor
  intro cX hcX
  refine ⟨?_⟩
  let φ : colimit (X ⋙ lim) ⟶ lim.obj cX.pt := colimit.desc (X ⋙ lim) (lim.mapCocone cX)
  have hbij (G : M) (hG : IsCardinalPresentable G κ) :
      Function.Bijective (fun f : G ⟶ colimit (X ⋙ lim) ↦ f ≫ φ) := by
    have := preservesColimitsOfShape_of_isCardinalPresentable G κ J
    have h₁ : IsColimit ((coyoneda.obj (op G)).mapCocone (colimit.cocone (X ⋙ lim))) :=
      isColimitOfPreserves _ (colimit.isColimit _)
    have h₂ : IsColimit ((lim ⋙ coyoneda.obj (op G)).mapCocone cX) :=
      Functor.Accessible.Limits.isColimitMapCocone (homLimCone (K := K) G)
        (isLimit_homLimCone_eval G) κ
        hK cX (fun k ↦ isColimitOfPreserves ((evaluation K M).obj k ⋙ coyoneda.obj (op G)) hcX)
    have e : (coyoneda.obj (op G)).map φ = (h₁.coconePointUniqueUpToIso h₂).hom := by
      apply h₁.hom_ext
      intro j
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
      ext x
      simp [φ]
    have : IsIso ((coyoneda.obj (op G)).map φ) := by
      rw [e]
      infer_instance
    exact (isIso_iff_bijective _).1 this
  have hP := (isCardinalFilteredGenerator_isCardinalPresentable M κ).isStrongGenerator
  have : Mono φ := ⟨fun a b h ↦ hP.isSeparating _ _ fun G hG g ↦
    (hbij G hG).1 (by simp only [Category.assoc, h])⟩
  have : IsIso φ := hP.isIso_of_mono φ fun G hG ↦ (hbij G hG).2
  have : IsIso ((colimit.isColimit (X ⋙ lim)).desc (lim.mapCocone cX)) := this
  exact IsColimit.ofPointIso (colimit.isColimit (X ⋙ lim))

end LimitsCommute

/-! ### Stability of homotopy limits -/

section Stability

/-- A class of morphisms whose full subcategory of the arrow category is closed under colimits of
shape `J` is stable under colimits of shape `J`. -/
theorem isStableUnderColimitsOfShape_of_arrow {C : Type u} [Category.{w} C]
    (W : MorphismProperty C) (J : Type w) [SmallCategory J]
    [ObjectProperty.IsClosedUnderColimitsOfShape (fun f : Arrow C ↦ W f.hom) J] :
    W.IsStableUnderColimitsOfShape J where
  condition X Y cX cY hX hY e he f hf := by
    let D : J ⥤ Arrow C :=
      { obj j := Arrow.mk (e.app j)
        map g := Arrow.homMk (X.map g) (Y.map g) (e.naturality g) }
    let c : Cocone D := ⟨Arrow.mk f, { app j := Arrow.homMk (cX.ι.app j) (cY.ι.app j) (hf j) }⟩
    exact ObjectProperty.prop_of_isColimit (fun f : Arrow C ↦ W f.hom)
      (Comma.fstSndJointlyReflectColimit hX hY : IsColimit c) (fun j ↦ he j)

variable {M : Type u} [Category.{w} M] [ModelCategory M] [IsLocallyPresentable.{w} M]

/-- **Step (2) of the proof of HTT Corollary A.3.6.18** (printed p. 905), as in the proof of
Proposition A.2.8.2. Let `M` be a combinatorial model category and `K` a small category. There is
a regular cardinal `κ₀` such that for every regular `κ ≥ κ₀` homotopy limit cones over diagrams
`K ⥤ M` are stable under `κ`-filtered colimits.

Precisely: let `X : J ⥤ Fun(K, M)` be a `κ`-filtered diagram with colimit `cX`, and let
`π : P ⟶ X` be a family of cones, natural in `j ∈ J`. Let `c` be a cone over the colimit `cX.pt`
whose point is a colimit of `P` (by the maps `ι`), compatibly with `π`. If every cone `π_j`
exhibits `P(j)` as a homotopy limit of `X(j)`, then `c` exhibits its point as a homotopy limit of
`cX.pt`. -/
theorem exists_isHomotopyLimit_stable_cardinalFiltered
    (I G : MorphismProperty M) [IsSmall.{w} I] [IsSmall.{w} G]
    (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)
    (K : Type w) [SmallCategory K] [HasLimitsOfShape K M] :
    ∃ κ₀ : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ]
        (X : J ⥤ K ⥤ M) (cX : Cocone X), IsColimit cX →
        ∀ (P : J ⥤ M) (π : P ⋙ Functor.const K ⟶ X) (c : Cone cX.pt)
          (ι : P ⟶ (Functor.const J).obj c.pt), IsColimit (Cocone.mk c.pt ι) →
          (∀ j k, ι.app j ≫ c.π.app k = (π.app j).app k ≫ (cX.ι.app j).app k) →
          (∀ j, IsHomotopyLimit (Cone.mk (P.obj j) (π.app j))) → IsHomotopyLimit c := by
  classical
  -- The injective model structure on `Fun(K, M)`: generating trivial cofibrations `L`.
  obtain ⟨L, _, hL⟩ := exists_diagramWeakSaturationGenerators K G
  obtain ⟨-, -, -, -, -, -, -, -, hloc, -, -⟩ := exists_injectiveDiagramModelCategory K M I G hI hG
  let := hloc
  have hGsat : weakSaturation.{w} G = trivialCofibrations M := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable G, hG, fibrations_llp]
  have hIsat : cofibrations M = weakSaturation.{w} I := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable I, hI, trivialFibrations_llp]
  have hLsat : weakSaturation.{w} L = injectiveCofibrations K M ⊓ diagramWeakEquivalences K M := by
    rw [hL, hGsat]
    ext X Y f
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  have hLrlp : L.rlp = injectiveFibrations K M := by
    rw [← rlp_weakSaturation.{w} L, hLsat]
    rfl
  -- The functorial replacement of Proposition A.1.2.5.
  obtain ⟨data, hdata⟩ := exists_smallObjectFactorization L
  -- The cardinals.
  let endpoints : L.toSet ⊕ L.toSet → K ⥤ M := Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  obtain ⟨κ₁, _, hκ₁⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable.{w}
  obtain ⟨σ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} M
  obtain ⟨τ, _, -, -, hτ⟩ := smith_accessible_arrowClasses I G hIsat hGsat.symm
  obtain ⟨ρ, -, hρ⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} (fun _ : Unit ↦ Arrow K)
  refine ⟨max (max κ₁ σ) (max τ ρ), ?_⟩
  intro κ _ hκ J _ _ X cX hcX P π c ι hι hcomm hP
  have h₁ : κ₁ ≤ κ := (le_max_left _ _).trans ((le_max_left _ _).trans hκ)
  have h₂ : σ ≤ κ := (le_max_right _ _).trans ((le_max_left _ _).trans hκ)
  have h₃ : τ ≤ κ := (le_max_left _ _).trans ((le_max_right _ _).trans hκ)
  have h₄ : ρ ≤ κ := (le_max_right _ _).trans ((le_max_right _ _).trans hκ)
  let : IsCardinalLocallyPresentable M κ := IsCardinalLocallyPresentable.of_le M h₂
  have hK : HasCardinalLT (Arrow K) κ := (hρ ()).of_le h₄
  have : IsCardinalFiltered J τ := IsCardinalFiltered.of_le J h₃
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  have : IsConnected J := IsFiltered.isConnected J
  let := hτ.closedUnderColimits J
  have hW : (weakEquivalences M).IsStableUnderColimitsOfShape J :=
    isStableUnderColimitsOfShape_of_arrow _ J
  have hacc := hdata κ (fun a ↦ isCardinalPresentable_monotone _ h₁ _ (hκ₁ _ ⟨Sum.inl a⟩))
    (fun a ↦ isCardinalPresentable_monotone _ h₁ _ (hκ₁ _ ⟨Sum.inr a⟩))
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible (factorizationDiagram data) κ J
  have := preservesColimitsOfShape_lim_of_isCardinalFiltered (M := M) κ hK J
  -- The arrow to the terminal diagram.
  let hT : IsTerminal ((Functor.const K).obj (⊤_ M)) := Functor.isTerminalConst K terminalIsTerminal
  let T : (K ⥤ M) ⥤ Arrow (K ⥤ M) :=
    { obj F := Arrow.mk (hT.from F)
      map f := Arrow.homMk f (𝟙 _) (hT.hom_ext _ _) }
  have hTc : IsColimit (T.mapCocone cX) :=
    Comma.fstSndJointlyReflectColimit hcX (isColimitConstCocone J ((Functor.const K).obj (⊤_ M)))
  have hZc : IsColimit (data.Z.mapCocone (T.mapCocone cX)) :=
    isColimitOfPreserves (factorizationDiagram data ⋙ (evaluation _ _).obj 1) hTc
  have hlimc : IsColimit (lim.mapCocone (data.Z.mapCocone (T.mapCocone cX))) :=
    isColimitOfPreserves lim hZc
  -- The functorial injectively fibrant replacement.
  let rep (F : K ⥤ M) : InjectiveFibrantReplacement F :=
    { diagram := data.Z.obj (T.obj F)
      hom := data.i.app (T.obj F)
      weakEquivalence := (hLsat.le _ (data.hi (T.obj F))).2
      fibrant := by
        have h := hLrlp.le _ (data.hp (T.obj F))
        change injectiveFibrations K M (hT.from _)
        rwa [hT.hom_ext (hT.from _) (data.p.app (T.obj F))] }
  -- The comparison maps form a natural transformation.
  let φ : P ⟶ X ⋙ T ⋙ data.Z ⋙ lim :=
    { app j := (rep (X.obj j)).comparison (Cone.mk (P.obj j) (π.app j))
      naturality j j' g := by
        apply limit.hom_ext
        intro k
        have h₁ : P.map g ≫ (π.app j').app k = (π.app j).app k ≫ (X.map g).app k := by
          simpa using congrArg (fun t ↦ t.app k) (π.naturality g)
        have h₂ : (X.map g).app k ≫ (data.i.app (T.obj (X.obj j'))).app k =
            (data.i.app (T.obj (X.obj j))).app k ≫ (data.Z.map (T.map (X.map g))).app k :=
          congrArg (fun t ↦ t.app k) (data.i.naturality (T.map (X.map g)))
        dsimp only [rep]
        simp only [Functor.comp_map, lim_map, Category.assoc, limMap_π,
          InjectiveFibrantReplacement.comparison, limit.lift_π, limit.lift_π_assoc,
          Cone.postcompose_obj_π, NatTrans.comp_app, Functor.const_obj_obj]
        rw [reassoc_of% h₁, h₂] }
  have hφ (j : J) : weakEquivalences M (φ.app j) :=
    (weakEquivalence_iff _).1
      ((isHomotopyLimit_iff_of_injectiveReplacement hI hG _ (rep (X.obj j))).1 (hP j))
  rw [isHomotopyLimit_iff_of_injectiveReplacement hI hG c (rep cX.pt), weakEquivalence_iff]
  refine hW.condition P _ (Cocone.mk c.pt ι) _ hι hlimc φ hφ _ fun j ↦ ?_
  apply limit.hom_ext
  intro k
  have h₂ : (cX.ι.app j).app k ≫ (data.i.app (T.obj cX.pt)).app k =
      (data.i.app (T.obj (X.obj j))).app k ≫ (data.Z.map (T.map (cX.ι.app j))).app k :=
    congrArg (fun t ↦ t.app k) (data.i.naturality (T.map (cX.ι.app j)))
  dsimp only [rep, φ, Functor.mapCocone_pt, Functor.comp_obj]
  simp only [Functor.mapCocone_ι_app, lim_map, Category.assoc,
    InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π, NatTrans.comp_app]
  rw [reassoc_of% (hcomm j k), h₂]
  simp

end Stability

end

end HigherToposTheory
