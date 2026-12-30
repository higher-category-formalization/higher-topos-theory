module

public import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
public import HigherToposTheory.Chapter7.SplitHypercoverResolution
import all HigherToposTheory.Chapter1.RightMappingCompositionChoices
import LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# The actual relative lift of DHI Proposition 5.6 for pointwise Kan coefficients

For a local equivalence between pointwise Kan simplicial presheaves, the
mapping-path target admits strict local boundary lifts. The native strict
finite-parameter refinement then carries the original top family and a
homotopy whose two ends and entire fixed side have the required values.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial SSet.modelCategoryQuillen

set_option maxHeartbeats 600000

universe u

namespace HigherToposTheory.VerdierRelativeLifting

open LocalModelStructure StrictLocalLifting HypercoverFiniteRefinement

noncomputable section

attribute [local instance] kanQuillenModelCategory

section MappingPath

variable {C : Type u} [SmallCategory C] {F G : Cᵒᵖ ⥤ SSet.{u}}

/-- The diagram of the original pointwise arrows. -/
abbrev arrowDiagram (f : F ⟶ G) : Cᵒᵖ ⥤ Arrow SSet.{u} :=
  evaluation Cᵒᵖ SSet.{u} ⋙ Functor.mapArrowFunctor (Cᵒᵖ ⥤ SSet.{u}) SSet.{u} ⋙
    (evaluation (Arrow (Cᵒᵖ ⥤ SSet.{u})) (Arrow SSet.{u})).obj (Arrow.mk f)

/-- The objectwise actual mapping-path replacement of the given map. -/
abbrev mappingPath (f : F ⟶ G) := arrowDiagram f ⋙ SimplicialMappingPath.functor

abbrev pathSource (f : F ⟶ G) : mappingPath f ⟶ F :=
  Functor.whiskerLeft (arrowDiagram f) SimplicialMappingPath.sourceNat

abbrev pathTarget (f : F ⟶ G) : mappingPath f ⟶ G :=
  Functor.whiskerLeft (arrowDiagram f) SimplicialMappingPath.targetNat

abbrev pathInclusion (f : F ⟶ G) : F ⟶ mappingPath f :=
  Functor.whiskerLeft (arrowDiagram f) SimplicialMappingPath.inclusionNat

abbrev pathCoordinate (f : F ⟶ G) : mappingPath f ⟶ G ⋙ ihom (Δ[1] : SSet.{u}) :=
  Functor.whiskerLeft (arrowDiagram f) SimplicialMappingPath.pathNat

@[reassoc (attr := simp)] theorem pathInclusion_target (f : F ⟶ G) :
    pathInclusion f ≫ pathTarget f = f := by
  ext T : 2
  exact SimplicialMappingPath.inclusion_target (f.app T)

open SimplicialMappingPath in
private theorem pointwisePathProperties {X Y : SSet.{u}} (f : X ⟶ Y)
    [X.KanComplex] [Y.KanComplex] :
    Fibration (target f) ∧ WeakEquivalence (inclusion f) := by
  have hs : trivialFibrations SSet.{u} (source f) := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact mappingPath_source_rlp f
  refine ⟨mappingPath_target_fibration f, (weakEquivalence_iff _).2 ?_⟩
  have hcomp : WeakEquivalence (inclusion f ≫ source f) := by
    rw [inclusion_source]
    infer_instance
  exact (weakEquivalences SSet.{u}).of_postcomp _ _ hs.2 ((weakEquivalence_iff _).1 hcomp)

/-- The actual terminal mapping-path projection has strict local boundary lifts. -/
theorem strictLocalAcyclic_pathTarget (J : GrothendieckTopology C) (f : F ⟶ G)
    (hF : ∀ T, (F.obj T).KanComplex) (hG : ∀ T, (G.obj T).KanComplex)
    (hf : IsLocalEquivalence J f) : StrictLocalAcyclic J (pathTarget f) := by
  have hpoint (T : Cᵒᵖ) := @pointwisePathProperties _ _ (f.app T) (hF T) (hG T)
  have ht (T : Cᵒᵖ) : Fibration ((pathTarget f).app T) := (hpoint T).1
  have hP (T : Cᵒᵖ) : ((mappingPath f).obj T).KanComplex := by
    have := hG T
    have := ht T
    exact isFibrant_of_fibration ((pathTarget f).app T)
  have hi : (localEquivalences J) (pathInclusion f) :=
    diagramWeakEquivalences_le_localEquivalences J _ (fun T ↦ ((weakEquivalence_iff _).1 (hpoint T).2))
  have hp : IsLocalEquivalence J (pathTarget f) :=
    (localEquivalences J).of_precomp _ _ hi (by
      rw [pathInclusion_target]
      exact hf)
  exact (strictLocalAcyclic_iff J _).2
    ((isLocalEquivalence_iff_hasLocalSimplicialLifts J _ hP hG ht).1 hp)


end MappingPath

section Cylinder

variable {K L : SSet.{u}} (i : K ⟶ L)

/-- The actual relative cylinder `(L ⊗ Δ[1]) ⨿_{K ⊗ Δ[1]} K`. -/
abbrev relativeCylinder := pushout (i ▷ (Δ[1] : SSet.{u})) (fst K Δ[1])

abbrev prism : L ⊗ Δ[1] ⟶ relativeCylinder i := pushout.inl _ _

abbrev fixedSide : K ⟶ relativeCylinder i := pushout.inr _ _

abbrev initialEnd : L ⟶ relativeCylinder i := SSet.ι₀ ≫ prism i

abbrev terminalEnd : L ⟶ relativeCylinder i := SSet.ι₁ ≫ prism i

@[reassoc] theorem prism_fixedSide :
    (i ▷ (Δ[1] : SSet.{u})) ≫ prism i = fst K Δ[1] ≫ fixedSide i :=
  pushout.condition

@[reassoc] theorem initialEnd_fixedSide : i ≫ initialEnd i = fixedSide i := by
  rw [← SSet.ι₀_comp_assoc, prism_fixedSide, SSet.ι₀_fst_assoc]

@[reassoc] theorem terminalEnd_fixedSide : i ≫ terminalEnd i = fixedSide i := by
  rw [← SSet.ι₁_comp_assoc, prism_fixedSide, SSet.ι₁_fst_assoc]

variable {C : Type u} [SmallCategory C] {U G : Cᵒᵖ ⥤ SSet.{u}}

/-- The actual presheaf tensor of a map out of the prism into the fixed-side cylinder. -/
def descendPrism (H : presheafTensor U (L ⊗ Δ[1]) ⟶ G)
    (a : presheafTensor U K ⟶ G)
    (w : presheafTensorMapRight U (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      presheafTensorMapRight U (fst K Δ[1]) ≫ a) :
    presheafTensor U (relativeCylinder i) ⟶ G where
  app T :=
    let h := (IsPushout.of_hasPushout (i ▷ (Δ[1] : SSet.{u})) (fst K Δ[1])).map
      ((tensoringLeft SSet.{u}).obj (U.obj T))
    h.desc (H.app T) (a.app T) (NatTrans.congr_app w T)
  naturality T V g := by
    let h := (IsPushout.of_hasPushout (i ▷ (Δ[1] : SSet.{u})) (fst K Δ[1])).map
      ((tensoringLeft SSet.{u}).obj (U.obj T))
    have hV := (IsPushout.of_hasPushout (i ▷ (Δ[1] : SSet.{u})) (fst K Δ[1])).map
      ((tensoringLeft SSet.{u}).obj (U.obj V))
    change (U.map g ▷ relativeCylinder i) ≫ hV.desc (H.app V) (a.app V) _ =
      h.desc (H.app T) (a.app T) _ ≫ G.map g
    apply h.hom_ext
    · change (U.obj T ◁ prism i) ≫ (U.map g ▷ relativeCylinder i) ≫ _ = _
      rw [whisker_exchange_assoc]
      erw [hV.inl_desc, h.inl_desc_assoc]
      exact H.naturality g
    · change (U.obj T ◁ fixedSide i) ≫ (U.map g ▷ relativeCylinder i) ≫ _ = _
      rw [whisker_exchange_assoc]
      erw [hV.inr_desc, h.inr_desc_assoc]
      exact a.naturality g

@[reassoc (attr := simp)] theorem prism_descendPrism
    (H : presheafTensor U (L ⊗ Δ[1]) ⟶ G) (a : presheafTensor U K ⟶ G) (w) :
    presheafTensorMapRight U (prism i) ≫ descendPrism i H a w = H := by
  ext T : 2
  exact ((IsPushout.of_hasPushout (i ▷ (Δ[1] : SSet.{u})) (fst K Δ[1])).map
    ((tensoringLeft SSet.{u}).obj (U.obj T))).inl_desc ..

@[reassoc (attr := simp)] theorem fixedSide_descendPrism
    (H : presheafTensor U (L ⊗ Δ[1]) ⟶ G) (a : presheafTensor U K ⟶ G) (w) :
    presheafTensorMapRight U (fixedSide i) ≫ descendPrism i H a w = a := by
  ext T : 2
  exact ((IsPushout.of_hasPushout (i ▷ (Δ[1] : SSet.{u})) (fst K Δ[1])).map
    ((tensoringLeft SSet.{u}).obj (U.obj T))).inr_desc ..


end Cylinder

section RelativeLift

variable {C : Type u} [SmallCategory C] {U W F G : Cᵒᵖ ⥤ SSet.{u}}
  {K L : SSet.{u}} {f : F ⟶ G}

private theorem tensorMapRight_comp {A B D : SSet.{u}} (a : A ⟶ B) (b : B ⟶ D) :
    presheafTensorMapRight W (a ≫ b) =
      presheafTensorMapRight W a ≫ presheafTensorMapRight W b := by
  ext T : 2
  exact whiskerLeft_comp _ _ _

/-- The path coordinate of a map into the mapping path object, on the original prism. -/
def prismHomotopy (t : presheafTensor W L ⟶ mappingPath f) :
    presheafTensor W (L ⊗ Δ[1]) ⟶ G where
  app T := (α_ (W.obj T) L (Δ[1] : SSet.{u})).inv ≫
    runcurry (tensorApp (t ≫ pathCoordinate f) T)
  naturality T V g := by
    let a := t ≫ pathCoordinate f
    change (W.map g ▷ (L ⊗ Δ[1])) ≫ (α_ (W.obj V) L Δ[1]).inv ≫
        runcurry (tensorApp a V) =
      ((α_ (W.obj T) L Δ[1]).inv ≫ runcurry (tensorApp a T)) ≫ G.map g
    rw [associator_inv_naturality_left_assoc, Category.assoc, ← runcurry_comp_left,
      ← runcurry_comp_ihom]
    exact congrArg (fun x ↦ (α_ (W.obj T) L Δ[1]).inv ≫ runcurry x)
      (tensorApp_naturality a g)

theorem prismHomotopy_initial (t : presheafTensor W L ⟶ mappingPath f) :
    presheafTensorMapRight W (SSet.ι₀ : L ⟶ L ⊗ Δ[1]) ≫ prismHomotopy t =
      t ≫ pathSource f ≫ f := by
  ext T : 2
  let a : W.obj T ⊗ L ⟶ (ihom Δ[1]).obj (G.obj T) := (t ≫ pathCoordinate f).app T
  change (W.obj T ◁ SSet.ι₀) ≫ (α_ (W.obj T) L Δ[1]).inv ≫ runcurry a =
    (t ≫ pathSource f ≫ f).app T
  trans a ≫ arrowEndpoint (G.obj T) 0
  · rw [← Category.assoc,
      show (W.obj T ◁ SSet.ι₀) ≫ (α_ (W.obj T) L Δ[1]).inv =
        (SSet.ι₀ : W.obj T ⊗ L ⟶ (W.obj T ⊗ L) ⊗ Δ[1]) from rfl]
    unfold runcurry
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint,
      curry_uncurry]
  · change (tensorApp t T ≫ SimplicialMappingPath.path (f.app T)) ≫ arrowEndpoint _ 0 =
      tensorApp t T ≫ SimplicialMappingPath.source (f.app T) ≫ f.app T
    exact SimplicialMappingPath.path_initial (f.app T) ▸ Category.assoc _ _ _

theorem prismHomotopy_terminal (t : presheafTensor W L ⟶ mappingPath f) :
    presheafTensorMapRight W (SSet.ι₁ : L ⟶ L ⊗ Δ[1]) ≫ prismHomotopy t =
      t ≫ pathTarget f := by
  ext T : 2
  let a : W.obj T ⊗ L ⟶ (ihom Δ[1]).obj (G.obj T) := (t ≫ pathCoordinate f).app T
  change (W.obj T ◁ SSet.ι₁) ≫ (α_ (W.obj T) L Δ[1]).inv ≫ runcurry a =
    (t ≫ pathTarget f).app T
  trans a ≫ arrowEndpoint (G.obj T) 1
  · rw [← Category.assoc,
      show (W.obj T ◁ SSet.ι₁) ≫ (α_ (W.obj T) L Δ[1]).inv =
        (SSet.ι₁ : W.obj T ⊗ L ⟶ (W.obj T ⊗ L) ⊗ Δ[1]) from rfl]
    unfold runcurry
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint,
      curry_uncurry]
  · exact Category.assoc _ _ _

theorem prismHomotopy_restrict (i : K ⟶ L) (t : presheafTensor W L ⟶ mappingPath f) :
    presheafTensorMapRight W (i ▷ (Δ[1] : SSet.{u})) ≫ prismHomotopy t =
      prismHomotopy (presheafTensorMapRight W i ≫ t) := by
  ext T : 2
  change (W.obj T ◁ (i ▷ (Δ[1] : SSet.{u}))) ≫ (α_ (W.obj T) L Δ[1]).inv ≫
      runcurry (tensorApp t T ≫ (pathCoordinate f).app T) =
    (α_ (W.obj T) K Δ[1]).inv ≫ runcurry (((W.obj T ◁ i) ≫ tensorApp t T) ≫ (pathCoordinate f).app T)
  rw [associator_inv_naturality_middle_assoc, Category.assoc, ← runcurry_comp_left]

theorem prismHomotopy_constant (a : presheafTensor W K ⟶ F) :
    prismHomotopy (a ≫ pathInclusion f) = presheafTensorMapRight W (fst K Δ[1]) ≫ a ≫ f := by
  ext T : 2
  change (α_ (W.obj T) K Δ[1]).inv ≫
      runcurry ((tensorApp a T ≫ SimplicialMappingPath.inclusion (f.app T)) ≫
        SimplicialMappingPath.path (f.app T)) =
    (W.obj T ◁ fst K Δ[1]) ≫ tensorApp a T ≫ f.app T
  rw [Category.assoc, SimplicialMappingPath.inclusion_path, ← Category.assoc,
    runcurry_comp_left]
  unfold runcurry SimplicialMappingPath.constantPath
  rw [uncurry_curry]
  rfl

/-- On a strict mapping-path lift, the source map and the descended prism give the
actual relative lift of the supplied square. -/
theorem exists_relativeLift_of_path (i : K ⟶ L) (a : presheafTensor W K ⟶ F)
    (b : presheafTensor W L ⟶ G) (t : presheafTensor W L ⟶ mappingPath f)
    (ht : presheafTensorMapRight W i ≫ t = a ≫ pathInclusion f)
    (hb : t ≫ pathTarget f = b) :
    ∃ (ℓ : presheafTensor W L ⟶ F) (H : presheafTensor W (relativeCylinder i) ⟶ G),
      presheafTensorMapRight W i ≫ ℓ = a ∧
      presheafTensorMapRight W (initialEnd i) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight W (terminalEnd i) ≫ H = b ∧
      presheafTensorMapRight W (fixedSide i) ≫ H = a ≫ f := by
  have hw : presheafTensorMapRight W (i ▷ (Δ[1] : SSet.{u})) ≫ prismHomotopy t =
      presheafTensorMapRight W (fst K Δ[1]) ≫ a ≫ f := by
    rw [prismHomotopy_restrict, ht, prismHomotopy_constant]
  let H := descendPrism i (prismHomotopy t) (a ≫ f) hw
  refine ⟨t ≫ pathSource f, H, ?_, ?_, ?_, fixedSide_descendPrism ..⟩
  · rw [← Category.assoc, ht, Category.assoc]
    have h : pathInclusion f ≫ pathSource f = 𝟙 F := by
      ext T : 2
      exact SimplicialMappingPath.inclusion_source _
    rw [h, Category.comp_id]
  · rw [initialEnd, tensorMapRight_comp, Category.assoc, prism_descendPrism,
      prismHomotopy_initial, Category.assoc]
  · rw [terminalEnd, tensorMapRight_comp, Category.assoc, prism_descendPrism,
      prismHomotopy_terminal, hb]

/-- Split refinement of the original square from the exact strict local boundary condition
on the terminal projection of its mapping path. -/
theorem exists_split_refinement_relativeLift_of_strictPathTarget (J : GrothendieckTopology C) {X : C}
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hf : StrictLocalAcyclic J (pathTarget f))
    (i : K ⟶ L) [Mono i] [L.Finite]
    (a : presheafTensor U K ⟶ F) (b : presheafTensor U L ⟶ G)
    (w : a ≫ f = presheafTensorMapRight U i ≫ b) :
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (q : W ⟶ representableSSet X) (r : W ⟶ U)
      (ℓ : presheafTensor W L ⟶ F) (H : presheafTensor W (relativeCylinder i) ⟶ G),
      IsSplitHypercover J q ∧ r ≫ p = q ∧
      presheafTensorMapRight W i ≫ ℓ = presheafTensorMapLeft r K ≫ a ∧
      presheafTensorMapRight W (initialEnd i) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight W (terminalEnd i) ≫ H = presheafTensorMapLeft r L ≫ b ∧
      presheafTensorMapRight W (fixedSide i) ≫ H = presheafTensorMapLeft r K ≫ a ≫ f := by
  have hpw : (a ≫ pathInclusion f) ≫ pathTarget f = presheafTensorMapRight U i ≫ b := by
    rw [Category.assoc, pathInclusion_target, w]
  obtain ⟨W, q, r, t, hq, hr, htop, hbot⟩ :=
    SplitHypercoverResolution.exists_split_refinement_unconditional J p hp
      (pathTarget f) hf i (a ≫ pathInclusion f) b hpw
  obtain ⟨ℓ, H, hℓ, h₀, h₁, hK⟩ :=
    exists_relativeLift_of_path i (presheafTensorMapLeft r K ≫ a)
      (presheafTensorMapLeft r L ≫ b) t (by simpa only [Category.assoc] using htop) hbot
  exact ⟨W, q, r, ℓ, H, hq, hr, hℓ, h₀, h₁, by simpa only [Category.assoc] using hK⟩

/-- DHI Proposition 5.6 for the original local equivalence between pointwise Kan
coefficients. The finite refinement keeps both original families. -/
theorem exists_split_refinement_relativeLift (J : GrothendieckTopology C) {X : C}
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (f : F ⟶ G) (hf : IsLocalEquivalence J f)
    (hF : ∀ T, (F.obj T).KanComplex) (hG : ∀ T, (G.obj T).KanComplex)
    (i : K ⟶ L) [Mono i] [L.Finite]
    (a : presheafTensor U K ⟶ F) (b : presheafTensor U L ⟶ G)
    (w : a ≫ f = presheafTensorMapRight U i ≫ b) :
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (q : W ⟶ representableSSet X) (r : W ⟶ U)
      (ℓ : presheafTensor W L ⟶ F) (H : presheafTensor W (relativeCylinder i) ⟶ G),
      IsSplitHypercover J q ∧ r ≫ p = q ∧
      presheafTensorMapRight W i ≫ ℓ = presheafTensorMapLeft r K ≫ a ∧
      presheafTensorMapRight W (initialEnd i) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight W (terminalEnd i) ≫ H = presheafTensorMapLeft r L ≫ b ∧
      presheafTensorMapRight W (fixedSide i) ≫ H = presheafTensorMapLeft r K ≫ a ≫ f :=
  exists_split_refinement_relativeLift_of_strictPathTarget J p hp f
    (strictLocalAcyclic_pathTarget J f hF hG hf) i a b w


end RelativeLift

end

end HigherToposTheory.VerdierRelativeLifting
