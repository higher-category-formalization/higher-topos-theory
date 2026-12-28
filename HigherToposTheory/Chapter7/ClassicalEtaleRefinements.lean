module

public import HigherToposTheory.Chapter7.ClassicalEtaleRestriction
public import HigherToposTheory.Chapter7.EtaleRefinementHomotopies
import all HigherToposTheory.Chapter7.ClassicalEtaleRestriction
import all HigherToposTheory.Chapter7.EtaleRefinementHomotopies
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter7.EtaleCoproductSheafification
import all HigherToposTheory.Chapter7.EtaleRealizedMatchingCovers

/-! Common strict refinements and relative homotopies in the actual étale slice. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories (boundaryOneOfVertices boundaryOneOfVertices_face)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverFiniteRefinement HypercoverIndex StrictLocalLifting LocalModelStructure
open EtaleSchemeComponents SplitHypercoverResolution.ChartRestricted SimplicialCopower

universe u

noncomputable section

variable (X : Scheme.{u})

local instance : EnrichedOrdinaryCategory SSet.{u} ((Site X)ᵒᵖ ⥤ SSet.{u}) :=
  diagramSimplicialEnrichment (Site X)ᵒᵖ

private abbrev splitClass := ObjectClass.split (topology X) (⊤_ (Site X))

private theorem terminal_aug_equal {P : (Site X)ᵒᵖ ⥤ SSet.{u}}
    (a b : P ⟶ representableSSet (⊤_ (Site X))) : a = b := by
  ext V n x
  exact terminalIsTerminal.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem exists_joint_interval [IsLocallyNoetherian X]
    (a b : ConnectedAffineSplitEtaleIndex X)
    {F : (Site X)ᵒᵖ ⥤ SSet.{u}} (p : F ⟶ representableSSet (⊤_ (Site X)))
    (hp : StrictLocalAcyclic (topology X) p)
    (f : a.obj.obj.left ⟶ F) (g : b.obj.obj.left ⟶ F) :
    ∃ (w : ConnectedAffineSplitEtaleIndex X) (r : w ⟶ a) (s : w ⟶ b)
      (H : presheafTensor w.obj.obj.left Δ[1] ⟶ F),
      StrictLocalAcyclic (topology X) r.hom.hom.left ∧
      StrictLocalAcyclic (topology X) s.hom.hom.left ∧
      H ≫ p = presheafTensorFst w.obj.obj.left Δ[1] ≫ w.obj.obj.hom ∧
      presheafTensorMapRight w.obj.obj.left (stdSimplex.δ (1 : Fin 2)) ≫ H =
        presheafTensorFst w.obj.obj.left Δ[0] ≫ r.hom.hom.left ≫ f ∧
      presheafTensorMapRight w.obj.obj.left (stdSimplex.δ (0 : Fin 2)) ≫ H =
        presheafTensorFst w.obj.obj.left Δ[0] ≫ s.hom.hom.left ≫ g := by
  obtain ⟨j, r₀, s₀, hr₀, hs₀, _⟩ :=
    VerdierClasses.exists_acyclic_joint (A := splitClass X) (a := a.obj) (b := b.obj)
      (p := a.obj.obj.hom) (q := b.obj.obj.hom) (π := 𝟙 _)
      a.obj.property.1.1 b.obj.property.1.1 (Category.comp_id _) (Category.comp_id _)
  let U := j.obj.left
  let f₀ := r₀.hom.left ≫ f
  let f₁ := s₀.hom.left ≫ g
  let k (h : U ⟶ F) : (Δ[0] : SSet.{u}) ⟶ _ :=
    SSet.yonedaEquiv.symm (simplicialPresheafMappingVertexEquiv _ _ h)
  let side := simplicialPresheafMappingHomEquiv U F _
    (boundaryOneOfVertices (simplicialPresheafMappingVertexEquiv _ _ f₀)
      (simplicialPresheafMappingVertexEquiv _ _ f₁))
  let bottom := presheafTensorFst U Δ[1] ≫ j.obj.hom
  have side_endpoint (i : Fin 2) :
      presheafTensorMapRight U (SSet.boundary.ι i) ≫ side =
        presheafTensorFst U Δ[0] ≫ (if i = 0 then f₁ else f₀) := by
    have hface := boundaryOneOfVertices_face (k f₀) (k f₁) i
    simp only [k, Equiv.apply_symm_apply] at hface
    rw [show side = _ from rfl, ← simplicialPresheafMappingHomEquiv_parameter, hface]
    split <;> rw [← simplicialPresheafMappingVertexEquiv_apply] <;> rfl
  let i := (SSet.boundary.{u} 1).ι
  have sq : side ≫ p = presheafTensorMapRight U i ≫ bottom := terminal_aug_equal X _ _
  let B := refinementObject side bottom sq
  let q := refinementProj side bottom sq
  have hq : StrictLocalAcyclic (topology X) q :=
    strictLocalAcyclic_refinementProj _ _ _ _ hp
  let P := connectedAffine X
  let R := toBase P B
  let t := R ≫ q
  have ht : StrictLocalAcyclic (topology X) t :=
    (toBase_local P (topology X) B).comp hq
  let w₀ : Index (splitClass X) :=
    ofAugmentation (splitClass X) (R ≫ q ≫ j.obj.hom)
      (isSplitHypercover_toBase P (topology X) _
        (hq.comp j.property.1.1))
  let w : ConnectedAffineSplitEtaleIndex X := ⟨w₀, resolution_generated P B⟩
  let v : w.obj ⟶ j := ObjectProperty.homMk (Over.homMk t (Category.assoc _ _ _))
  let r : w ⟶ a := ObjectProperty.homMk (v ≫ r₀)
  let s : w ⟶ b := ObjectProperty.homMk (v ≫ s₀)
  let H := liftOfMap side bottom sq R
  have hside : presheafTensorMapRight w.obj.obj.left i ≫ H =
      presheafTensorMapLeft t (∂Δ[1] : SSet.{u}) ≫ side :=
    (liftOfMap_spec side bottom sq R).1
  have hends (i : Fin 2) :
      presheafTensorMapRight w.obj.obj.left (stdSimplex.δ i) ≫ H =
        presheafTensorFst w.obj.obj.left Δ[0] ≫ t ≫ (if i = 0 then f₁ else f₀) := by
    calc
      _ = presheafTensorMapRight w.obj.obj.left (SSet.boundary.ι i) ≫
          presheafTensorMapRight w.obj.obj.left (SSet.boundary 1).ι ≫ H := by
        rw [← SSet.boundary.ι_ι]
        rfl
      _ = presheafTensorMapLeft t Δ[0] ≫ presheafTensorMapRight U (SSet.boundary.ι i) ≫ side := by
        erw [hside]
        rfl
      _ = _ := by rw [side_endpoint]; rfl
  refine ⟨w, r, s, H, ht.comp hr₀, ht.comp hs₀, terminal_aug_equal X _ _, ?_, ?_⟩
  · change _ = presheafTensorFst w.obj.obj.left Δ[0] ≫ (t ≫ r₀.hom.left) ≫ f
    simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false, Category.assoc, f₀] using hends 1
  · change _ = presheafTensorFst w.obj.obj.left Δ[0] ≫ (t ≫ s₀.hom.left) ≫ g
    simpa only [ite_true, Category.assoc, f₁] using hends 0

set_option backward.isDefEq.respectTransparency false in
private theorem chartReadback_unit {A : FormalCoproduct.{u} (Site X)} {Y : X.Etale}
    (f : (realize X).obj A ⟶ Y) :
    chartReadback X (coproductRestriction X A ≫ (restrictRepresentables X).map f) = f := by
  apply Sigma.hom_ext
  intro i
  erw [chartReadback_ι,
    ← Category.assoc (Sigma.ι (fun j => yoneda.obj (A.obj j)) i) (coproductRestriction X A),
    coproductRestriction_leg, CategoryTheory.yonedaEquiv_comp]
  change _ ≫ f = _
  rw [show CategoryTheory.yonedaEquiv (summandLeg X A i) =
    Sigma.ι (realizationCharts X A) i from Equiv.apply_symm_apply _ _]

private abbrev splitActual (a : ConnectedAffineSplitEtaleIndex X) :=
  (connectedSplitSchemeDiagram X).obj a

private abbrev stageComparison (a : ConnectedAffineSplitEtaleIndex X) :
    levels a.obj.obj.left ⟶ restrictLevels X (splitActual X a) :=
  splitLevelsToRealized X a.obj

private def restrictFromStage {a : ConnectedAffineSplitEtaleIndex X}
    {V : SimplicialObject X.Etale} (f : splitActual X a ⟶ V) :
    a.obj.obj.left ⟶ restrictSimplicial X V :=
  (flipFunctor _ _ _).map (stageComparison X a ≫
    Functor.whiskerRight f (restrictRepresentables X))

set_option backward.isDefEq.respectTransparency false in
private theorem actualRefinement_restrictFromStage {a : ConnectedAffineSplitEtaleIndex X}
    {V : SimplicialObject X.Etale} (f : splitActual X a ⟶ V) :
    actualRefinement X a (restrictFromStage X f) = f := by
  ext n : 1
  change chartReadback X
    (((stagesIso X a.obj).hom ≫ (stageComparison X a ≫
      Functor.whiskerRight f (restrictRepresentables X))).app n) = f.app n
  simp only [stageComparison, splitLevelsToRealized, Category.assoc, Iso.hom_inv_id_assoc,
    NatTrans.comp_app, Functor.whiskerRight_app]
  exact chartReadback_unit X (f.app n)

set_option backward.isDefEq.respectTransparency false in
private theorem actualRefinement_precomp {a b : ConnectedAffineSplitEtaleIndex X}
    {V : SimplicialObject X.Etale} (r : a ⟶ b) (f : b.obj.obj.left ⟶ restrictSimplicial X V) :
    actualRefinement X a (r.hom.hom.left ≫ f) =
      (connectedSplitSchemeDiagram X).map r ≫ actualRefinement X b f := by
  let d := (formalStages (topology X) _).map r.hom
  have h := (formalStagesYonedaIso (topology X) (⊤_ (Site X))).hom.naturality r.hom
  change Functor.whiskerRight d FormalCoproduct.yoneda ≫ (stagesIso X b.obj).hom =
    (stagesIso X a.obj).hom ≫ (flipFunctor _ _ _).map r.hom.hom.left at h
  have he : Functor.whiskerRight d FormalCoproduct.yoneda ≫
      formalRefinement X b f = formalRefinement X a (r.hom.hom.left ≫ f) := by
    simp only [formalRefinement, Functor.map_comp, reassoc_of% h]
  ext n : 1
  have hn : FormalCoproduct.yoneda.map (d.app n) ≫ (formalRefinement X b f).app n =
      (formalRefinement X a (r.hom.hom.left ≫ f)).app n ≫
        (restrictRepresentables X).map (𝟙 (V.obj n)) := by
    exact (NatTrans.congr_app he n).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((restrictRepresentables X).map_id (V.obj n)).symm))
  exact (Category.comp_id _).symm.trans
    (chartReadback_naturality X (d.app n) (𝟙 (V.obj n)) _ _ hn).symm

private abbrev FormalDiagram := SimplicialObject (FormalCoproduct.{u} (Site X))

private def diagramReadback {A : FormalDiagram X} {V : SimplicialObject X.Etale}
    (h : A ⋙ FormalCoproduct.yoneda ⟶ restrictLevels X V) : A ⋙ realize X ⟶ V where
  app n := chartReadback X (h.app n)
  naturality _ _ d := chartReadback_naturality X (A.map d) (V.map d) _ _ (h.naturality d)

private theorem diagramReadback_precomp {A B : FormalDiagram X} {V : SimplicialObject X.Etale}
    (d : A ⟶ B) (h : B ⋙ FormalCoproduct.yoneda ⟶ restrictLevels X V) :
    Functor.whiskerRight d (realize X) ≫ diagramReadback X h =
      diagramReadback X (Functor.whiskerRight d FormalCoproduct.yoneda ≫ h) := by
  ext n : 1
  change (realize X).map (d.app n) ≫ chartReadback X (h.app n) =
    chartReadback X (FormalCoproduct.yoneda.map (d.app n) ≫ h.app n)
  have e := chartReadback_naturality X (d.app n) (𝟙 (V.obj n))
    (FormalCoproduct.yoneda.map (d.app n) ≫ h.app n) (h.app n)
    ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((restrictRepresentables X).map_id (V.obj n)).symm))
  exact e.trans (Category.comp_id _)

local instance : HasCoproducts.{u} (FormalCoproduct.{u} (Site X)) :=
  FormalCoproduct.instHasCoproducts.{u, u, u}

private def actualFamily (w : ConnectedAffineSplitEtaleIndex X) {V : SimplicialObject X.Etale}
    {K : SSet.{u}} (H : presheafTensor w.obj.obj.left K ⟶ restrictSimplicial X V) :
    copower (splitActual X w) K ⟶ V :=
  (realizeCopowerIso X (stages X w.obj) K).hom ≫
    diagramReadback X ((cylinderYonedaIso X w.obj K).hom ≫ (flipLevels (C := Site X)).map H)

set_option backward.isDefEq.respectTransparency false in
private theorem actualFamily_atVertex (w : ConnectedAffineSplitEtaleIndex X)
    {V : SimplicialObject X.Etale} {K : SSet.{u}}
    (H : presheafTensor w.obj.obj.left K ⟶ restrictSimplicial X V) (x : K _⦋0⦌) :
    atVertex (splitActual X w) x ≫ actualFamily X w H =
      actualRefinement X w (atTensorVertex w.obj.obj.left K x ≫ H) := by
  unfold actualFamily
  change atVertex (stages X w.obj ⋙ realize X) x ≫
    (realizeCopowerIso X (stages X w.obj) K).hom ≫ _ = _
  erw [atVertex_comparison_assoc, diagramReadback_precomp]
  congr 1
  change _ = (stagesIso X w.obj).hom ≫
    (flipLevels (C := Site X)).map (atTensorVertex w.obj.obj.left K x ≫ H)
  rw [cylinderYonedaIso_atVertex_assoc, Functor.map_comp]

private theorem atTensorVertex_endpoint (w : ConnectedAffineSplitEtaleIndex X) (i : Fin 2) :
    atTensorVertex w.obj.obj.left Δ[1] (SSet.yonedaEquiv (stdSimplex.δ i)) =
      presheafTensorPoint w.obj.obj.left ≫
        presheafTensorMapRight w.obj.obj.left (stdSimplex.δ i) := by
  rw [atTensorVertex_const]
  congr 2
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]

private theorem tensorPoint_fst (U : (Site X)ᵒᵖ ⥤ SSet.{u}) :
    presheafTensorPoint U ≫ presheafTensorFst U Δ[0] = 𝟙 U := by
  ext T n x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem actualFamily_endpoint {w a : ConnectedAffineSplitEtaleIndex X}
    {V : SimplicialObject X.Etale} (H : presheafTensor w.obj.obj.left Δ[1] ⟶ restrictSimplicial X V)
    (i : Fin 2) (r : w ⟶ a) (f : splitActual X a ⟶ V)
    (hi : presheafTensorMapRight w.obj.obj.left (stdSimplex.δ i) ≫ H =
      presheafTensorFst w.obj.obj.left Δ[0] ≫ r.hom.hom.left ≫ restrictFromStage X f) :
    atVertex (splitActual X w) (SSet.yonedaEquiv (stdSimplex.δ i)) ≫ actualFamily X w H =
      (connectedSplitSchemeDiagram X).map r ≫ f := by
  rw [actualFamily_atVertex, atTensorVertex_endpoint, Category.assoc, hi,
    ← Category.assoc (presheafTensorPoint _), tensorPoint_fst, Category.id_comp,
    actualRefinement_precomp, actualRefinement_restrictFromStage]

public def ActualRelativeHomotopy {U V : SimplicialObject X.Etale} (f g : U ⟶ V) :=
  { H : copower U Δ[1] ⟶ V //
    atVertex U (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) ≫ H = f ∧
    atVertex U (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) ≫ H = g }

public def relativeSetoid (U V : SimplicialObject X.Etale) : Setoid (U ⟶ V) :=
  Relation.EqvGen.setoid (fun f g => Nonempty (ActualRelativeHomotopy X f g))

private theorem actualFamily_over {U V : SimplicialObject X.Etale} (H : copower U Δ[1] ⟶ V)
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) :
    H ≫ a = canonicalAugmentation X (copower U Δ[1]) :=
  NatTrans.ext (by funext _; exact (etaleTerminal X).hom_ext _ _)

private theorem original_components_equal_of_actualHomotopy
    {a b : ConnectedAffineSplitEtaleIndex X} (r s : a ⟶ b)
    (H : ActualRelativeHomotopy X ((connectedSplitSchemeDiagram X).map r)
      ((connectedSplitSchemeDiagram X).map s)) :
    (schemeComponentsOnRefinementClasses X).map ((strictToRefinementClass X).map r) =
      (schemeComponentsOnRefinementClasses X).map ((strictToRefinementClass X).map s) := by
  have h : (strictToRefinementClass X).map r = (strictToRefinementClass X).map s :=
    ObjectProperty.hom_ext _ ((componentMap_eq_iff_schemeHomotopies X r s).2
      (Relation.EqvGen.rel r s ⟨H⟩))
  exact congrArg ((schemeComponentsOnRefinementClasses X).map) h

private theorem exists_actual_joint_homotopy [IsLocallyNoetherian X]
    {V : SimplicialObject X.Etale} (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (h₀ : Function.Surjective (a.app (op ⦋0⦌)).left)
    (M : ∀ n, MatchingCone X V (n + 1))
    (hM : ∀ n, Function.Surjective (matchingCover X (M n)).left)
    {b c : ConnectedAffineSplitEtaleIndex X} (f : splitActual X b ⟶ V) (g : splitActual X c ⟶ V) :
    ∃ (w : ConnectedAffineSplitEtaleIndex X) (r : w ⟶ b) (s : w ⟶ c)
      (H : ActualRelativeHomotopy X ((connectedSplitSchemeDiagram X).map r ≫ f)
        ((connectedSplitSchemeDiagram X).map s ≫ g)),
      StrictLocalAcyclic (topology X) r.hom.hom.left ∧
      StrictLocalAcyclic (topology X) s.hom.hom.left ∧
      H.val ≫ a = canonicalAugmentation X (copower (splitActual X w) Δ[1]) := by
  obtain ⟨w, r, s, H, hr, hs, _, hleft, hright⟩ := exists_joint_interval X b c
    (restrictAugmentation X a) (strictLocalAcyclic_of_augmentedMatchingCovers X a h₀ M hM)
    (restrictFromStage X f) (restrictFromStage X g)
  exact ⟨w, r, s, ⟨actualFamily X w H, actualFamily_endpoint X H 1 r f hleft,
    actualFamily_endpoint X H 0 s g hright⟩, hr, hs, actualFamily_over X _ a⟩

-- Use the same actual proper-face limit as the classical caller.
private theorem realize_matching_cover_surjective [IsLocallyNoetherian X]
    (w : ConnectedAffineSplitEtaleIndex X) {n : ℕ} (M : MatchingCone X (splitActual X w) n) :
    Function.Surjective (matchingCover X M).left :=
  realizedSplitMatching_surjective X w.obj n M

-- The classical augmentation and the shared degree-zero arrow land in the same terminal scheme.
private theorem realize_augmentation_zero_surjective [IsLocallyNoetherian X]
    (w : ConnectedAffineSplitEtaleIndex X) :
    Function.Surjective ((canonicalAugmentation X (splitActual X w)).app (op ⦋0⦌)).left := by
  have h : (canonicalAugmentation X (splitActual X w)).app (op ⦋0⦌) =
      realizedSplitAugmentationZero X w.obj :=
    (etaleTerminal X).hom_ext _ _
  rw [h]
  exact realizedSplitAugmentationZero_surjective X w.obj

open BisimplicialReedy (R FaceIndex)

@[instance_reducible]
private def finiteMatchingIndex (n : ℕ) : FinCategory (FaceIndex n) := by
  let code (i : FaceIndex n) : Σ d : Fin (n + 1), ⦋d.val⦌ ⟶ ⦋n⦌ := by
    let : Mono i.obj.hom.unop := BisimplicialReedy.faceArrow_mono i
    exact ⟨⟨i.obj.right.unop.len,
      Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono i.obj.hom.unop)⟩, i.obj.hom.unop⟩
  let decode (k : Σ d : Fin (n + 1), ⦋d.val⦌ ⟶ ⦋n⦌) : Under (op ⦋n⦌) :=
    Under.mk k.2.op
  have hcode : Function.Injective code := fun _ _ e =>
    ObjectProperty.FullSubcategory.ext (congrArg decode e)
  let : Finite (FaceIndex n) := Finite.of_injective code hcode
  refine ⟨Fintype.ofFinite _, fun i j => ?_⟩
  let : Finite (i ⟶ j) := Finite.of_injective (fun f : i ⟶ j => f.hom.right.unop)
    (fun _ _ e => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (Quiver.Hom.unop_inj e)))
  exact Fintype.ofFinite _

private def chosenMatchingCone (V : SimplicialObject X.Etale) (n : ℕ) :
    MatchingCone X V n := by
  letI := finiteMatchingIndex n
  exact ⟨limit.cone _, limit.isLimit _⟩

public def ClassicalCover {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) : Prop :=
  Function.Surjective (a.app (op ⦋0⦌)).left ∧
    ∀ n, ∃ M : MatchingCone X V (n + 1), Function.Surjective (matchingCover X M).left

private theorem realize_classicalCover [IsLocallyNoetherian X]
    (w : ConnectedAffineSplitEtaleIndex X) :
    ClassicalCover X (canonicalAugmentation X (splitActual X w)) := by
  refine ⟨?_, fun n => ⟨chosenMatchingCone X (splitActual X w) (n + 1),
    realize_matching_cover_surjective X w _⟩⟩
  exact realize_augmentation_zero_surjective X w

private theorem exists_actual_joint_refinement [IsLocallyNoetherian X]
    {V : SimplicialObject X.Etale} (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (ha : ClassicalCover X a)
    {b c : ConnectedAffineSplitEtaleIndex X} (f : splitActual X b ⟶ V) (g : splitActual X c ⟶ V) :
    ∃ (w : ConnectedAffineSplitEtaleIndex X) (r : w ⟶ b) (s : w ⟶ c),
      ClassicalCover X (canonicalAugmentation X (splitActual X w)) ∧
      StrictLocalAcyclic (topology X) r.hom.hom.left ∧
      StrictLocalAcyclic (topology X) s.hom.hom.left ∧
      (connectedSplitSchemeDiagram X).map r ≫ canonicalAugmentation X (splitActual X b) =
        canonicalAugmentation X (splitActual X w) ∧
      (connectedSplitSchemeDiagram X).map s ≫ canonicalAugmentation X (splitActual X c) =
        canonicalAugmentation X (splitActual X w) ∧
      Quotient.mk (relativeSetoid X (splitActual X w) V) ((connectedSplitSchemeDiagram X).map r ≫ f) =
        Quotient.mk (relativeSetoid X (splitActual X w) V) ((connectedSplitSchemeDiagram X).map s ≫ g) := by
  obtain ⟨h₀, hp⟩ := ha
  choose M hM using hp
  obtain ⟨w, r, s, H, hr, hs, _⟩ := exists_actual_joint_homotopy X a h₀ M hM f g
  refine ⟨w, r, s, realize_classicalCover X w, hr, hs, ?_, ?_, ?_⟩
  · exact NatTrans.ext (by funext _; exact (etaleTerminal X).hom_ext _ _)
  · exact NatTrans.ext (by funext _; exact (etaleTerminal X).hom_ext _ _)
  · exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨H⟩)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
