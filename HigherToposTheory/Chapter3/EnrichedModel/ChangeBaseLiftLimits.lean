module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLift
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomLimits
public import HigherToposTheory.Chapter4.WeakExponentialLimit.MappingSpaceReflection

/-!
# Original-small limits after enlarging an enriched model

The strict comparison uses the original coherent object tuples and their Hom
limits. It supplies the ordinary limit comparison in the compatible-enlargement
argument for [HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923).
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits (castHom mapHom)
open HigherToposTheory.WeakExponentialLimit

universe w v u u'

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  (F : S ⥤ S') [F.LaxMonoidal]

private theorem map_castHom_changeBaseLift {C : EnrichedCat.{w, u, w} S}
    {a a' b b' : C} (ha : a = a') (hb : b = b') :
    F.map (castHom ha hb) =
      castHom (C := (changeBaseLift.{w, v} F).obj C)
        (congrArg ULift.up ha) (congrArg ULift.up hb) := by
  subst ha; subst hb
  exact F.map_id _

section Ordinary

variable [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{max w v, max w v} S']
  [PreservesLimitsOfSize.{w, w} F]

/-- `changeBaseLift` preserves `w`-small strict enriched limits (`limitEnriched`), reindexed
to `AsSmall.{v} K`. -/
def changeBaseLift_limitEnrichedIso {K : Type w} [SmallCategory K]
    (D : K ⥤ EnrichedCat.{w, u, w} S) :
    (changeBaseLift.{w, v} F).obj (limitEnriched D) ≅
      limitEnriched (AsSmall.down.{w, w, v} (C := K) ⋙ D ⋙ changeBaseLift.{w, v} F) := by
  let eK : AsSmall.{v} K ≌ K := AsSmall.equiv.{w, w, v}.symm
  let D' := AsSmall.down.{w, w, v} (C := K) ⋙ D ⋙ changeBaseLift.{w, v} F
  let liftCone : Cone D' :=
    ((changeBaseLift.{w, v} F).mapCone (limitEnrichedCone D)).whisker (AsSmall.down.{w, w, v} (C := K))
  let φ : (changeBaseLift.{w, v} F).obj (limitEnriched D) ⟶ limitEnriched D' :=
    limitEnrichedLift D' liftCone
  have hbij : Function.Bijective φ.obj := by
    refine ⟨fun ⟨x⟩ ⟨y⟩ h ↦ ?_, fun z ↦ ?_⟩
    · apply congrArg ULift.up
      apply LimitObjects.ext
      funext k
      exact congrArg ULift.down
        (congrArg (fun w : LimitObjects D' ↦ w.val ((AsSmall.up.{w, w, v} (C := K)).obj k)) h)
    · refine ⟨ULift.up ⟨fun k ↦ (z.val ((AsSmall.up.{w, w, v} (C := K)).obj k)).down,
        fun {j k} f ↦ congrArg ULift.down (z.property ((AsSmall.up.{w, w, v} (C := K)).map f))⟩, ?_⟩
      apply LimitObjects.ext
      funext ⟨k⟩
      rfl
  have hmap : ∀ (x y : (changeBaseLift.{w, v} F).obj (limitEnriched D)), IsIso (φ.map x y) := by
    intro ⟨x⟩ ⟨y⟩
    let isoDiag : AsSmall.down.{w, w, v} (C := K) ⋙ limitHomDiagram D x y ⋙ F ≅
        limitHomDiagram D' (φ.obj ⟨x⟩) (φ.obj ⟨y⟩) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {j k} f ↦ by
        rcases j with ⟨j⟩; rcases k with ⟨k⟩; rcases f with ⟨f⟩
        simp only [Functor.comp_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
        change F.map (mapHom (D.map f) (x.property f) (y.property f)) =
          mapHom ((changeBaseLift.{w, v} F).map (D.map f))
            ((φ.obj ⟨x⟩).property (ULift.up f)) ((φ.obj ⟨y⟩).property (ULift.up f))
        rw [mapHom, mapHom, Functor.map_comp, map_castHom_changeBaseLift F]
        rfl
    have hlim : IsLimit (originalHomCone liftCone ⟨x⟩ ⟨y⟩) := by
      have h1 : IsLimit (F.mapCone (limit.cone (limitHomDiagram D x y))) :=
        isLimitOfPreserves F (limit.isLimit _)
      have h1' : IsLimit (((Cone.postcompose isoDiag.hom).obj
          ((F.mapCone (limit.cone (limitHomDiagram D x y))).whisker
            (AsSmall.down.{w, w, v} (C := K))))) :=
        (IsLimit.postcomposeHomEquiv isoDiag _).symm (IsLimit.whiskerEquivalence h1 eK)
      refine h1'.ofIsoLimit (Cone.ext (Iso.refl _) fun ⟨k⟩ ↦ ?_)
      simp [liftCone, originalHomCone, limitEnrichedCone, limitEnrichedProjection, isoDiag]
      rfl
    have heq : φ.map ⟨x⟩ ⟨y⟩ = (hlim.conePointUniqueUpToIso (limit.isLimit _)).hom := by
      apply (limit.isLimit _).hom_ext
      intro k
      erw [IsLimit.conePointUniqueUpToIso_hom_comp]
    rw [heq]
    infer_instance
  have : IsIso φ := isIso_of_bijective_of_hom_isIso φ hbij hmap
  exact asIso φ

@[reassoc]
theorem changeBaseLift_limitEnrichedIso_hom_proj {K : Type w} [SmallCategory K]
    (D : K ⥤ EnrichedCat.{w, u, w} S) (k : K) :
    (changeBaseLift_limitEnrichedIso F D).hom ≫
        limitEnrichedProjection
          (AsSmall.down.{w, w, v} (C := K) ⋙ D ⋙ changeBaseLift.{w, v} F)
          ((AsSmall.up.{w, w, v} (C := K)).obj k) =
      (changeBaseLift.{w, v} F).map (limitEnrichedProjection D k) := by
  dsimp only [changeBaseLift_limitEnrichedIso, asIso_hom]
  exact (limitEnrichedIsLimit _).fac
    (((changeBaseLift.{w, v} F).mapCone (limitEnrichedCone D)).whisker
      (AsSmall.down.{w, w, v} (C := K)))
    ((AsSmall.up.{w, w, v} (C := K)).obj k)

/-- Change of base and object-universe enlargement preserve the original-small
strict enriched limits when the base functor preserves those limits. -/
theorem preservesLimitsOfSize_changeBaseLift :
    PreservesLimitsOfSize.{w, w} (changeBaseLift.{w, v} F) where
  preservesLimitsOfShape {K} := {
    preservesLimit := fun {D} ↦ by
      apply preservesLimit_of_preserves_limit_cone (limitEnrichedIsLimit D)
      let eK : AsSmall.{v} K ≌ K := AsSmall.equiv.{w, w, v}.symm
      let D' := eK.functor ⋙ D ⋙ changeBaseLift.{w, v} F
      let e := changeBaseLift_limitEnrichedIso F D
      apply IsLimit.ofWhiskerEquivalence eK
      refine (limitEnrichedIsLimit D').ofIsoLimit (Cone.ext e fun ⟨k⟩ ↦ ?_).symm
      exact (changeBaseLift_limitEnrichedIso_hom_proj F D k).symm }

end Ordinary

section ReplacementComparison

variable {K : Type w} [SmallCategory K]
  {M : Type*} {N : Type*} [Category* M] [Category* N]
  [ModelCategory M] [ModelCategory N] [HasLimitsOfShape K M] [HasLimitsOfShape K N]

/-- Compare the actual two successive replacements. If the enlarged
replacement induces a weak equivalence on strict limits, the image of
the original cone still exhibits a homotopy limit. -/
theorem isHomotopyLimit_mapCone_of_replacementComparison
    (L : M ⥤ N) [PreservesLimitsOfShape K L]
    (hWeak : ∀ {X Y : M} (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (L.map f))
    {D : K ⥤ M} {c : Cone D} (R : InjectiveFibrantReplacement D)
    (hR : WeakEquivalence (R.comparison c))
    (T : InjectiveFibrantReplacement (R.diagram ⋙ L))
    (hT : WeakEquivalence (limMap T.hom)) :
    IsHomotopyLimit (L.mapCone c) := by
  let RT : InjectiveFibrantReplacement (D ⋙ L) :=
    { diagram := T.diagram
      hom := Functor.whiskerRight R.hom L ≫ T.hom
      weakEquivalence := (diagramWeakEquivalences_iff _).2 (fun j ↦ by
        let := hWeak (R.hom.app j) ((diagramWeakEquivalences_iff _).1 R.weakEquivalence j)
        let := (diagramWeakEquivalences_iff _).1 T.weakEquivalence j
        change WeakEquivalence (L.map (R.hom.app j) ≫ T.hom.app j)
        infer_instance)
      fibrant := T.fibrant }
  have hcomp : RT.comparison (L.mapCone c) =
      L.map (R.comparison c) ≫ (preservesLimitIso L R.diagram).hom ≫ limMap T.hom := by
    apply limit.hom_ext
    intro j
    simp only [InjectiveFibrantReplacement.comparison, Category.assoc, limMap_π,
      preservesLimitIso_hom_π_assoc, limit.lift_π, Cone.postcompose_obj_π,
      RT, Functor.mapCone_π_app, NatTrans.comp_app, Functor.whiskerRight_app]
    rw [← L.map_comp_assoc, ← L.map_comp_assoc, limit.lift_π]
    rfl
  let := hWeak _ hR
  let := hT
  exact ⟨RT, hcomp.symm ▸ inferInstance⟩

end ReplacementComparison

section Homotopy

variable [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{max w v, max w v} S']
  [PreservesLimitsOfSize.{w, w} F]
  [ModelCategory (EnrichedCat.{w, u, w} S)]
  [ModelCategory (EnrichedCat.{max w v, u', max w v} S')]
  [HasLimitsOfSize.{w, w} (EnrichedCat.{w, u, w} S)]
  [HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S')]

/-- A compatible enlargement preserves original-small homotopy-limit cones
when base change preserves enriched weak equivalences and a replacement
of each enlarged injectively fibrant diagram gives a weak equivalence on
strict limits. The replacement comparison refers to the image of the
original diagram and its actual replacement map. -/
theorem changeBaseLift_preservesHomotopyLimit_of_compatibleReplacements
    {K : Type w} [SmallCategory K]
    (hWeak : ∀ {X Y : EnrichedCat.{w, u, w} S} (f : X ⟶ Y), WeakEquivalence f →
      WeakEquivalence ((changeBaseLift.{w, v} F).map f))
    (hReplace : ∀ (P : K ⥤ EnrichedCat.{w, u, w} S), IsInjectivelyFibrant P →
      ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} F),
        WeakEquivalence (limMap T.hom))
    {D : K ⥤ EnrichedCat.{w, u, w} S} {c : Cone D} (hc : IsHomotopyLimit c) :
    IsHomotopyLimit ((changeBaseLift.{w, v} F).mapCone c) := by
  let : PreservesLimitsOfSize.{w, w} (changeBaseLift.{w, v} F) :=
    preservesLimitsOfSize_changeBaseLift F
  obtain ⟨R, hR⟩ := hc
  obtain ⟨T, hT⟩ := hReplace R.diagram R.fibrant
  exact isHomotopyLimit_mapCone_of_replacementComparison
    (changeBaseLift.{w, v} F) hWeak R hR T hT

/-- If enlargement carries every original injectively fibrant diagram to
an injectively fibrant diagram, its enlarged replacement can be the identity. -/
theorem changeBaseLift_preservesHomotopyLimit_of_injectiveFibrancy
    {K : Type w} [SmallCategory K]
    (hWeak : ∀ {X Y : EnrichedCat.{w, u, w} S} (f : X ⟶ Y), WeakEquivalence f →
      WeakEquivalence ((changeBaseLift.{w, v} F).map f))
    (hFib : ∀ (P : K ⥤ EnrichedCat.{w, u, w} S), IsInjectivelyFibrant P →
      IsInjectivelyFibrant (P ⋙ changeBaseLift.{w, v} F))
    {D : K ⥤ EnrichedCat.{w, u, w} S} {c : Cone D} (hc : IsHomotopyLimit c) :
    IsHomotopyLimit ((changeBaseLift.{w, v} F).mapCone c) := by
  refine changeBaseLift_preservesHomotopyLimit_of_compatibleReplacements F hWeak ?_ hc
  intro P hP
  let T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} F) :=
    ⟨_, 𝟙 _, (diagramWeakEquivalences_iff _).2 fun _ ↦ inferInstance, hFib P hP⟩
  refine ⟨T, ?_⟩
  change WeakEquivalence (limMap (𝟙 (P ⋙ changeBaseLift.{w, v} F)))
  infer_instance

/-- The compatible-enlargement criterion supplies the old-small top-cone
preservation required in HTT Corollary A.3.6.18. -/
theorem changeBaseLift_preservesHomotopyLimit_topCone_of_compatibleReplacements
    {A : Type w} [PartialOrder A] [OrderTop A]
    (hWeak : ∀ {X Y : EnrichedCat.{w, u, w} S} (f : X ⟶ Y), WeakEquivalence f →
      WeakEquivalence ((changeBaseLift.{w, v} F).map f))
    (hReplace : ∀ (P : (BelowTop A)ᵒᵖ ⥤ EnrichedCat.{w, u, w} S), IsInjectivelyFibrant P →
      ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} F),
        WeakEquivalence (limMap T.hom))
    (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S) (hc : IsHomotopyLimit (topCone D)) :
    IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} F)) := by
  rw [← topCone_mapCone]
  exact changeBaseLift_preservesHomotopyLimit_of_compatibleReplacements F hWeak hReplace hc

end Homotopy

end

end HigherToposTheory.EnrichedModel
