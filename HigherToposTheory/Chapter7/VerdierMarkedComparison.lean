module

public import HigherToposTheory.Chapter7.VerdierMarkedLifts
public import HigherToposTheory.Chapter7.VerdierMarkedTarget
public import HigherToposTheory.Chapter7.LocalHornLifting
public import HigherToposTheory.Chapter7.HypercoverAugmentation
public import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
public import HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter7.VerdierMarkedTarget

/-!
# DHI Theorem 8.6(c) on strict acyclic marks

For locally fibrant coefficients, the literal marked replacement computes
the pointed homotopy groups of the original fibrant replacement. Each leg
postcomposes the original sphere and uses the same representing path and
the original augmentation. The localized target is reindexed from the
ordinary component overcategory.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace HigherToposTheory.VerdierClasses

open HypercoverIndex HypercoverFiniteRefinement LocalModelStructure StrictLocalLifting
open VerdierRelativeLifting

universe u

noncomputable section

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {V : Index A} {F G : Cᵒᵖ ⥤ SSet.{u}}
  {v : V.obj.left ⟶ F}

section Colimit

variable {n : ℕ}

private theorem leg_natural {D : (Marked V)ᵒᵖ ⥤ Type u} (T : Cocone D)
    {a b : Marked V} (f : b ⟶ a) (x : D.obj (op a)) :
    T.ι.app (op b) (D.map f.op x) = T.ι.app (op a) x :=
  ConcreteCategory.congr_hom (T.w f.op) x

/-- Recognize the source colimit using the actual marked replacement map.
The lifting hypotheses concern the classes at the same strict mark and
their images after another strict marked refinement. -/
def markedReplacement_isColimit (η : F ⟶ G)
    (T : Cocone (markedSource V n (v ≫ η)))
    (hT : ∀ a, Function.Bijective (T.ι.app (op a)))
    (hLift : ∀ (a : Marked V) (y : SphereClasses n (mark a).hom.left (v ≫ η)),
      ∃ (b : Marked V) (r : b ⟶ a) (x : SphereClasses n (mark b).hom.left v),
        (markedReplacement η).app (op b) x = (markedSource V n (v ≫ η)).map r.op y)
    (hEq : ∀ (a : Marked V) (x y : SphereClasses n (mark a).hom.left v),
      (markedReplacement η).app (op a) x = (markedReplacement η).app (op a) y →
      ∃ (b : Marked V) (r : b ⟶ a), (markedSource V n v).map r.op x =
        (markedSource V n v).map r.op y) :
    IsColimit ((Cocone.precompose (markedReplacement η)).obj T) := by
  let M := markedSource V n v
  let t := (Cocone.precompose (markedReplacement η)).obj T
  have hsurj (y : t.pt) : ∃ i xi, y = t.ι.app i xi := by
    let a := marked (𝟙 V) StrictLocalLifting.StrictLocalAcyclic.id
    obtain ⟨g, hg⟩ := (hT a).2 y
    obtain ⟨b, r, x, hx⟩ := hLift a g
    refine ⟨op b, x, hg.symm.trans ?_⟩
    change T.ι.app (op a) g = T.ι.app (op b) ((markedReplacement η).app (op b) x)
    rw [hx, leg_natural T r]
  have hinj (i j : (Marked V)ᵒᵖ) (xi : M.obj i) (xj : M.obj j)
      (h : t.ι.app i xi = t.ι.app j xj) :
      ∃ (k : (Marked V)ᵒᵖ) (f : i ⟶ k) (g : j ⟶ k), M.map f xi = M.map g xj := by
    obtain ⟨b, ⟨r⟩, ⟨s⟩⟩ := marked_joint i.unop j.unop
    have he : t.ι.app (op b) (M.map r.op xi) = t.ι.app (op b) (M.map s.op xj) :=
      (leg_natural t r xi).trans (h.trans (leg_natural t s xj).symm)
    have hbb := (hT b).1 he
    obtain ⟨c, u, hu⟩ := hEq b _ _ hbb
    refine ⟨op c, r.op ≫ u.op, s.op ≫ u.op, ?_⟩
    rw [Functor.map_comp, Functor.map_comp]
    exact hu
  exact Types.FilteredColimit.isColimitOf M t hsurj hinj


end Colimit

section Augmentation

variable (J) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)

include hMcof hMw in
/-- The original hypercover augmentation is a weak equivalence on the
actual Kan mapping spaces into the model-fibrant replacement. -/
theorem mappingAugmentation (hG : letI := M; IsFibrant G)
    {U : Cᵒᵖ ⥤ SSet.{u}} {q : U ⟶ representableSSet X}
    (hq : IsHypercover J q) :
    (BaseMap X G).KanComplex ∧
      (simplicialPresheafMappingSpace U G).KanComplex ∧
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G q) := by
  let := M
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  let : IsFibrant G := hG
  let : IsCofibrant U := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof U
  let : IsCofibrant (representableSSet X) :=
    isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof _
  have hT := isModelCompatible_local J M hMcof hMw
  have hq' : weakEquivalences _ q := by
    rw [hMw]
    exact hypercover_isLocalEquivalence J hq
  let : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map q) :=
    Localization.inverts _ _ q hq'
  exact ⟨T.mappingKanComplex hT _ _, T.mappingKanComplex hT _ _,
    (isIso_derivedMappingInto_map_iff T hT G q).1 inferInstance⟩

include hMcof hMw in
/-- Equality of the marked replacement classes gives a single cylinder on the
same strict marked stage. Both endpoints are the original postcomposed spheres,
and the cylinder fixes the pulled-back point throughout. -/
theorem sphereRel_of_markedReplacement_class_eq (hG : letI := M; IsFibrant G)
    (η : F ⟶ G) {n : ℕ} (a : Marked V)
    {f g : SphereMaps n (mark a).hom.left v}
    (h : (markedReplacement η).app (op a) (Quot.mk _ f) =
      (markedReplacement η).app (op a) (Quot.mk _ g)) :
    SphereRel (postSphere f η) (postSphere g η) := by
  let := (mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.obj.left.property)).2.1
  rw [markedReplacement_app_mk, markedReplacement_app_mk] at h
  exact sphereRel_of_class_eq h

end Augmentation

/-- Reindex the original target cocone along the opposite of the initial
forgetful functor from the strict marked slice. -/
@[expose] def markedTargetColimit (V : Index A) (n : ℕ) (p : BaseMap X G _⦋0⦌)
    [(BaseMap X G).KanComplex]
    (hKan : ∀ a : Index A, (simplicialPresheafMappingSpace a.obj.left G).KanComplex)
    (hAug : ∀ a : Index A, simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp G a.obj.hom)) :
    ColimitCocone ((markedToComponents V).op ⋙ pointedTarget n p hKan hAug V) := by
  let := markedToComponents_initial V
  exact Functor.Final.colimitCoconeComp (markedToComponents V).op
    (pointedTargetColimit n p hKan hAug V)

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (η : F ⟶ G) (v : V.obj.left ⟶ F) (hG : letI := M; IsFibrant G)

include hMcof hMw hG in
/-- A local-model fibrant presheaf is pointwise Kan. -/
theorem pointwiseKan_of_localFibrant : ∀ T, (G.obj T).KanComplex := by
  have h : letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsFibrant G := by
    refine isFibrant_of_trivialCofibrations_le M (projectiveKanQuillenModelCategory Cᵒᵖ) ?_ G hG
    intro A B f hf
    refine ⟨projective_cofibrations_le C M hMcof _ hf.1, ?_⟩
    have hw := hf.2
    change (letI := projectiveKanQuillenModelCategory Cᵒᵖ; weakEquivalences _ f) at hw
    rw [projectiveKanQuillenModelCategory_weakEquivalences] at hw
    change (letI := M; weakEquivalences _ f)
    rw [hMw]
    exact diagramWeakEquivalences_le_localEquivalences J _ hw
  intro T
  exact (congrFun bifibrantObjects_top_eq (G.obj T)).mp (kan_of_isFibrant_projective C G h T)


private theorem localHornLifts_of_pointwiseKan {P : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ T, (P.obj T).KanComplex) : LocalHornLifts J (terminal.from P) := by
  intro n k
  rw [locallyLift_iff_exists]
  intro T a b _
  refine ⟨⊤, J.top_mem T, fun W q _ => ?_⟩
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling _).1 (hP (op W)) n k (a ≫ P.map q.op)
  let hterm := IsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj (op W)) _
    (terminalIsTerminal (C := Cᵒᵖ ⥤ SSet.{u}))
  exact ⟨l, hl, hterm.hom_ext _ _⟩

variable {v} in
include hMcof hMw hG in
/-- Equality after the actual local-model fibrant replacement can be read back
on one strict acyclic refinement of the original marked stage. The source
presheaf need only have local horn lifts. -/
theorem markedReplacement_inj_refine_of_locallyFibrant {n : ℕ}
    (hη : IsLocalEquivalence J η) (hF : LocalHornLifts J (terminal.from F))
    (a : Marked V) (x y : SphereClasses n (mark a).hom.left v)
    (h : (markedReplacement η).app (op a) x = (markedReplacement η).app (op a) y) :
    ∃ (b : Marked V) (r : b ⟶ a), (markedSource V n v).map r.op x =
      (markedSource V n v).map r.op y := by
  obtain ⟨f, rfl⟩ := Quot.mk_surjective x
  obtain ⟨g, rfl⟩ := Quot.mk_surjective y
  have hrel := sphereRel_of_markedReplacement_class_eq J M hMcof hMw hG η a h
  have hGlocal := localHornLifts_of_pointwiseKan (J := J) (pointwiseKan_of_localFibrant M hMcof hMw hG)
  obtain ⟨b, r, hr⟩ := markedSphereRel_refine_of_locallyFibrant hη hF hGlocal a f g hrel
  refine ⟨b, r, ?_⟩
  rw [markedSource_map_mk, markedSource_map_mk]
  exact Quot.sound hr

variable {v} in
include hMcof hMw hG in
/-- In every degree, a target cocone with bijective legs computes the source
colimit via the actual replacement of a locally fibrant coefficient. -/
def markedReplacement_isColimit_of_locallyFibrant {n : ℕ}
    (hη : IsLocalEquivalence J η) (hF : LocalHornLifts J (terminal.from F))
    (T : Cocone (markedSource V n (v ≫ η)))
    (hT : ∀ a, Function.Bijective (T.ι.app (op a))) :
    IsColimit ((Cocone.precompose (markedReplacement η)).obj T) :=
  markedReplacement_isColimit η T hT
    (markedReplacement_surj_refine_of_locallyFibrant hη hF
      (localHornLifts_of_pointwiseKan (pointwiseKan_of_localFibrant M hMcof hMw hG)))
    (markedReplacement_inj_refine_of_locallyFibrant M hMcof hMw η hG hη hF)

section Positive

variable (n : ℕ) (p : BaseMap X G _⦋0⦌)
  (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
  (h₀ : pathEnd d 0 = simplicialPresheafMappingVertexEquiv V.obj.left G (v ≫ η))
  (h₁ : pathEnd d 1 = pointRestriction V p)

/-- The original pointed target for the model-fibrant replacement. -/
@[expose] def pointedLocalDiagram (V : Index A) : (OverV V)ᵒᵖ ⥤ Type u := by
  let aug (a : Index A) := mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)
  let := (aug V).1
  exact pointedTarget n p (fun a => (aug a).2.1) (fun a => (aug a).2.2) V

/-- Its original augmentation cocone, before reindexing along the marks. -/
@[expose] def pointedLocalColimit (V : Index A) : ColimitCocone (pointedLocalDiagram M hMcof hMw hG n p V) := by
  let aug (a : Index A) := mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)
  let := (aug V).1
  exact pointedTargetColimit n p (fun a => (aug a).2.1) (fun a => (aug a).2.2) V

/-- The original replacement spheres followed by the fixed path transport
agree naturally with the coinitial restriction of the actual localized diagram. -/
def markedLocalCoordinates :
    markedSource V (n + 1) (v ≫ η) ≅
      (markedToComponents V).op ⋙ pointedLocalDiagram M hMcof hMw hG n p V := by
  let aug (a : Index A) := mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)
  let := (aug V).1
  exact markedSphereStartIso V n (v ≫ η) (fun a => (aug a).2.1) d h₀ ≪≫
    markedPathTargetIso V n p (fun a => (aug a).2.1) (fun a => (aug a).2.2) d h₁


variable (hη : IsLocalEquivalence J η)

section LocallyFibrant

variable (hF : LocalHornLifts J (terminal.from F))

/-- The source colimit is computed on strict acyclic marks over V. Its legs
are given by the actual replacement and transport along the one chosen path.
The target cocone is the original localized cocone pulled back from the
component overcategory. -/
@[expose] def pointedMarkedLocalComparison_of_locallyFibrant :
    ColimitCocone (markedSource V (n + 1) v) := by
  let coords := markedLocalCoordinates M hMcof hMw η v hG n p d h₀ h₁
  let aug (a : Index A) := mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)
  let := (aug V).1
  let t := markedTargetColimit V n p (fun a => (aug a).2.1) (fun a => (aug a).2.2)
  let T := (Cocone.precompose coords.hom).obj t.cocone
  refine ⟨(Cocone.precompose (markedReplacement η)).obj T,
    markedReplacement_isColimit_of_locallyFibrant M hMcof hMw η hG hη hF T (fun a => ?_)⟩
  let e := (pointedTargetIso n p (fun a => (aug a).2.1) (fun a => (aug a).2.2) V).app
    (op ((markedToComponents V).obj a))
  change Function.Bijective (fun z => e.hom (coords.hom.app (op a) z))
  exact e.toEquiv.bijective.comp (coords.app (op a)).toEquiv.bijective

/-- The original sphere enters the chosen path coordinates after actual postcomposition. -/
theorem pointedMarkedLocalComparison_of_locallyFibrant_leg
    (a : Marked V) (f : SphereMaps (n + 1) (mark a).hom.left v) :
    (pointedMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG n p d h₀ h₁ hη hF).cocone.ι.app
        (op a) (Quot.mk _ f) =
      (pointedLocalColimit M hMcof hMw hG n p V).cocone.ι.app
        (op ((markedToComponents V).obj a))
        ((markedLocalCoordinates M hMcof hMw η v hG n p d h₀ h₁).hom.app
          (op a) (Quot.mk _ (postSphere f η))) := by
  rfl

/-- The positive-degree comparison for locally fibrant coefficients is bijective. -/
theorem pointedMarkedLocalComparison_of_locallyFibrant_bijective
    [HasColimit (markedSource V (n + 1) v)] :
    Function.Bijective (colimit.desc (markedSource V (n + 1) v)
      (pointedMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG n p d h₀ h₁ hη hF).cocone) := by
  let T := pointedMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG n p d h₀ h₁ hη hF
  exact ((colimit.isColimit _).coconePointUniqueUpToIso T.isColimit).toEquiv.bijective

end LocallyFibrant

variable (hF : ∀ T, (F.obj T).KanComplex)

/-- The positive-degree comparison for pointwise Kan coefficients. -/
@[expose] def pointedMarkedLocalComparison : ColimitCocone (markedSource V (n + 1) v) :=
  pointedMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG n p d h₀ h₁ hη
    (by exact localHornLifts_of_pointwiseKan hF)

/-- The original colimit leg on a literal sphere applies the actual replacement
before entering the chosen path coordinates. -/
theorem pointedMarkedLocalComparison_leg (a : Marked V) (f : SphereMaps (n + 1) (mark a).hom.left v) :
    (pointedMarkedLocalComparison M hMcof hMw η v hG n p d h₀ h₁ hη hF).cocone.ι.app
        (op a) (Quot.mk _ f) =
      (pointedLocalColimit M hMcof hMw hG n p V).cocone.ι.app
        (op ((markedToComponents V).obj a))
        ((markedLocalCoordinates M hMcof hMw η v hG n p d h₀ h₁).hom.app
          (op a) (Quot.mk _ (postSphere f η))) := by
  rfl

/-- The map induced on any chosen source colimit by the actual replacement
cocone is bijective. The comparison itself supplies existence of the source colimit. -/
theorem pointedMarkedLocalComparison_bijective [HasColimit (markedSource V (n + 1) v)] :
    Function.Bijective (colimit.desc (markedSource V (n + 1) v)
      (pointedMarkedLocalComparison M hMcof hMw η v hG n p d h₀ h₁ hη hF).cocone) :=
  pointedMarkedLocalComparison_of_locallyFibrant_bijective M hMcof hMw η v hG n p d h₀ h₁ hη
    (localHornLifts_of_pointwiseKan hF)


end Positive

section Zero

@[expose] def zeroMarkedTargetColimit (V : Index A) (G : Cᵒᵖ ⥤ SSet.{u}) :
    ColimitCocone ((markedToComponents V).op ⋙
      ((CategoryTheory.Functor.const (OverV V)ᵒᵖ).obj (π₀ (BaseMap X G)))) := by
  let := markedToComponents_initial V
  let : IsConnected (OverV V)ᵒᵖ := isConnected_of_hasInitial _
  exact Functor.Final.colimitCoconeComp (markedToComponents V).op
    ⟨constCocone _ _, isColimitConstCocone _ _⟩

variable (hη : IsLocalEquivalence J η)

section LocallyFibrant

variable (hF : LocalHornLifts J (terminal.from F))

/-- In degree zero the free vertex of the literal sphere gives the
component comparison under the same actual replacement. -/
@[expose] def zeroMarkedLocalComparison_of_locallyFibrant : ColimitCocone (markedSource V 0 v) := by
  let aug (a : Index A) := mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)
  let coords := markedZeroTargetIso (fun a => (aug a).2.1) (fun a => (aug a).2.2) V (v ≫ η)
  let T := (Cocone.precompose coords.hom).obj (zeroMarkedTargetColimit V G).cocone
  exact ⟨(Cocone.precompose (markedReplacement η)).obj T,
    markedReplacement_isColimit_of_locallyFibrant M hMcof hMw η hG hη hF T
      (fun a => (coords.app (op a)).toEquiv.bijective)⟩

/-- The degree-zero map out of any chosen source colimit is bijective. -/
theorem zeroMarkedLocalComparison_of_locallyFibrant_bijective [HasColimit (markedSource V 0 v)] :
    Function.Bijective (colimit.desc (markedSource V 0 v)
      (zeroMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG hη hF).cocone) :=
  ((colimit.isColimit _).coconePointUniqueUpToIso
    (zeroMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG hη hF).isColimit).toEquiv.bijective

/-- The actual zero-degree leg postcomposes the original sphere by the replacement. -/
theorem zeroMarkedLocalComparison_of_locallyFibrant_leg
    (a : Marked V) (f : SphereMaps 0 (mark a).hom.left v) :
    (zeroMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG hη hF).cocone.ι.app
        (op a) (Quot.mk _ f) =
      markedZeroAugEquiv (v ≫ η)
        (fun a => (mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)).2.1)
        (fun a => (mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)).2.2)
        a (Quot.mk _ (postSphere f η)) := by
  rfl

end LocallyFibrant

variable (hF : ∀ T, (F.obj T).KanComplex)

/-- The degree-zero comparison for pointwise Kan coefficients. -/
@[expose] def zeroMarkedLocalComparison : ColimitCocone (markedSource V 0 v) :=
  zeroMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG hη
    (by exact localHornLifts_of_pointwiseKan hF)

/-- The degree-zero map out of any chosen source colimit is bijective. -/
theorem zeroMarkedLocalComparison_bijective [HasColimit (markedSource V 0 v)] :
    Function.Bijective (colimit.desc (markedSource V 0 v)
      (zeroMarkedLocalComparison M hMcof hMw η v hG hη hF).cocone) :=
  zeroMarkedLocalComparison_of_locallyFibrant_bijective M hMcof hMw η v hG hη
    (localHornLifts_of_pointwiseKan hF)

/-- The actual zero-degree leg postcomposes the original sphere by the replacement. -/
theorem zeroMarkedLocalComparison_leg (a : Marked V) (f : SphereMaps 0 (mark a).hom.left v) :
    (zeroMarkedLocalComparison M hMcof hMw η v hG hη hF).cocone.ι.app
        (op a) (Quot.mk _ f) =
      markedZeroAugEquiv (v ≫ η)
        (fun a => (mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)).2.1)
        (fun a => (mappingAugmentation J M hMcof hMw hG (A.isHypercover _ a.property)).2.2)
        a (Quot.mk _ (postSphere f η)) := by
  rfl

variable {a : Index A}

/-- The specified path representing the original global point by the strict map at V. -/
abbrev RepresentsBasepoint (v : V.obj.left ⟶ F) (η : F ⟶ G) (p : BaseMap X G _⦋0⦌) :=
  SSet.Edge (simplicialPresheafMappingVertexEquiv V.obj.left G (v ≫ η)) (pointRestriction V p)

/-- Restrict the chosen path itself, with both endpoints written using the original maps. -/
def RepresentsBasepoint.restrict {v : V.obj.left ⟶ F} {η : F ⟶ G} {p : BaseMap X G _⦋0⦌}
    (h : RepresentsBasepoint v η p) (q : a ⟶ V) :
    SSet.Edge (simplicialPresheafMappingVertexEquiv a.obj.left G (q.hom.left ≫ v ≫ η))
      (pointRestriction a p) := by
  let pre := simplicialPresheafMappingPrecomp G q.hom.left
  refine (h.map pre).ofEq ?_ ?_
  · apply NatTrans.ext
    funext U
    ext m z
    rfl
  · have he : simplicialPresheafMappingPrecomp G V.obj.hom ≫ pre =
      simplicialPresheafMappingPrecomp G a.obj.hom := by
      rw [← simplicialPresheafMappingPrecomp_comp, Over.w q.hom]
    exact congrArg (fun f : BaseMap X G ⟶ simplicialPresheafMappingSpace a.obj.left G =>
      f.app (op ⦋0⦌) p) he


/-- The constant zero-sphere at a strict mark maps to the component of the
given original global point along the chosen representing edge. -/
theorem zeroMarkedLocalComparison_of_locallyFibrant_constant
    (hFlocal : LocalHornLifts J (terminal.from F)) (a : Marked V)
    {p : BaseMap X G _⦋0⦌} (path : RepresentsBasepoint v η p) :
    (zeroMarkedLocalComparison_of_locallyFibrant M hMcof hMw η v hG hη hFlocal).cocone.ι.app
        (op a) (Quot.mk _ (constantSphere 0 (mark a).hom.left v)) = π₀.mk p := by
  have hpost : postSphere (constantSphere 0 (mark a).hom.left v) η =
      constantSphere 0 (mark a).hom.left (v ≫ η) := by
    apply Subtype.ext
    change (presheafTensorFst _ _ ≫ (mark a).hom.left ≫ v) ≫ η = _
    simp only [constantSphere, Category.assoc]
  rw [zeroMarkedLocalComparison_of_locallyFibrant_leg, hpost]
  let aug (b : Index A) := mappingAugmentation J M hMcof hMw hG (A.isHypercover _ b.property)
  let := (aug a.obj.left).2.1
  let e := zeroAugEquiv (fun b => (aug b).2.2) a.obj.left
  change e.symm (sphereZeroClassesEquiv (mark a).hom.left (v ≫ η)
    (Quot.mk _ (constantSphere 0 (mark a).hom.left (v ≫ η)))) = _
  rw [sphereZeroClassesEquiv_constant]
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change π₀.mk (literalPoint (mark a).hom.left (v ≫ η)) =
    mapπ₀ (simplicialPresheafMappingPrecomp G a.obj.left.obj.hom) (π₀.mk p)
  rw [mapπ₀_mk]
  exact π₀.sound (path.restrict (mark a))

/-- The pointwise Kan comparison takes the constant zero-sphere to the given global component. -/
theorem zeroMarkedLocalComparison_constant (a : Marked V)
    {p : BaseMap X G _⦋0⦌} (path : RepresentsBasepoint v η p) :
    (zeroMarkedLocalComparison M hMcof hMw η v hG hη hF).cocone.ι.app
        (op a) (Quot.mk _ (constantSphere 0 (mark a).hom.left v)) = π₀.mk p :=
  zeroMarkedLocalComparison_of_locallyFibrant_constant M hMcof hMw η v hG hη
    (localHornLifts_of_pointwiseKan hF) a path

end Zero

end

end HigherToposTheory.VerdierClasses
