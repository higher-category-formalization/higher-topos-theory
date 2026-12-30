module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import HigherToposTheory.Chapter2.HFinalInvariance
public import HigherToposTheory.Chapter4.InitialObjectDuality
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter5.FactorizationHelpers

/-!
# The relations of HTT Lemma 6.3.4.2

For a small family of cones `f̄_a : K_a ▷ → C`, choose a colimit `D_a` of `j ∘ f_a` in
`P(C)`. The cone `j ∘ f̄_a` gives a map of cones from the colimit, that is an edge of the
undercategory `P(C)_{j f_a /}`; its projection is the relation `s_a : D_a → j(C_a)` of the
printed proof. Let `X = S⁻¹ P(C)` be the full subcategory of `S`-local presheaves for
`S = {s_a}` and `L` a left adjoint of its inclusion.

The comparison `isInfinityColimit_iff_isIso_projection` says that a cone receiving an edge of
the undercategory from a colimit cone is a colimit exactly when the projected edge is an
equivalence. It gives clause (2) on `X`: `L ∘ j ∘ f̄_a` is a colimit diagram.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-! ### Edges of undercategories out of colimit cones -/

section ConeComparison

variable {K Y : SSet.{u}} [Y.Quasicategory] {p : K ⟶ Y}

/-- A vertex of `Y_{p/}` which receives an edge from a colimit of `p` is a colimit of `p`
exactly when the projection of the edge to `Y` is an equivalence. -/
theorem isInfinityColimit_iff_isIso_projection {c₀ c₁ : (simplicialUndercategory p) _⦋0⦌}
    (t : Edge c₀ c₁) (h₀ : IsInfinityColimit p c₀) :
    IsInfinityColimit p c₁ ↔
      IsIso (HomotopyCategory.homMk (t.map (simplicialUndercategoryProjection p))) := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hH₀ : SimplicialMap.IsHInitial c₀ := (SimplicialMap.isHInitial_iff_isInitial c₀).2 h₀
  constructor
  · intro h₁
    have hH₁ : SimplicialMap.IsHInitial c₁ := (SimplicialMap.isHInitial_iff_isInitial c₁).2 h₁
    obtain ⟨i₀⟩ := hH₀.isInitial_homotopyCategory
    obtain ⟨i₁⟩ := hH₁.isInitial_homotopyCategory
    have : IsIso (HomotopyCategory.homMk t) := by
      rw [show HomotopyCategory.homMk t = (i₀.uniqueUpToIso i₁).hom from i₀.hom_ext _ _]
      infer_instance
    change IsIso ((mapHomotopyCategory (simplicialUndercategoryProjection p)).map
      (HomotopyCategory.homMk t))
    infer_instance
  · intro ht
    have : IsIso (HomotopyCategory.homMk t) := isIso_homMk_of_isLeftFibration _
      (isLeftFibration_simplicialUndercategoryProjection p) t ht
    exact (SimplicialMap.isHInitial_iff_isInitial c₁).1
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
        (asIso (HomotopyCategory.homMk t))).1 hH₀)

omit [Y.Quasicategory] in
/-- The projection `Y_{p/} → Y` takes a cone to its apex. -/
theorem simplicialUndercategoryProjection_app_vertex (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) c =
      colimitConeApex (simplicialUndercategoryVertexEquiv p c).val := by
  calc _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryProjection p) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    _ = _ := by
        rw [simplicialUndercategoryProjection_homEquiv,
          ← simplicialUndercategoryVertexEquiv_apply_val]

end ConeComparison

theorem edgeSource_yonedaEquiv_symm {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    edgeSource (SSet.yonedaEquiv.symm e.edge) = x := by
  change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) = x
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, ← SimplexCategory.δ_one_eq_const]
  exact e.src_eq

theorem edgeTarget_yonedaEquiv_symm {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    edgeTarget (SSet.yonedaEquiv.symm e.edge) = y := by
  change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) = y
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, ← SimplexCategory.δ_zero_eq_const]
  exact e.tgt_eq

section Relations

variable {C : SSet.{u}} {ι : Type u} {shape : ι → SSet.{u}}
  (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)

/-- Lifted shapes are degreewise small. -/
theorem small_liftedShape (K : SSet.{u}) :
    FunctorToTypes.Small.{u} (IndAmbient.lift.{u, u + 1}.obj K) :=
  fun d ↦ Small.mk' (Equiv.ulift : ULift.{u + 1} (K.obj d) ≃ K.obj d)

attribute [local instance] small_liftedShape

/-- The Yoneda image `j ∘ f̄_a` of a given cone. -/
def yonedaCone (a : ι) :
    simplicialRightCone (IndAmbient.lift.{u, u + 1}.obj (shape a)) ⟶ presheaves C :=
  IndAmbient.liftCone.{u, u + 1} (cone a) ≫ printedYonedaEmbedding C

/-- The Yoneda image `j ∘ f_a` of the base of a given cone. -/
abbrev yonedaBase (a : ι) : IndAmbient.lift.{u, u + 1}.obj (shape a) ⟶ presheaves C :=
  simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫ yonedaCone cone a

/-- The cone `j ∘ f̄_a` as a vertex of the undercategory of its base. -/
abbrev yonedaConeVertex (a : ι) : (simplicialUndercategory (yonedaBase cone a)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv _).symm ⟨yonedaCone cone a, rfl⟩

/-- A colimit `D_a` of `j ∘ f_a`, with a map of cones to `j ∘ f̄_a`. -/
structure RelationData (a : ι) where
  /-- The colimit cone. -/
  colimit : (simplicialUndercategory (yonedaBase cone a)) _⦋0⦌
  isColimit : IsInfinityColimit (yonedaBase cone a) colimit
  /-- The map of cones. -/
  edge : Edge colimit (yonedaConeVertex cone a)

theorem nonempty_relationData (a : ι) : Nonempty (RelationData cone a) := by
  obtain ⟨q, hq, hc⟩ := (exists_limitAndColimitDiagrams_presheaves (yonedaBase cone a)).2
  let c := (simplicialUndercategoryVertexEquiv (yonedaBase cone a)).symm ⟨q, hq⟩
  have hc' : IsInfinityColimit (yonedaBase cone a) c := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc
  obtain ⟨e, h₁, h₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hc'
    (yonedaConeVertex cone a)
  exact ⟨⟨c, hc', Edge.mk e h₁ h₀⟩⟩

/-- The chosen relation data. -/
def relationData (a : ι) : RelationData cone a := (nonempty_relationData cone a).some

/-- The relation `s_a : D_a → j(C_a)` of the printed proof. -/
def relationEdge (a : ι) : Edge ((simplicialUndercategoryProjection (yonedaBase cone a)).app _
      (relationData cone a).colimit)
    ((simplicialUndercategoryProjection (yonedaBase cone a)).app _ (yonedaConeVertex cone a)) :=
  (relationData cone a).edge.map (simplicialUndercategoryProjection (yonedaBase cone a))

/-- The relation as a simplicial map from the interval. -/
def relation (a : ι) : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
  SSet.yonedaEquiv.symm (relationEdge cone a).edge

/-- The set `S` of relations. -/
def relations : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) := Set.range (relation cone)

instance : Small.{u} (relations cone) := by
  unfold relations; infer_instance

end Relations

/-! ### The localization `X = S⁻¹ P(C)` -/

section Localization

variable {C : SSet.{u}} {ι : Type u} {shape : ι → SSet.{u}}
  (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)

attribute [local instance] small_liftedShape

/-- The full subcategory `X = S⁻¹ P(C)` of presheaves local for the relations. -/
abbrev localPresheaves : (presheaves C).Subcomplex :=
  fullSubcategory (presheaves C) (localObjectProperty (relations cone))

theorem exists_localization : ∃ L : presheaves C ⟶ (localPresheaves cone : SSet.{u + 1}),
    IsQuasicategoryLeftAdjoint L (localPresheaves cone).ι :=
  isReflectiveSubcategory_localObjects_presheaves (relations cone)

/-- A left adjoint `L : P(C) → X` of the inclusion. -/
def localization : presheaves C ⟶ (localPresheaves cone : SSet.{u + 1}) :=
  (exists_localization cone).choose

theorem localization_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (localization cone) (localPresheaves cone).ι :=
  (exists_localization cone).choose_spec

instance quasicategory_localPresheaves :
    (localPresheaves cone : SSet.{u + 1}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- The localization admits small colimits. -/
theorem admitsSmallColimits_localPresheaves :
    PresheafAmbient.AdmitsSmallColimits.{u} (localPresheaves cone : SSet.{u + 1}) :=
  (localization_isLeftAdjoint cone).admitsSmallColimits (isFullyFaithful_fullSubcategory_ι _)
    (printedPresheaves_admitsSmallColimits C)

/-- The relations are `S`-local equivalences. -/
theorem relation_mem_invertedArrows (a : ι) : relation cone a ∈ invertedArrows (localization cone) := by
  rw [invertedArrows_eq_stronglySaturatedClosure_presheaves (relations cone)
    (localization_isLeftAdjoint cone)]
  exact subset_stronglySaturatedClosure _ ⟨a, rfl⟩

theorem relations_subset_invertedArrows : relations cone ⊆ invertedArrows (localization cone) := by
  rintro _ ⟨a, rfl⟩
  exact relation_mem_invertedArrows cone a

/-- The localization inverts each relation. -/
theorem isIso_localization_relationEdge (a : ι) :
    IsIso (HomotopyCategory.homMk ((relationEdge cone a).map (localization cone))) := by
  obtain ⟨e⟩ := relation_mem_invertedArrows cone a
  refine isIso_homMk_of_edge_eq _ _ ?_ ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨e⟩)
  rw [Edge.mk'_edge, Edge.map_edge, SSet.yonedaEquiv_comp, relation, Equiv.apply_symm_apply]

/-- Clause (2) in `X`: each `L ∘ j ∘ f̄_a` is a colimit diagram. -/
theorem isColimitDiagram_yonedaCone_localization (a : ι) :
    IsColimitDiagram (yonedaCone cone a ≫ localization cone) := by
  let L := localization cone
  let p := yonedaBase cone a
  let post := simplicialUndercategoryPostcomp p L
  let d := relationData cone a
  have hval (c : (simplicialUndercategory p) _⦋0⦌) :
      (simplicialUndercategoryVertexEquiv (p ≫ L) (post.app (op ⦋0⦌) c)).val =
        (simplicialUndercategoryVertexEquiv p c).val ≫ L :=
    simplicialUndercategoryVertexEquiv_postcomp p L c
  have h₀ : IsInfinityColimit (p ≫ L) (post.app (op ⦋0⦌) d.colimit) := by
    rw [isInfinityColimit_iff_isColimitDiagram, hval]
    exact (localization_isLeftAdjoint cone).isColimitDiagram_comp _
      ((isInfinityColimit_iff_isColimitDiagram p _).1 d.isColimit)
  have hproj : post ≫ simplicialUndercategoryProjection (p ≫ L) =
      simplicialUndercategoryProjection p ≫ L :=
    simplicialUndercategoryChange_projection _ _ _ _
  have hedge : ((d.edge.map post).map (simplicialUndercategoryProjection (p ≫ L))).edge =
      ((relationEdge cone a).map L).edge := by
    simp only [Edge.map_edge, relationEdge, d]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hproj, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  have h₁ := (isInfinityColimit_iff_isIso_projection (d.edge.map post) h₀).2
    (isIso_homMk_of_edge_eq _ _ hedge.symm (isIso_localization_relationEdge cone a))
  rw [isInfinityColimit_iff_isColimitDiagram, hval, Equiv.apply_symm_apply] at h₁
  exact h₁

end Localization

end

end HigherToposTheory.ColimitCompletion
