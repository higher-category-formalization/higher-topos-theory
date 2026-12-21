module

public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Split augmented simplicial colimits

[HTT Lemma 6.1.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=571),
printed pp. 553–554.

Endpoint adjunction from the ordinary simplex category is cofinal after taking
opposites. For each marked ordinal, a map out of an ordinary ordinal with an
adjoined endpoint is determined by its restriction to the ordinary elements.
This gives an initial object of the relevant structured arrow category. The
cone at the empty ordinal then restricts to the original augmented diagram.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

/-- The skeletal endpoint simplex category `Δ∞`. The object of size `n` represents
the ordinal `Fin n` with a new endpoint, realized as `Fin (n + 1)` with marked last element. -/
@[ext]
structure EndpointSimplexCategory where
  /-- The cardinality of the original ordinal. -/
  size : ℕ

namespace EndpointSimplexCategory

/-- Maps of finite ordinals with an adjoined endpoint preserve that endpoint. -/
@[expose] def Hom (a b : EndpointSimplexCategory) :=
  {f : Fin (a.size + 1) →o Fin (b.size + 1) // f (Fin.last a.size) = Fin.last b.size}

instance : SmallCategory EndpointSimplexCategory where
  Hom := Hom
  id a := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨g.val.comp f.val, by
    change g.val (f.val _) = _
    rw [f.property, g.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The empty ordinal, with only the new endpoint. -/
@[expose] def empty : EndpointSimplexCategory := ⟨0⟩

/-- The unique morphism from the empty ordinal. -/
@[expose] def emptyHom (a : EndpointSimplexCategory) : empty ⟶ a :=
  ⟨⟨fun _ ↦ Fin.last a.size, fun _ _ _ ↦ le_rfl⟩, rfl⟩

/-- Without taking opposites, the empty ordinal is initial in `Δ∞`. -/
def isInitialEmpty : IsInitial empty :=
  IsInitial.ofUniqueHom emptyHom fun a f ↦ by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    have hi : i = Fin.last 0 := @Subsingleton.elim (Fin 1) _ _ _
    subst i
    change f.val (Fin.last 0) = Fin.last a.size
    exact f.property

/-- Extend a map on the ordinary elements by sending the new endpoint to the endpoint. -/
@[expose] def extendLast {n m : ℕ} (f : Fin n →o Fin (m + 1)) :
    (⟨n⟩ : EndpointSimplexCategory) ⟶ ⟨m⟩ := by
  have h : Monotone (Fin.lastCases (Fin.last m) f) := by
    intro i j
    induction j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact fun _ ↦ Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact fun h ↦ (not_le_of_gt (Fin.castSucc_lt_last j) h).elim
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        exact fun h ↦ f.monotone (Fin.castSucc_le_castSucc_iff.mp h)
  exact ⟨⟨_, h⟩, by change Fin.lastCases (Fin.last m) f (Fin.last n) = Fin.last m; simp⟩

@[simp]
theorem extendLast_castSucc {n m : ℕ} (f : Fin n →o Fin (m + 1)) (i : Fin n) :
    (extendLast f).val i.castSucc = f i := by
    change Fin.lastCases (Fin.last m) f i.castSucc = f i
    exact Fin.lastCases_castSucc i

/-- The ordinary inclusion adds the endpoint to each ordinal and each map. -/
@[expose] def ordinaryInclusion : SimplexCategory ⥤ EndpointSimplexCategory where
  obj a := ⟨a.len + 1⟩
  map f := extendLast (Fin.castSuccOrderEmb.toOrderHom.comp f.toOrderHom)
  map_id a := by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact (extendLast _).property
    · exact extendLast_castSucc _ j
  map_comp f g := by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change (extendLast _).val (Fin.last _) =
        (extendLast _).val ((extendLast _).val (Fin.last _))
      rw [(extendLast _).property, (extendLast _).property, (extendLast _).property]
    · change (extendLast _).val j.castSucc =
        (extendLast _).val ((extendLast _).val j.castSucc)
      rw [extendLast_castSucc, extendLast_castSucc]
      change (g.toOrderHom (f.toOrderHom j)).castSucc =
        (extendLast _).val (f.toOrderHom j).castSucc
      exact (extendLast_castSucc (Fin.castSuccOrderEmb.toOrderHom.comp g.toOrderHom)
        (f.toOrderHom j)).symm

/-- The canonical inclusion `Δ₊ ⥤ Δ∞` adds a new endpoint, including to the empty ordinal. -/
@[expose] noncomputable def inclusion : AugmentedSimplexCategory ⥤ EndpointSimplexCategory where
  obj
    | .star => empty
    | .of a => ordinaryInclusion.obj a
  map {a b} f := match a, b with
    | .star, .star => 𝟙 empty
    | .star, .of b => emptyHom (ordinaryInclusion.obj b)
    | .of _, .star => f.elim
    | .of _, .of _ => ordinaryInclusion.map f
  map_id a := by
    cases a with
    | star => rfl
    | of a => exact ordinaryInclusion.map_id a
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    all_goals first
      | rfl
      | exact f.elim
      | exact g.elim
      | exact isInitialEmpty.hom_ext _ _
      | exact ordinaryInclusion.map_comp _ _

/-- Adding the new endpoint to the ordinary portion gives the restriction of the
augmented inclusion to the ordinary simplex category. -/
theorem ordinaryInclusion_eq :
    AugmentedSimplexCategory.inclusion ⋙ inclusion = ordinaryInclusion := rfl

/-- The opposite nerve of the endpoint simplex category. -/
@[expose] def index : SSet.{u} := nerve (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ

/-- The original augmented diagram maps to the opposite nerve of `Δ∞`. -/
@[expose] def augmentationInclusion : augmentedSimplicialObjectIndex.{u} ⟶ index.{u} :=
  nerveMap (AsSmall.down ⋙ inclusion ⋙ AsSmall.up).op

/-- The original ordinary diagram maps to the opposite nerve of `Δ∞`. -/
def ordinaryIndexInclusion : (simplexCategoryNerve.{u}).op ⟶ index.{u} :=
  simplicialObjectAugmentationInclusion ≫ augmentationInclusion

/-- The image of the augmentation is the vertex of the empty ordinal in `Δ∞`. -/
@[reassoc]
theorem augmentationInclusion_point :
    simplicialObjectAugmentationPoint.{u} ≫ augmentationInclusion =
      SSet.const (nerveVertex (op ⟨empty⟩ : (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ)) := by
  exact SSet.const_comp _ _

private abbrev raisedOrdinary :
    (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ :=
  (AsSmall.down ⋙ ordinaryInclusion ⋙ AsSmall.up).op

/-- The ordinary map is the opposite nerve of endpoint adjunction on ordinary ordinals. -/
private theorem ordinaryIndexInclusion_eq :
    ordinaryIndexInclusion.{u} =
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap raisedOrdinary := by
  rw [ordinaryIndexInclusion, simplicialObjectAugmentationInclusion_eq, augmentationInclusion]
  change ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
      nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op) ≫
        nerveMap (AsSmall.down ⋙ inclusion ⋙ AsSmall.up).op = _
  rw [Category.assoc]
  rfl

/-- View all elements of the marked ordinal as ordinary elements, then add a new
endpoint. The resulting arrow identifies the two final elements. -/
private def collapseEndpoint (a : EndpointSimplexCategory) :
    ordinaryInclusion.obj ⦋a.size⦌ ⟶ a :=
  extendLast OrderHom.id

private def restrictOrdinary {b : SimplexCategory} {a : EndpointSimplexCategory}
    (f : ordinaryInclusion.obj b ⟶ a) : b ⟶ ⦋a.size⦌ :=
  SimplexCategory.Hom.mk (f.val.comp Fin.castSuccOrderEmb.toOrderHom)

private theorem collapseEndpoint_lift_apply {a : EndpointSimplexCategory} {b : SimplexCategory}
    (g : b ⟶ ⦋a.size⦌) (j : Fin (b.len + 1)) :
    (ordinaryInclusion.map g ≫ collapseEndpoint a).val j.castSucc = g.toOrderHom j := by
  change (extendLast (m := a.size) OrderHom.id).val
    ((extendLast (Fin.castSuccOrderEmb.toOrderHom.comp g.toOrderHom)).val j.castSucc) = _
  rw [extendLast_castSucc]
  exact extendLast_castSucc OrderHom.id (g.toOrderHom j)

private theorem collapseEndpoint_fac {a : EndpointSimplexCategory} {b : SimplexCategory}
    (f : ordinaryInclusion.obj b ⟶ a) :
    ordinaryInclusion.map (restrictOrdinary f) ≫ collapseEndpoint a = f := by
  apply Subtype.ext
  apply OrderHom.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact (ordinaryInclusion.map (restrictOrdinary f) ≫ collapseEndpoint a).property.trans
      f.property.symm
  · exact collapseEndpoint_lift_apply (restrictOrdinary f) j

private theorem collapseEndpoint_unique {a : EndpointSimplexCategory} {b : SimplexCategory}
    (f : ordinaryInclusion.obj b ⟶ a) (g : b ⟶ ⦋a.size⦌)
    (hg : ordinaryInclusion.map g ≫ collapseEndpoint a = f) :
    g = restrictOrdinary f := by
  ext j
  have h := congrArg (fun k : ordinaryInclusion.obj b ⟶ a ↦ k.val j.castSucc) hg
  exact congrArg Fin.val ((collapseEndpoint_lift_apply g j).symm.trans h)

private def initialStructuredArrow (a : (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ) :
    let b := AsSmall.down.obj a.unop
    IsInitial (StructuredArrow.mk (T := raisedOrdinary)
      (Y := op (AsSmall.up.obj ⦋b.size⦌))
      ((AsSmall.up.map (collapseEndpoint b)).op)) := by
  dsimp only
  refine IsInitial.ofUniqueHom (fun z ↦ ?_) (fun z g ↦ ?_)
  · refine StructuredArrow.homMk ((AsSmall.up.map (restrictOrdinary z.hom.unop.down)).op) ?_
    exact Quiver.Hom.unop_inj (ULift.ext (collapseEndpoint_fac z.hom.unop.down))
  · apply StructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply collapseEndpoint_unique
    exact congrArg (fun f ↦ f.unop.down) (StructuredArrow.w g)

/-- Quillen's Theorem A applied to the ordinary restriction. Before taking
opposites the terminal object of the comma category is `collapseEndpoint`. -/
theorem isCofinal_ordinaryIndexInclusion : IsCofinal ordinaryIndexInclusion.{u} := by
  rw [ordinaryIndexInclusion_eq]
  apply (isCofinal_of_isIso (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).comp
  exact (isCofinal_nerveMap_iff _).2 fun a ↦
    isWeaklyContractible_nerve_of_isInitial (initialStructuredArrow a)

private abbrev emptyVertex : index.{u} _⦋0⦌ :=
  nerveVertex (op ⟨empty⟩ : (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ)

private def emptyTerminal :
    IsTerminal (op ⟨empty⟩ : (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ) :=
  (IsInitial.ofUniqueHom (fun a ↦ AsSmall.up.map (isInitialEmpty.to (AsSmall.down.obj a)))
    (fun _ f ↦ ULift.ext (isInitialEmpty.hom_ext f.down _))).op

private theorem isCofinal_emptyPoint :
    IsCofinal (SSet.const emptyVertex.{u} : Δ[0] ⟶ index.{u}) :=
  isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    ((isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨emptyTerminal⟩).rightAnodyneExtensions_point)

private theorem isIso_emptyOvercategoryProjection :
    IsIso (simplicialOvercategoryProjection
      (SSet.const emptyVertex.{u} : Δ[0] ⟶ index.{u})) := by
  have h : (SSet.const emptyVertex.{u} : Δ[0] ⟶ index.{u}) =
      nervePoint (op ⟨empty⟩ : (AsSmall.{u} EndpointSimplexCategory)ᵒᵖ) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (Equiv.apply_symm_apply _ _).symm
  rw [h]
  exact isIso_simplicialOvercategoryProjection_nerve_of_isTerminal emptyTerminal

/-- The canonical cone over an indexing map with apex the empty ordinal in `Δ∞ᵒᵖ`. -/
private def coneAtEmpty {K : SSet.{u}} (t : K ⟶ index.{u}) :
    simplicialJoin K Δ[0] ⟶ index.{u} :=
  letI := isIso_emptyOvercategoryProjection.{u}
  (simplicialOvercategoryHomEquiv (SSet.const emptyVertex) K
    (t ≫ inv (simplicialOvercategoryProjection (SSet.const emptyVertex)))).val

private theorem coneAtEmpty_eq {K : SSet.{u}} {t : K ⟶ index.{u}}
    (q : simplicialJoin K Δ[0] ⟶ index.{u})
    (hl : simplicialJoinInl K Δ[0] ≫ q = t)
    (hr : simplicialJoinInr K Δ[0] ≫ q = SSet.const emptyVertex) :
    coneAtEmpty t = q := by
  let := isIso_emptyOvercategoryProjection.{u}
  let e := simplicialOvercategoryHomEquiv (SSet.const emptyVertex : Δ[0] ⟶ index.{u}) K
  have hp : e.symm ⟨q, hr⟩ ≫ simplicialOvercategoryProjection _ = t := by
    rw [simplicialOvercategoryProjection_homEquiv]
    change _ ≫ (e (e.symm ⟨q, hr⟩)).val = _
    rw [Equiv.apply_symm_apply]
    exact hl
  have he : t ≫ inv (simplicialOvercategoryProjection _) = e.symm ⟨q, hr⟩ := by
    apply (cancel_mono (simplicialOvercategoryProjection (SSet.const emptyVertex))).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hp]
  change (e _).val = q
  rw [he, Equiv.apply_symm_apply]

private theorem coneAtEmpty_restrict {K : SSet.{u}} (t : K ⟶ index.{u}) :
    simplicialJoinBifunctor.map (t ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneAtEmpty (𝟙 index) =
      coneAtEmpty t := by
  let := isIso_emptyOvercategoryProjection.{u}
  rw [coneAtEmpty, coneAtEmpty, ← simplicialOvercategoryHomEquiv_naturality, Category.id_comp]

private theorem isColimitDiagram_coneAtEmpty {C : SSet.{u}} [C.Quasicategory]
    (F : index.{u} ⟶ C) : IsColimitDiagram (coneAtEmpty (𝟙 index) ≫ F) := by
  apply (isColimitDiagram_restrict_iff isCofinal_emptyPoint _).2
  rw [← Category.assoc, coneAtEmpty_restrict,
    coneAtEmpty_eq (SSet.const emptyVertex) (SSet.comp_const _ _) (SSet.comp_const _ _),
    SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _

/-- The comparison of cones before applying any extension. It uses the ordinary
restriction at the base and the empty ordinal at the apex. -/
private theorem coneAtEmpty_ordinaryIndexInclusion :
    coneAtEmpty ordinaryIndexInclusion.{u} =
      simplicialObjectAugmentationIso.hom ≫ augmentationInclusion :=
  coneAtEmpty_eq _ (simplicialObjectAugmentationIso_inl_assoc _)
    (by rw [simplicialObjectAugmentationIso_inr_assoc, augmentationInclusion_point]; rfl)

end EndpointSimplexCategory

/-- HTT Lemma 6.1.3.16. An extension of the supplied augmented simplicial object
to the opposite nerve of `Δ∞` exhibits its empty-ordinal value as a colimit of
its ordinary simplicial restriction. -/
theorem AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension
    {C : SSet.{u}} [C.Quasicategory] (U : AugmentedSimplicialObjectIn C)
    (F : EndpointSimplexCategory.index.{u} ⟶ C)
    (hF : EndpointSimplexCategory.augmentationInclusion ≫ F = U) :
    IsGeometricRealization U.forget U := by
  refine ⟨rfl, ?_⟩
  rw [augmentedSimplicialObjectConeEquiv_apply]
  rw [← hF, ← Category.assoc, ← EndpointSimplexCategory.coneAtEmpty_ordinaryIndexInclusion,
    ← EndpointSimplexCategory.coneAtEmpty_restrict, Category.assoc]
  exact (isColimitDiagram_restrict_iff EndpointSimplexCategory.isCofinal_ordinaryIndexInclusion _).1
    (EndpointSimplexCategory.isColimitDiagram_coneAtEmpty F)
end

end HigherToposTheory
