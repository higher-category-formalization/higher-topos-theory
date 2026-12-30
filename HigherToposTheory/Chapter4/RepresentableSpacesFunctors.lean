module

public import HigherToposTheory.Chapter4.EnrichedRepresentability
public import HigherToposTheory.Chapter4.CorepresentableLeftFibrations
public import HigherToposTheory.Chapter4.HomotopyCategoryInternalHom
import LeanFormalizations.Quasicategories.RightMappingTranspose
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter4.RepresentableRightFibrations

/-!
# Representable functors to the ∞-category of spaces

[HTT Definition 4.4.4.4, p. 300](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=318)
calls a functor `F : Cᵒᵖ ⥤ S` representable if the induced functor
`hF : (hC)ᵒᵖ ⥤ hS ≃ H` of `H`-enriched homotopy categories is representable. Here `hC` is
`SimplicialMap.homotopyEnrichment C` (Definition 1.1.5.14). The functor `F` is given as a map
`b : C ⟶ spaces.op`, as in the Book's form of Proposition 4.4.4.5, or as a map
`C.op ⟶ spaces`.

The coherent label of `b` induces an `H`-enriched functor from `hC` to the opposite of `hS`.
The equivalence `hS ≃ H` sends `K` to the maps from the one-point space to `K`, so
`homotopyPresheaf b` is the restriction of the action on Homs into this point. Its value at
`c` is the homotopy type of `F(c)`, and the points of this value are the components
`η ∈ π₀ F(c)`.

For a right fibration classified by `F` and a vertex `x`, condition (1) of
Proposition 4.4.4.5 is the statement that the image of `x` and the component of `x`
represent `F` in this sense (`isRepresentedBySpacesPair_classifierComponent_iff`).
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial

universe u v w w'

namespace HigherToposTheory

noncomputable section

section Restrict

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C] {D : Type w'} [EnrichedCategory V D]

/-- Restrict an action along an enriched functor. -/
@[expose, simps obj] def ContravariantHomAction.restrict (G : ContravariantHomAction V D)
    (F : EnrichedFunctor V C D) : ContravariantHomAction V C where
  obj x := G.obj (F.obj x)
  act x y := F.map x y ▷ G.obj (F.obj y) ≫ G.act (F.obj x) (F.obj y)
  id_act x := by rw [← comp_whiskerRight_assoc, F.map_id, G.id_act]
  comp_act x y z := by
    rw [← comp_whiskerRight_assoc, F.map_comp, comp_whiskerRight_assoc, G.comp_act]
    rw [tensorHom_def', comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_assoc_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
    simp only [whisker_exchange_assoc]

/-- Restrict an action along an enriched functor. -/
@[expose, simps obj] def CovariantHomAction.restrict (G : CovariantHomAction V D)
    (F : EnrichedFunctor V C D) : CovariantHomAction V C where
  obj x := G.obj (F.obj x)
  act x y := G.obj (F.obj x) ◁ F.map x y ≫ G.act (F.obj x) (F.obj y)
  id_act x := by rw [← MonoidalCategory.whiskerLeft_comp_assoc, F.map_id, G.id_act]
  comp_act x y z := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, F.map_comp,
      MonoidalCategory.whiskerLeft_comp_assoc, G.comp_act]
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp

end Restrict

private theorem map_representingMap_comp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {W : Type w} [Category.{w'} W] [MonoidalCategory W] (F : V ⥤ W) [F.LaxMonoidal]
    {X Y A B : V} (η : 𝟙_ V ⟶ A) (f : X ⟶ Y) (g : Y ⊗ A ⟶ B) :
    (ρ_ (F.obj X)).inv ≫ F.obj X ◁ (Functor.LaxMonoidal.ε F ≫ F.map η) ≫
      F.map f ▷ F.obj A ≫ Functor.LaxMonoidal.μ F Y A ≫ F.map g =
        F.map ((ρ_ X).inv ≫ X ◁ η ≫ f ▷ A ≫ g) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc]
  simp only [Functor.map_comp]

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => vertex coherentRealization coherentRealizationObjectsIso

variable {S : SSet.{u + 1}}

/-- The functor `hF : (hC)ᵒᵖ ⥤ hS ≃ H` induced by a functor to spaces, as an action of the
Hom objects of `hC`. It is the restriction along the coherent label of `b` of the Homs into
the one-point space in the opposite of `hS`. -/
@[expose] def homotopyPresheaf (b : S ⟶ spaces.{u}.op) :
    ContravariantHomAction SimplicialGeometricHomotopyCategory.{u + 1}
      (SimplicialMap.homotopyEnrichment S) :=
  (ContravariantHomAction.homInto
      (show simplicialGeometricHomotopyEnrichment coherentOppositeSpaces.{u} from
        coherentOppositeSpacesPoint)).restrict
    (simplicialGeometricHomotopyFunctor (coherentOppositeSpacesLabel b))

/-- The representing map of `hF` at the class of a point of the coherent presheaf is the
image in `H` of the simplicial representing map. -/
theorem homotopyPresheaf_representingMap (b : S ⟶ spaces.{u}.op) (s c : S _⦋0⦌)
    (η : 𝟙_ SSet.{u + 1} ⟶ (rightFibrationClassifierPresheaf b).presheaf.value (vtx c)) :
    (homotopyPresheaf b).representingMap (c := vtx c)
        (Functor.LaxMonoidal.ε Q ≫ (Q).map η) (vtx s) =
      (Q).map
        (rightFibrationEnrichedRepresentingMap (rightFibrationClassifierPresheaf b) s c η) := by
  let L := coherentOppositeSpacesLabel b
  let P := coherentOppositeSpacesPoint.{u}
  unfold rightFibrationEnrichedRepresentingMap
  rw [enrichedHomPresheaf_action]
  exact map_representingMap_comp (V := SSet.{u + 1}) Q η (L.map (vtx s) (vtx c))
    (eComp SSet.{u + 1} (L.obj (vtx s)) (L.obj (vtx c)) P)

/-! ### The values and their components -/

/-- The Kan complex `F(s)`, for a functor to spaces written as `b : S ⟶ spaces.op`. -/
abbrev spacesPresheafValue (b : S ⟶ spaces.{u}.op) (s : S _⦋0⦌) : KanCat.{u} :=
  spaces.vertexEquiv (opObjEquiv (b.app (op ⦋0⦌) s))

private theorem simplicialNerveOppositeIso_vertexEquiv (x : spaces.{u}.op _⦋0⦌) :
    simplicialNerveVertexEquiv KanCat.{u}ᵒᵖ
        ((simplicialNerveOppositeIso KanCat.{u}).hom.app (op ⦋0⦌) x) =
      op (spaces.vertexEquiv (opObjEquiv x)) := by
  rfl

/-- The label of a vertex is the value of the original functor at this vertex. -/
theorem coherentOppositeSpacesLabel_vertex (b : S ⟶ spaces.{u}.op) (s : S _⦋0⦌) :
    (show KanCat.{u}ᵒᵖ from (coherentOppositeSpacesLabel b).obj (vtx s)) =
      op (spacesPresheafValue b s) := by
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)
  let g := b ≫ (simplicialNerveOppositeIso KanCat.{u}).hom ≫ e.inv
  have h := LeanFormalizations.Quasicategories.rightMappingAdjoint_vertex
    coherentRealizationObjectsIso coherentRealizationAdjunction g (a := s) rfl
  rw [← coherentNerveVertexEquiv_apply] at h
  change (coherentOppositeSpacesLabel b).obj (vtx s) =
    coherentNerveVertexEquiv coherentOppositeSpaces.{u} (g.app (op ⦋0⦌) s) at h
  rw [← simplicialNerveEnrichmentULiftIso_vertex] at h
  change _ = simplicialNerveVertexEquiv KanCat.{u}ᵒᵖ ((g ≫ e.hom).app (op ⦋0⦌) s) at h
  rw [← simplicialNerveOppositeIso_vertexEquiv]
  have hg : g ≫ e.hom = b ≫ (simplicialNerveOppositeIso KanCat.{u}).hom := by
    simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hg] at h
  exact h

/-- The value of `hF` at a vertex is the homotopy type of the space `F(s)`. -/
def homotopyPresheafValueIso (b : S ⟶ spaces.{u}.op) (s : S _⦋0⦌) :
    (homotopyPresheaf b).obj (vtx s) ≅
      (Q).obj ((SSet.uliftFunctor.{u + 1, u}).obj (spacesPresheafValue b s).obj) :=
  (Q).mapIso (rightFibrationClassifierValueIso b (vtx s) ≪≫
    eqToIso (congrArg (fun K : KanCat.{u}ᵒᵖ ↦ (SSet.uliftFunctor.{u + 1, u}).obj K.unop.obj)
      (coherentOppositeSpacesLabel_vertex b s)))

private def liftComponentsEquiv (K : SSet.{u}) :
    π₀ K ≃ π₀ ((SSet.uliftFunctor.{u + 1, u}).obj K) where
  toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) (fun _ _ e ↦
    π₀.sound (Edge.mk (ULift.up e.edge)
      (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
  invFun := π₀.lift (fun x ↦ π₀.mk (ULift.down x)) (fun _ _ e ↦
    π₀.sound (Edge.mk (ULift.down e.edge)
      (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
  left_inv x := by obtain ⟨x, rfl⟩ := π₀.mk_surjective x; rfl
  right_inv x := by obtain ⟨x, rfl⟩ := π₀.mk_surjective x; rfl

/-- The components of `F(s)` are the points of `hF(s)` in `H`. -/
def homotopyPresheafPointEquiv (b : S ⟶ spaces.{u}.op) (s : S _⦋0⦌) :
    π₀ (spacesPresheafValue b s).obj ≃
      (𝟙_ SimplicialGeometricHomotopyCategory.{u + 1} ⟶ (homotopyPresheaf b).obj (vtx s)) :=
  (liftComponentsEquiv _).trans ((localizedSimplexEquiv Q ⦋0⦌ _).trans
    ((simplicialGeometricUnitPointEquiv _).trans
      ((Iso.refl _).homCongr (homotopyPresheafValueIso b s).symm)))

/-! ### Representable functors -/

/-- **HTT Definition 4.4.4.4.** The pair of a vertex `c` and a component `η ∈ π₀ F(c)`
represents the functor to spaces `F`, written as `b : S ⟶ spaces.op`. -/
def IsRepresentedBySpacesPair (b : S ⟶ spaces.{u}.op) (c : S _⦋0⦌)
    (η : π₀ (spacesPresheafValue b c).obj) : Prop :=
  (homotopyPresheaf b).IsRepresentedBy (c := vtx c) (homotopyPresheafPointEquiv b c η)

/-- **HTT Definition 4.4.4.4.** A functor to spaces is representable if `hF` is. -/
def IsRepresentableSpacesPresheaf (b : S ⟶ spaces.{u}.op) : Prop :=
  (homotopyPresheaf b).IsRepresentable

/-- A functor to spaces is representable exactly when it is represented by a vertex and a
component of its value there. -/
theorem isRepresentableSpacesPresheaf_iff (b : S ⟶ spaces.{u}.op) :
    IsRepresentableSpacesPresheaf b ↔
      ∃ (c : S _⦋0⦌) (η : π₀ (spacesPresheafValue b c).obj), IsRepresentedBySpacesPair b c η := by
  constructor
  · rintro ⟨c, η, h⟩
    obtain ⟨c, rfl⟩ := coherentRealization_vertex_surjective S c
    obtain ⟨η, rfl⟩ := (homotopyPresheafPointEquiv b c).surjective η
    exact ⟨c, η, h⟩
  · rintro ⟨c, η, h⟩
    exact ⟨vtx c, _, h⟩

private theorem isIso_geometric_iff_kan {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso ((Q).map f) ↔ IsIso (toKanHomotopyCategory.map f) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let K := toKanHomotopyCategory.{u}
  have h := Localization.inverts K W
  exact ⟨fun _ ↦ (NatIso.isIso_map_iff (Localization.fac K h Q) f).1
      (Functor.map_isIso (Localization.lift K h Q) ((Q).map f)),
    fun hf ↦ Localization.inverts Q W f
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hf)⟩

/-- Representability of `hF` by the class of a point of the coherent presheaf is the
condition used in Proposition 4.4.4.5. -/
theorem homotopyPresheaf_isRepresentedBy_iff (b : S ⟶ spaces.{u}.op) (c : S _⦋0⦌)
    (η : 𝟙_ SSet.{u + 1} ⟶ (rightFibrationClassifierPresheaf b).presheaf.value (vtx c)) :
    (homotopyPresheaf b).IsRepresentedBy (c := vtx c) (Functor.LaxMonoidal.ε Q ≫ (Q).map η) ↔
      ∀ s : S _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationEnrichedRepresentingMap (rightFibrationClassifierPresheaf b) s c η)) := by
  have h (s : S _⦋0⦌) := homotopyPresheaf_representingMap b s c η
  constructor
  · intro hr s
    exact (isIso_geometric_iff_kan _).1 (h s ▸ hr (vtx s))
  · intro hr s
    obtain ⟨s, rfl⟩ := coherentRealization_vertex_surjective S s
    exact (h s).symm ▸ (isIso_geometric_iff_kan _).2 (hr s)

/-! ### Functors on the opposite simplicial set -/

section Enriched

open scoped MonoidalClosed

/-- The functor `hF : (hC)ᵒᵖ ⥤ H` as an `H`-enriched functor in the sense of Mathlib. -/
@[expose] def homotopyEnrichedPresheaf (b : S ⟶ spaces.{u}.op) :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u + 1}
      (SimplicialMap.homotopyEnrichment S)ᵒᵖ SimplicialGeometricHomotopyCategory.{u + 1} :=
  contravariantHomActionEquiv.symm (homotopyPresheaf b)

/-- Definition 4.4.4.4 is Definition 4.4.4.1 for the enriched functor `hF`. -/
theorem isRepresentableSpacesPresheaf_iff_enriched (b : S ⟶ spaces.{u}.op) :
    IsRepresentableSpacesPresheaf b ↔ IsEnrichedRepresentable (homotopyEnrichedPresheaf b) := by
  have h : contravariantHomActionEquiv (homotopyEnrichedPresheaf b) = homotopyPresheaf b :=
    contravariantHomActionEquiv.apply_symm_apply _
  unfold IsRepresentableSpacesPresheaf
  rw [← h]
  rfl

/-- A pair represents `F` in the sense of Definition 4.4.4.4 exactly when the vertex and the
point of `hF(c)` given by the component represent the enriched functor `hF` in the sense of
Definition 4.4.4.1. -/
theorem isRepresentedBySpacesPair_iff_enriched (b : S ⟶ spaces.{u}.op) (c : S _⦋0⦌)
    (η : π₀ (spacesPresheafValue b c).obj) :
    IsRepresentedBySpacesPair b c η ↔
      IsEnrichedRepresentedBy (homotopyEnrichedPresheaf b) (vtx c)
        (homotopyPresheafPointEquiv b c η) :=
  (contravariantHomActionEquiv_symm_isRepresentedBy_iff (homotopyPresheaf b) _ _).symm

end Enriched

/-- A functor `F : Cᵒᵖ ⟶ spaces` as a map `C ⟶ spaces.op`. -/
@[expose] def spacesPresheafOfFunctor (F : S.op ⟶ spaces.{u}) : S ⟶ spaces.{u}.op :=
  SSet.opFunctorCompOpFunctorIso.inv.app S ≫ SSet.opFunctor.map F

/-- The value of the associated map is the value of the functor. -/
theorem spacesPresheafValue_ofFunctor (F : S.op ⟶ spaces.{u}) (s : S _⦋0⦌) :
    spacesPresheafValue (spacesPresheafOfFunctor F) s =
      spaces.vertexEquiv (F.app (op ⦋0⦌) (opObjEquiv.symm s)) := rfl

/-- **HTT Definition 4.4.4.4** for a functor `F : Cᵒᵖ ⟶ spaces`, a vertex `c` of `C` and
`η ∈ π₀ F(c)`. -/
def SpacesFunctorRepresentedBy (F : S.op ⟶ spaces.{u}) (c : S _⦋0⦌)
    (η : π₀ (spaces.vertexEquiv (F.app (op ⦋0⦌) (opObjEquiv.symm c))).obj) : Prop :=
  IsRepresentedBySpacesPair (spacesPresheafOfFunctor F) c η

/-- **HTT Definition 4.4.4.4.** The functor `F : Cᵒᵖ ⟶ spaces` is representable. -/
def IsRepresentableSpacesFunctor (F : S.op ⟶ spaces.{u}) : Prop :=
  IsRepresentableSpacesPresheaf (spacesPresheafOfFunctor F)

/-- A functor to spaces is representable exactly when some pair represents it. -/
theorem isRepresentableSpacesFunctor_iff (F : S.op ⟶ spaces.{u}) :
    IsRepresentableSpacesFunctor F ↔ ∃ (c : S _⦋0⦌)
      (η : π₀ (spaces.vertexEquiv (F.app (op ⦋0⦌) (opObjEquiv.symm c))).obj),
      SpacesFunctorRepresentedBy F c η :=
  isRepresentableSpacesPresheaf_iff _

section Classifier

variable {E : SSet.{u + 1}} {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}.op}
  (f : Over.mk p ⟶ rightFibrationClassifierPullback b)

/-- The component of `F(p(x))` selected by a vertex `x` of a right fibration classified
by `F`. -/
def rightFibrationClassifierComponent : π₀ (spacesPresheafValue b (p.app (op ⦋0⦌) x)).obj :=
  (homotopyPresheafPointEquiv b _).symm
    (Functor.LaxMonoidal.ε Q ≫ (Q).map (rightFibrationClassifierPoint x f))

set_option backward.isDefEq.respectTransparency false in
/-- Condition (1) of Proposition 4.4.4.5, as stated in `representableRightFibration_tfae`,
says that the image of `x` and the component of `x` represent the classifying functor. -/
theorem isRepresentedBySpacesPair_classifierComponent_iff :
    IsRepresentedBySpacesPair b (p.app (op ⦋0⦌) x) (rightFibrationClassifierComponent x f) ↔
      ∀ s : S _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap x f s)) := by
  unfold IsRepresentedBySpacesPair rightFibrationClassifierComponent
  rw [Equiv.apply_symm_apply, homotopyPresheaf_isRepresentedBy_iff]
  refine forall_congr' fun s ↦ ?_
  rw [rightFibrationClassifierRepresentingMap, Functor.map_comp, isIso_comp_right_iff]

/-- **HTT Proposition 4.4.4.5** with its first condition in the terms of Definition 4.4.4.4. -/
theorem isRepresentedBySpacesPair_tfae [S.Quasicategory] (hp : rightFibrations p)
    (hf : contravariantHEquivalences S f) :
    List.TFAE [IsRepresentedBySpacesPair b (p.app (op ⦋0⦌) x)
        (rightFibrationClassifierComponent x f),
      SimplicialMap.IsHFinal x,
      contravariantHEquivalences S (rightFibrationPointInclusion p x)] := by
  rw [isRepresentedBySpacesPair_classifierComponent_iff]
  exact representableRightFibration_tfae p hp x b f hf

end Classifier

end

end HigherToposTheory
