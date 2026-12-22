module

public import HigherToposTheory.Chapter5.IndNCategories
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Presentable.Finite
import all HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Ind-objects of an ordinary category

[HTT Remark 5.3.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=423), printed p. 405,
the case `n = 1`.

Let `I` be a small category. The quasicategory `Ind(N(I))` of HTT Definition 5.3.5.1 is compared
with Mathlib's category `CategoryTheory.Ind I` of Ind-objects of `I`.

* `isIndObject_discretePresheaf_iff`: a presheaf of sets on `I`, viewed as a presheaf of discrete
  spaces on `N(I)`, belongs to `Ind(N(I))` if and only if it is an Ind-object of `I`.
* `homotopyCategoryIndObjectsNerveEquivalence`: the homotopy category of `Ind(N(I))` is equivalent
  to `Ind I`.
* `isCategoricalEquivalence_nerveUnit_indObjects_nerve` and
  `exists_isCategoricalEquivalence_indObjects_nerve_ind`: `Ind(N(I))` is equivalent to the nerve
  of its homotopy category, and to the nerve of `Ind I`.
* `equivalenceIndOfIndObjectsNerve`: every category `J` with `Ind(N(I)) ≃ N(J)` is equivalent to
  `Ind I`. So `J` is unique up to equivalence.
* `hasFilteredColimitsOfSize_of_indObjects_nerve_equivalence` and
  `exists_fullyFaithful_compact_generators_of_indObjects_nerve_equivalence`: such a `J` has small
  filtered colimits, and there is a fully faithful functor `I ⥤ J` with compact values, whose image
  generates `J` under small filtered colimits.

## The argument

By the first part of the remark the objects of `Ind(N(I))` are `0`-truncated presheaves. On these,
taking path components of the values (`presheafπ₀`) is fully faithful as a functor from the homotopy
category of `P(N(I))` to presheaves of sets (`bijective_presheafπ₀_map`), and it has the inverse
`discretePresheaf`.

The inclusion of sets in spaces is fully faithful. So the left fibration classified by the presheaf
of discrete spaces of `P` is equivalent to the nerve of the category of elements of `P`. The
opposite of this nerve is filtered if and only if the category of elements is cofiltered. For a
small category `I` this is Mathlib's recognition theorem for Ind-objects.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Values of morphisms of diagrams -/

section Values

variable {K C : SSet.{u}}

private theorem edge_app_zero {K : SSet.{u}} {a b : K _⦋0⦌} (σ : Edge a b) :
    (SSet.yonedaEquiv.symm σ.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := σ.δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

private theorem edge_app_one {K : SSet.{u}} {a b : K _⦋0⦌} (σ : Edge a b) :
    (SSet.yonedaEquiv.symm σ.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := σ.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

/-- The values of a morphism of diagrams are natural. -/
private theorem homMk_functionSpaceEdgeValue_naturality
    {a b : K ⟶ C} (g : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b))
    {x y : K _⦋0⦌} (e : Edge x y) :
    homMk (e.map a) ≫ homMk (functionSpaceEdgeValue g y) =
      homMk (functionSpaceEdgeValue g x) ≫ homMk (e.map b) := by
  let G := uncurry (SSet.yonedaEquiv.symm g.edge)
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := (SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫ G
  have h₁ (i : Fin 2) (z : K _⦋0⦌) (hz : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) = z) :
      SSet.yonedaEquiv.symm (functionSpaceEdgeValue g z).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ s := by
    rw [functionSpaceEdgeValue_edge, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
      ← Category.assoc, lift_whiskerRight, SSet.const_comp, hz]
  have h₀ (i : Fin 2) (d : K ⟶ C) (hd : ((functionSpaceVertexEquiv K C d)) =
      ((ihom K).obj C).δ i.rev g.edge) :
      SSet.yonedaEquiv.symm (e.map d).edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s := by
    have hc : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ i.rev := by
      match i with
      | 0 => exact (congrArg _ stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _) |>.symm
      | 1 => exact (congrArg _ stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _) |>.symm
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp, hc, ← lift_whiskerLeft,
      Category.assoc, ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, ← hd,
      uncurry_functionSpaceVertex, lift_fst_assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  exact homMk_comp_eq_of_square (h₀ 0 a g.src_eq.symm) (h₁ 0 x (edge_app_zero e))
    (h₁ 1 y (edge_app_one e)) (h₀ 1 b g.tgt_eq.symm)

private theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : Edge x y) (hx : x = x')
    (hy : y = y') : homMk (e.ofEq hx hy) = eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The diagram of a vertex of the function space. -/
private abbrev diagramOf (F : ((ihom K).obj C) _⦋0⦌) : K ⟶ C :=
  (functionSpaceVertexEquiv K C).symm F

private theorem eval_vertex (F : ((ihom K).obj C) _⦋0⦌) (x : K _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) F = (diagramOf F).app (op ⦋0⦌) x :=
  (congrArg _ (Equiv.apply_symm_apply _ F).symm).trans (eval_functionSpaceVertex _ x)

/-- The value at `x` of a morphism in the homotopy category of diagrams. -/
private def valueHom {F G : ((ihom K).obj C) _⦋0⦌} (φ : HomotopyCategory.mk F ⟶ .mk G)
    (x : K _⦋0⦌) : HomotopyCategory.mk ((diagramOf F).app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk ((diagramOf G).app (op ⦋0⦌) x) :=
  eqToHom (congrArg HomotopyCategory.mk (eval_vertex F x).symm) ≫
    (mapHomotopyCategory (evalAtVertex x C)).map φ ≫
      eqToHom (congrArg HomotopyCategory.mk (eval_vertex G x))

private abbrev diagramEdge {F G : ((ihom K).obj C) _⦋0⦌} (g : Edge F G) :
    Edge (functionSpaceVertexEquiv K C (diagramOf F))
      (functionSpaceVertexEquiv K C (diagramOf G)) :=
  g.ofEq (Equiv.apply_symm_apply _ F).symm (Equiv.apply_symm_apply _ G).symm

private theorem valueHom_homMk {F G : ((ihom K).obj C) _⦋0⦌} (g : Edge F G) (x : K _⦋0⦌) :
    valueHom (homMk g) x = homMk (functionSpaceEdgeValue (diagramEdge g) x) :=
  (homMk_ofEq (g.map (evalAtVertex x C)) (eval_vertex F x) (eval_vertex G x)).symm

private theorem conj_id {D : Type*} [Category* D] {a a' : D} (h : a' = a) (h' : a = a') :
    eqToHom h ≫ 𝟙 a ≫ eqToHom h' = 𝟙 a' := by
  subst h
  simp

private theorem conj_comp {D : Type*} [Category* D] {a b c a' b' c' : D} (ha : a' = a)
    (hb : b = b') (hc : c = c') (f : a ⟶ b) (g : b ⟶ c) :
    eqToHom ha ≫ (f ≫ g) ≫ eqToHom hc =
      (eqToHom ha ≫ f ≫ eqToHom hb) ≫ eqToHom hb.symm ≫ g ≫ eqToHom hc := by
  subst ha hb hc
  simp

/-- The functor which sends a diagram in a quasicategory to the diagram that it induces in the
homotopy category. -/
private def valuesFunctor (K C : SSet.{u}) [K.Quasicategory] [C.Quasicategory] :
    ((ihom K).obj C).HomotopyCategory ⥤ K.HomotopyCategory ⥤ C.HomotopyCategory where
  obj F := mapHomotopyCategory (diagramOf (HomotopyCategory.objEquiv F))
  map {F G} φ :=
    { app X := valueHom (F := HomotopyCategory.objEquiv F) (G := HomotopyCategory.objEquiv G) φ
        (HomotopyCategory.objEquiv X)
      naturality X Y f := by
        have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
        rw [valueHom_homMk, valueHom_homMk]
        exact homMk_functionSpaceEdgeValue_naturality (diagramEdge g) e }
  map_id F := by
    ext X
    refine (congrArg (eqToHom _ ≫ · ≫ eqToHom _)
      ((mapHomotopyCategory (evalAtVertex (HomotopyCategory.objEquiv X) C)).map_id F)).trans ?_
    exact conj_id _ _
  map_comp {F G H} φ ψ := by
    ext X
    refine (congrArg (eqToHom _ ≫ · ≫ eqToHom _)
      ((mapHomotopyCategory (evalAtVertex (HomotopyCategory.objEquiv X) C)).map_comp φ ψ)).trans ?_
    exact conj_comp _ _ _ _ _

/-- On maps to a diagram with `0`-truncated values the values functor is bijective. -/
private theorem bijective_valuesFunctor_map [K.Quasicategory] [C.Quasicategory]
    (F G : ((ihom K).obj C) _⦋0⦌)
    (hG : ∀ x, IsTruncatedObject 0 ((diagramOf G).app (op ⦋0⦌) x)) :
    Function.Bijective fun φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G ↦
      (valuesFunctor K C).map φ := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  constructor
  · intro φ ψ h
    obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨g', rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    have h' : homMk (diagramEdge g) = homMk (diagramEdge g') :=
      homMk_eq_of_functionSpaceEdgeValue hG fun x ↦ by
        have := congr_app h (HomotopyCategory.mk x)
        exact (valueHom_homMk g x).symm.trans (this.trans (valueHom_homMk g' x))
    rw [homMk_ofEq, homMk_ofEq] at h'
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · intro θ
    obtain ⟨h, hh⟩ := exists_edge_functionSpace_of_natural (diagramOf F) (diagramOf G) hG
      (fun x ↦ θ.app (HomotopyCategory.mk x)) fun x y e ↦ θ.naturality (homMk e)
    refine ⟨homMk (h.ofEq (Equiv.apply_symm_apply _ F) (Equiv.apply_symm_apply _ G)), ?_⟩
    ext X
    exact (valueHom_homMk _ _).trans (hh (HomotopyCategory.objEquiv X))

end Values

/-! ### Sets and `0`-truncated spaces -/

section Components

/-- A `0`-truncated space is equivalent to the discrete space of its path components. -/
private theorem exists_iso_discreteKan {y : spaces.{u} _⦋0⦌} (hy : IsTruncatedObject 0 y) :
    ∃ A : Type u, Nonempty (HomotopyCategory.mk y ≅ .mk (spaces.ofKan (discreteKan A))) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, spaces.ofKan Y = y := ⟨_, spaces.ofKan_vertexEquiv y⟩
  have : Y.obj.KanComplex := Y.property
  have h := isHomotopyTruncated_zero_iff_componentLabel.1
    ((isTruncatedObject_spaces_iff 0 Y.obj).1 hy)
  let f : Y ⟶ discreteKan (π₀ Y.obj) := ObjectProperty.homMk (componentLabel Y.obj)
  have := isIso_homMk_spacesEdgeOfHom f h
  exact ⟨_, ⟨asIso (homMk (spacesEdgeOfHom f))⟩⟩

/-- Morphisms to a `0`-truncated space are the maps on path components. -/
private theorem bijective_spacesπ₀_map_of_isTruncatedObject {x y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    Function.Bijective fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦ spacesπ₀.map f := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_discreteKan hy
  have h₁ : Function.Bijective fun f : HomotopyCategory.mk x ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) ↦ spacesπ₀.map f := by
    constructor
    · intro f g h
      exact (bijective_spacesπ₀_map rfl).1 (funext fun c ↦ ConcreteCategory.congr_hom h c)
    · intro φ
      obtain ⟨f, hf⟩ := (bijective_spacesπ₀_map (x := x) (A := A) rfl).2 fun c ↦ φ c
      exact ⟨f, by ext c; exact congrFun hf c⟩
  have h₂ := h₁.comp ((Iso.refl _).homCongr e).bijective
  refine (Function.Bijective.of_comp_iff'
    ((Iso.refl _).homCongr (spacesπ₀.mapIso e)).bijective _).1 ?_
  convert h₂ using 1
  funext f
  simp [Iso.homCongr_apply]

private theorem bijective_whiskerRight {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (P : B ⥤ D) (F G : A ⥤ B)
    (h : ∀ a b, Function.Bijective fun f : F.obj a ⟶ G.obj b ↦ P.map f) :
    Function.Bijective fun η : F ⟶ G ↦ Functor.whiskerRight η P := by
  constructor
  · intro η θ hη
    ext a
    exact (h a a).1 (congr_app hη a)
  · intro θ
    choose t ht using fun a ↦ (h a a).2 (θ.app a)
    refine ⟨{ app := t, naturality := fun a b f ↦ (h a b).1 ?_ }, ?_⟩
    · have ht' (a) : P.map (t a) = θ.app a := ht a
      simp only [Functor.map_comp, ht']
      exact θ.naturality f
    · ext a
      exact ht a

end Components

/-! ### The homotopy category of a nerve -/

section Nerve

variable (J : Type u) [SmallCategory J]

/-- The functor from a category to the homotopy category of its nerve. -/
private def toNerveHomotopyCategory : J ⥤ (nerve J).HomotopyCategory where
  obj j := .mk (nerveVertex j)
  map f := homMk (nerve.edgeMk f)
  map_id j := (congrArg homMk (nerve.edgeMk_id j)).trans (HomotopyCategory.homMk_id _)
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

private instance : (toNerveHomotopyCategory J).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ by
    have key (f : X ⟶ Y) : (SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve J)))).map (homMk (nerve.edgeMk f)) = f :=
      (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
        (nerve.homEquiv_edgeMk f)
    rw [← key f, ← key g]
    exact congrArg _ h⟩
  full := ⟨fun f ↦ by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g, rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨nerveEquiv (HomotopyCategory.objEquiv X),
    ⟨eqToIso (congrArg HomotopyCategory.mk (nerveEquiv.symm_apply_apply _))⟩⟩⟩

end Nerve

/-! ### The category of sets in the quasicategory of spaces -/

section Sets

/-- If `f ≫ g` and `g` are fully faithful, then so is `f`. -/
private theorem isFullyFaithful_of_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hfg hg ⊢
  intro x y
  let R := coherentRealization
  let v := coherentRealizationObjectsIso
  let Q := toSimplicialGeometricHomotopyCategory
  have h₁ : IsIso (Q.map (RightMappingComparison.realizedHomMap R v g
    (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl)) := hg _ _
  have h₂ : IsIso (Q.map (RightMappingComparison.realizedHomMap R v (f ≫ g)
    (x := x) (y := y) rfl rfl)) := hfg x y
  rw [← RightMappingComparison.realizedHomMap_comp R v (f := f) (g := g) rfl
    (x := x) (y := y) rfl rfl rfl rfl rfl rfl, Q.map_comp] at h₂
  exact IsIso.of_isIso_comp_right _ (Q.map (RightMappingComparison.realizedHomMap R v g
    (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl))

private abbrev LiftedType : Type (u + 1) := AsSmall.{u + 1} (Type u)

/-- The inclusion of sets in spaces. -/
private abbrev setsToSpaces : nerve LiftedType.{u} ⟶ spaces.{u} :=
  discreteSpacesDiagram AsSmall.down

private theorem isTruncatedObject_discreteSpacesDiagram {J : Type (u + 1)} [SmallCategory J]
    (F : J ⥤ Type u) (x : (nerve J) _⦋0⦌) :
    IsTruncatedObject 0 ((discreteSpacesDiagram F).app (op ⦋0⦌) x) := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
  exact (discreteSpacesDiagram_vertex F j).symm ▸ isTruncatedObject_ofKan_discreteKan (F.obj j)

/-- The path components of the diagram of discrete spaces of a functor to sets. -/
private def discreteDiagramIso {J : Type (u + 1)} [SmallCategory J] (F : J ⥤ Type u)
    {g : nerve J ⟶ spaces.{u}} (hg : g = discreteSpacesDiagram F) :
    toNerveHomotopyCategory J ⋙ mapHomotopyCategory g ⋙ spacesπ₀ ≅ F :=
  NatIso.ofComponents (fun j ↦ (discreteSpacesDiagramπ₀Equiv hg j).toIso) fun {j k} f ↦ by
    ext c
    exact (congrArg (discreteSpacesDiagramπ₀Equiv hg k) (spacesπ₀_map_homMk _ _)).trans
      (discreteSpacesDiagramπ₀Equiv_map hg f c)

private theorem fullyFaithful_mapHomotopyCategory_setsToSpaces :
    Nonempty (mapHomotopyCategory setsToSpaces.{u}).FullyFaithful := by
  let m := mapHomotopyCategory setsToSpaces.{u}
  let N := toNerveHomotopyCategory LiftedType.{u}
  have : (AsSmall.down : LiftedType.{u} ⥤ Type u).IsEquivalence :=
    AsSmall.equiv.symm.isEquivalence_functor
  have h₁ : (N ⋙ m ⋙ spacesπ₀).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful AsSmall.down).ofIso
      (discreteDiagramIso (AsSmall.down : LiftedType.{u} ⥤ Type u) rfl).symm
  have h₂ : (m ⋙ spacesπ₀).FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful N.asEquivalence.inverse).comp h₁).ofIso
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight N.asEquivalence.counitIso (m ⋙ spacesπ₀) ≪≫
          Functor.leftUnitor _)
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro X Y
  exact (Function.Bijective.of_comp_iff' (bijective_spacesπ₀_map_of_isTruncatedObject
    (x := setsToSpaces.app (op ⦋0⦌) (HomotopyCategory.objEquiv X))
    (isTruncatedObject_discreteSpacesDiagram _ (HomotopyCategory.objEquiv Y))) _).1
      (h₂.map_bijective X Y)

private theorem isFullyFaithful_setsToSpaces :
    SimplicialMap.IsFullyFaithful setsToSpaces.{u} := by
  let S₀ := truncatedObjects 0 spaces.{u}
  let q : nerve LiftedType.{u} ⟶ (S₀ : SSet.{u + 1}) := Subcomplex.lift setsToSpaces
    (range_le_fullSubcategory_of_vertices _ _ (isTruncatedObject_discreteSpacesDiagram _))
  have hq : q ≫ S₀.ι = setsToSpaces := Subcomplex.lift_ι _ _
  have hι : SimplicialMap.IsFullyFaithful S₀.ι := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨hι'⟩ := hι.ordinary
  obtain ⟨hh⟩ := fullyFaithful_mapHomotopyCategory_setsToSpaces.{u}
  have := hι'.faithful
  have hq' : (mapHomotopyCategory q).FullyFaithful := by
    refine Functor.FullyFaithful.ofCompFaithful (G := mapHomotopyCategory S₀.ι) ?_
    refine hh.ofIso (eqToIso ?_)
    rw [← hq]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp q S₀.ι)
  have hη : SimplicialMap.IsFullyFaithful (nerveAdjunction.unit.app (S₀ : SSet.{u + 1})) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit spaces.{u})).1
  have : IsIso (nerveAdjunction.unit.app (nerve LiftedType.{u})) :=
    (isNCategory_one_nerve _).isIso_nerveAdjunction_unit
  have hu : SimplicialMap.IsFullyFaithful (nerveAdjunction.unit.app (nerve LiftedType.{u})) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
  have h : SimplicialMap.IsFullyFaithful (q ≫ nerveAdjunction.unit.app (S₀ : SSet.{u + 1})) := by
    have := nerveAdjunction.unit.naturality q
    dsimp at this
    rw [this]
    exact hu.comp (isFullyFaithful_nerveMap hq')
  rw [← hq]
  exact (isFullyFaithful_of_comp h hη).comp hι

end Sets

/-! ### Presheaves of sets -/

section SetValued

variable (I : Type u) [SmallCategory I]

/-- The small model of `Iᵒᵖ` in the universe of `spaces`. -/
private abbrev LiftedOp : Type (u + 1) := AsSmall.{u + 1} Iᵒᵖ

/-- The index of presheaves on the nerve of `I` is the nerve of a category. -/
private def indexIso : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op ≅ nerve (LiftedOp I) :=
  (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso I).symm ≪≫ nerveAsSmallIso Iᵒᵖ

variable {I}

/-- The presheaf of discrete spaces of a presheaf of sets. -/
def discretePresheaf (P : Iᵒᵖ ⥤ Type u) : (printedPresheaves (nerve I)) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ ((indexIso I).hom ≫ discreteSpacesDiagram (AsSmall.down ⋙ P))

private theorem printedPresheafMap_discretePresheaf (P : Iᵒᵖ ⥤ Type u) :
    printedPresheafMap (nerve I) (discretePresheaf P) =
      (indexIso I).hom ≫ discreteSpacesDiagram (AsSmall.down ⋙ P) :=
  Equiv.symm_apply_apply _ _

/-- The category of elements of a presheaf of sets, as a comma category in the universe of
`spaces`. -/
private abbrev LiftedElements (P : Iᵒᵖ ⥤ Type u) : Type (u + 1) :=
  StructuredArrow ((AsSmall.up : Type u ⥤ LiftedType.{u}).obj PUnit.{u + 1})
    (((AsSmall.down : LiftedOp I ⥤ Iᵒᵖ) ⋙ P) ⋙ AsSmall.up)

private def liftedElementsEquivalence (P : Iᵒᵖ ⥤ Type u) :
    (LiftedElements P)ᵒᵖ ≌ CostructuredArrow yoneda P :=
  have : (AsSmall.down : LiftedOp I ⥤ Iᵒᵖ).IsEquivalence := AsSmall.equiv.symm.isEquivalence_functor
  have : (AsSmall.up : Type u ⥤ LiftedType.{u}).IsEquivalence := AsSmall.equiv.isEquivalence_functor
  ((StructuredArrow.post PUnit.{u + 1} ((AsSmall.down : LiftedOp I ⥤ Iᵒᵖ) ⋙ P)
      (AsSmall.up : Type u ⥤ LiftedType.{u})).asEquivalence.symm.trans
    ((StructuredArrow.pre PUnit.{u + 1} (AsSmall.down : LiftedOp I ⥤ Iᵒᵖ) P).asEquivalence.trans
      (Functor.Elements.structuredArrowEquivalence P).symm)).op.trans
    (Functor.Elements.costructuredArrowYonedaEquivalence P)

private theorem isIndObject_iff_isFiltered (P : Iᵒᵖ ⥤ Type u) :
    Limits.IsIndObject P ↔ CategoryTheory.IsFiltered (CostructuredArrow yoneda P) := by
  have : EssentiallySmall.{u} (CostructuredArrow yoneda P) :=
    (essentiallySmall_congr (Functor.Elements.costructuredArrowYonedaEquivalence P)).1
      (essentiallySmallSelf _)
  rw [isIndObject_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, finallySmall_of_essentiallySmall _⟩⟩

/-- The presheaf of discrete spaces of `P` is an Ind-object of the nerve if and only if `P` is an
Ind-object of the category `I`. -/
theorem isIndObject_discretePresheaf_iff (P : Iᵒᵖ ⥤ Type u) :
    IsIndObject (nerve I) Cardinal.aleph0.{u + 1} (discretePresheaf P) ↔ Limits.IsIndObject P := by
  let Ψ : LiftedOp I ⥤ Type u := AsSmall.down ⋙ P
  let b : nerve (LiftedOp I) ⟶ nerve LiftedType.{u} := nerveMap (Ψ ⋙ AsSmall.up)
  let a : (nerve LiftedType.{u}) _⦋0⦌ := nerveVertex (AsSmall.up.obj PUnit.{u + 1})
  have hz := pointUnderComparison_pullback_zigzag setsToSpaces.{u} a b fun x ↦
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
        isFullyFaithful_setsToSpaces a (b.app (op ⦋0⦌) x))
  have ha : setsToSpaces.app (op ⦋0⦌) a = spaces.ofKan onePointSpace.{u} :=
    discreteSpacesDiagram_vertex _ _
  rw [ha] at hz
  have hb : ((indexIso I).hom ≫ discreteSpacesDiagram Ψ) ≫ 𝟙 _ =
      (indexIso I).hom ≫ b ≫ setsToSpaces := rfl
  have h₁ : IsIndObject (nerve I) Cardinal.aleph0.{u + 1} (discretePresheaf P) ↔
      IsKappaFiltered (pullback pointedSpacesProjection.{u} (b ≫ setsToSpaces)).op
        Cardinal.aleph0.{u + 1} := by
    change IsKappaFiltered (pullback pointedSpacesProjection
      (printedPresheafMap (nerve I) (discretePresheaf P))).op _ ↔ _
    rw [printedPresheafMap_discretePresheaf]
    exact HigherToposTheory.isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso (asIso
      (pullback.map pointedSpacesProjection ((indexIso I).hom ≫ discreteSpacesDiagram Ψ)
        pointedSpacesProjection (b ≫ setsToSpaces) (𝟙 _) (indexIso I).hom (𝟙 _)
          (by simp) hb))) _
  rw [h₁, isIndObject_iff_isFiltered]
  refine (hz.isKappaFiltered_op_iff _).symm.trans ?_
  refine (HigherToposTheory.isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso
    (pullbackSymmetry _ _ ≪≫ (nerveStructuredArrowIso (Ψ ⋙ AsSmall.up)
      (AsSmall.up.obj PUnit.{u + 1})).symm) ≪≫ (nerveOpIso (LiftedElements P)).symm) _).trans ?_
  refine isFiltered_nerve_iff_ordinary.trans ?_
  exact ⟨fun h ↦ IsFiltered.of_equivalence (liftedElementsEquivalence P),
    fun h ↦ IsFiltered.of_equivalence (liftedElementsEquivalence P).symm⟩

/-! ### The functor to ordinary Ind-objects -/

/-- The functor of `I` to the homotopy category of the index of presheaves on its nerve. -/
private def indexFunctor (I : Type u) [SmallCategory I] :
    Iᵒᵖ ⥤ ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op).HomotopyCategory :=
  AsSmall.up ⋙ toNerveHomotopyCategory (LiftedOp I) ⋙ mapHomotopyCategory (indexIso I).inv

private instance : (indexFunctor I).IsEquivalence := by
  have : (nerve I).op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (AsSmall.up : Iᵒᵖ ⥤ LiftedOp I).IsEquivalence := AsSmall.equiv.isEquivalence_functor
  have : (mapHomotopyCategory (indexIso I).inv).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso
      (indexIso I).inv).isEquivalence_mapHomotopyCategory
  unfold indexFunctor
  infer_instance

private instance : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op).Quasicategory :=
  have : (nerve I).op.Quasicategory := quasicategory_op
  (quasicategory_ulift_iff _).2 inferInstance

/-- The presheaf of path components of a presheaf of spaces on the nerve of `I`. -/
def presheafπ₀ (I : Type u) [SmallCategory I] :
    (printedPresheaves (nerve I)).HomotopyCategory ⥤ Iᵒᵖ ⥤ Type u :=
  valuesFunctor _ _ ⋙ (Functor.whiskeringRight _ _ _).obj spacesπ₀ ⋙
    (Functor.whiskeringLeft _ _ _).obj (indexFunctor I)

private theorem isTruncatedObject_diagramOf {F : (printedPresheaves (nerve I)) _⦋0⦌}
    (hF : IsTruncatedObject 0 F) (x) : IsTruncatedObject 0 ((diagramOf F).app (op ⦋0⦌) x) :=
  eval_vertex F x ▸ isTruncatedObject_presheaf_iff_value.1 hF (SSet.opObjEquiv x.down)

/-- Morphisms to a `0`-truncated presheaf of spaces are the maps of presheaves on path
components. -/
theorem bijective_presheafπ₀_map (F G : (printedPresheaves (nerve I)) _⦋0⦌)
    (hG : IsTruncatedObject 0 G) :
    Function.Bijective fun φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G ↦
      (presheafπ₀ I).map φ := by
  have h₁ := bijective_valuesFunctor_map F G (isTruncatedObject_diagramOf hG)
  have h₂ := bijective_whiskerRight spacesπ₀ ((valuesFunctor _ _).obj (.mk F))
    ((valuesFunctor _ _).obj (.mk G)) fun a b ↦
      bijective_spacesπ₀_map_of_isTruncatedObject (isTruncatedObject_diagramOf hG
        (HomotopyCategory.objEquiv b))
  have h₃ := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ (Type u)).obj (indexFunctor I))).map_bijective
      ((valuesFunctor _ _).obj (.mk F) ⋙ spacesπ₀) ((valuesFunctor _ _).obj (.mk G) ⋙ spacesπ₀)
  exact h₃.comp (h₂.comp h₁)

/-- The presheaf of path components of the presheaf of discrete spaces of `P` is `P`. -/
def presheafπ₀DiscretePresheafIso (P : Iᵒᵖ ⥤ Type u) :
    (presheafπ₀ I).obj (.mk (discretePresheaf P)) ≅ P :=
  have hg : (indexIso I).inv ≫ diagramOf (discretePresheaf P) =
      discreteSpacesDiagram (AsSmall.down ⋙ P) := by
    rw [diagramOf, discretePresheaf, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  Functor.isoWhiskerLeft (AsSmall.up : Iᵒᵖ ⥤ LiftedOp I)
    (Functor.isoWhiskerLeft (toNerveHomotopyCategory (LiftedOp I)) (Functor.isoWhiskerRight
      (eqToIso (congrArg Cat.Hom.toFunctor
        (hoFunctor.map_comp (indexIso I).inv (diagramOf (discretePresheaf P))))).symm spacesπ₀) ≪≫
      discreteDiagramIso _ hg)

/-- The presheaf of discrete spaces of a presheaf of sets is `0`-truncated. -/
theorem isTruncatedObject_discretePresheaf (P : Iᵒᵖ ⥤ Type u) :
    IsTruncatedObject 0 (discretePresheaf P) :=
  isTruncatedObject_functionSpaceVertexEquiv _ fun x ↦
    isTruncatedObject_discreteSpacesDiagram _ ((indexIso I).hom.app (op ⦋0⦌) x)

/-- The `0`-truncated presheaves of spaces. -/
private abbrev truncatedProperty (I : Type u) [SmallCategory I] :
    ObjectProperty (printedPresheaves (nerve I)).HomotopyCategory :=
  fun F ↦ IsTruncatedObject 0 (HomotopyCategory.objEquiv F)

private theorem fullyFaithful_truncated :
    Nonempty ((truncatedProperty I).ι ⋙ presheafπ₀ I).FullyFaithful := by
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro X Y
  exact (bijective_presheafπ₀_map _ _ Y.property).comp
    ((truncatedProperty I).fullyFaithfulι.map_bijective X Y)

/-- A `0`-truncated presheaf of spaces is equivalent to the presheaf of discrete spaces of its
presheaf of path components. -/
theorem nonempty_iso_discretePresheaf {F : (printedPresheaves (nerve I)) _⦋0⦌}
    (hF : IsTruncatedObject 0 F) :
    Nonempty (HomotopyCategory.mk F ≅ .mk (discretePresheaf ((presheafπ₀ I).obj (.mk F)))) := by
  obtain ⟨h⟩ := fullyFaithful_truncated (I := I)
  let X : (truncatedProperty I).FullSubcategory := ⟨.mk F, hF⟩
  let Y : (truncatedProperty I).FullSubcategory :=
    ⟨.mk (discretePresheaf ((presheafπ₀ I).obj (.mk F))), isTruncatedObject_discretePresheaf _⟩
  exact ⟨(truncatedProperty I).ι.mapIso (h.preimageIso (X := X) (Y := Y)
    (presheafπ₀DiscretePresheafIso _).symm)⟩

/-- Being an Ind-object is invariant under equivalence of presheaves. -/
theorem isIndObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {F G : (printedPresheaves C) _⦋0⦌} (e : HomotopyCategory.mk F ≅ .mk G) :
    IsIndObject C κ F ↔ IsIndObject C κ G := by
  have : C.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have h : AreHomotopic (printedPresheafMap C F) (printedPresheafMap C G) := by
    rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨e⟩
  exact (pointedSpacesPullback_zigzag_of_areHomotopic h).isKappaFiltered_op_iff κ

/-- The objects of `Ind_κ(N(I))` are `0`-truncated presheaves of spaces. -/
theorem isTruncatedObject_of_isIndObject_nerve {κ : Cardinal.{v}}
    {F : (printedPresheaves (nerve I)) _⦋0⦌} (hF : IsIndObject (nerve I) κ F) :
    IsTruncatedObject 0 F :=
  hF.isTruncatedObject (isHomotopyTruncated_rightMappingSpace_of_nCategory (n := 1) (by norm_num)
    ⟨nerve I, 𝟙 _, isNCategory_one_nerve I, SimplicialMap.IsCategoricalEquivalence.id _⟩)

/-- A `0`-truncated presheaf of spaces is an Ind-object if and only if its presheaf of path
components is an ordinary Ind-object. -/
theorem isIndObject_nerve_iff_presheafπ₀ {F : (printedPresheaves (nerve I)) _⦋0⦌}
    (hF : IsTruncatedObject 0 F) :
    IsIndObject (nerve I) Cardinal.aleph0.{u + 1} F ↔
      Limits.IsIndObject ((presheafπ₀ I).obj (.mk F)) := by
  obtain ⟨e⟩ := nonempty_iso_discretePresheaf hF
  exact (isIndObject_iff_of_iso e).trans (isIndObject_discretePresheaf_iff _)

/-! ### The homotopy category of the Ind-category -/

/-- The quasicategory `Ind(N(I))`. -/
private abbrev IndNerve (I : Type u) [SmallCategory I] : SSet.{u + 1} :=
  indObjects (nerve I) Cardinal.aleph0.{u + 1}

private instance : (printedPresheaves (nerve I)).Quasicategory :=
  functorSimplicialSet_quasicategory _ spaces

private instance : (IndNerve I).Quasicategory := fullSubcategory_quasicategory _

private theorem isIndObject_of_mem (F : (IndNerve I) _⦋0⦌) :
    IsIndObject (nerve I) Cardinal.aleph0.{u + 1} F.val :=
  (mem_indObjects_obj_zero _ _ _).1 F.property

/-- The functor from the homotopy category of `Ind(N(I))` to the ordinary Ind-objects. -/
private def toOrdinaryIndObjects (I : Type u) [SmallCategory I] :
    (IndNerve I).HomotopyCategory ⥤
      ObjectProperty.FullSubcategory (Limits.IsIndObject (C := I)) :=
  ObjectProperty.lift _ (mapHomotopyCategory (indObjects (nerve I) Cardinal.aleph0.{u + 1}).ι ⋙
    presheafπ₀ I) fun F ↦
      let hF := isIndObject_of_mem (HomotopyCategory.objEquiv F)
      (isIndObject_nerve_iff_presheafπ₀ (isTruncatedObject_of_isIndObject_nerve hF)).1 hF

private instance : (toOrdinaryIndObjects I).IsEquivalence := by
  let ι := (indObjects (nerve I) Cardinal.aleph0.{u + 1}).ι
  have hι : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have h := hι.ordinary.some
  have hff : (mapHomotopyCategory (indObjects (nerve I) Cardinal.aleph0.{u + 1}).ι ⋙
      presheafπ₀ I).FullyFaithful := by
    refine ((Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun X Y ↦ ?_).some
    exact (bijective_presheafπ₀_map _ _ (isTruncatedObject_of_isIndObject_nerve
      (isIndObject_of_mem (HomotopyCategory.objEquiv Y)))).comp (h.map_bijective X Y)
  have hL : (toOrdinaryIndObjects I).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := ObjectProperty.ι _) hff
  refine ⟨hL.faithful, hL.full, ⟨fun P ↦ ?_⟩⟩
  · refine ⟨.mk ⟨discretePresheaf P.obj, (mem_indObjects_obj_zero _ _ _).2
      ((isIndObject_discretePresheaf_iff _).2 P.property)⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact presheafπ₀DiscretePresheafIso P.obj

/-- The homotopy category of `Ind(N(I))` is the ordinary category of Ind-objects of `I`. -/
def homotopyCategoryIndObjectsNerveEquivalence (I : Type u) [SmallCategory I] :
    (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}).HomotopyCategory ≌ Ind I :=
  (toOrdinaryIndObjects I).asEquivalence.trans (Ind.equivalence I).symm

/-- The underlying presheaf of an object of `Ind(N(I))` is its presheaf of path components. -/
def homotopyCategoryIndObjectsNerveEquivalenceInclusionIso (I : Type u) [SmallCategory I] :
    (homotopyCategoryIndObjectsNerveEquivalence I).functor ⋙ Ind.inclusion I ≅
      mapHomotopyCategory (indObjects (nerve I) Cardinal.aleph0.{u + 1}).ι ⋙ presheafπ₀ I :=
  Functor.isoWhiskerLeft (toOrdinaryIndObjects I)
    (Functor.isoWhiskerRight (Ind.equivalence I).counitIso (ObjectProperty.ι _))

private theorem isHomotopyTruncated_indNerve (F G : (IndNerve I) _⦋0⦌) :
    IsHomotopyTruncated 0 (rightMappingSpace F G) :=
  isHomotopyTruncated_rightMappingSpace_indObjects
    (isHomotopyTruncated_rightMappingSpace_of_nCategory (C := nerve I) (n := 1) (by norm_num)
      ⟨nerve I, 𝟙 _, isNCategory_one_nerve I, SimplicialMap.IsCategoricalEquivalence.id _⟩) F G

/-- The nerve of an equivalence of categories is a categorical equivalence. -/
private theorem isCategoricalEquivalence_nerveMap {A B : Type u} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ?_⟩
  refine ⟨fun Y ↦ ?_⟩
  let N := toNerveHomotopyCategory B
  let a := F.objPreimage (N.objPreimage Y)
  exact ⟨(toNerveHomotopyCategory A).obj a, ⟨eqToIso (congrArg HomotopyCategory.mk
    (nerveMap_app_mk₀ F a)) ≪≫ N.mapIso (F.objObjPreimageIso _) ≪≫ N.objObjPreimageIso Y⟩⟩

/-- If the mapping spaces of a quasicategory are `0`-truncated, then it is equivalent to the nerve
of its homotopy category. -/
private theorem isCategoricalEquivalence_nerveUnit {T : SSet.{u}} [T.Quasicategory]
    (hT : ∀ x y : T _⦋0⦌, IsHomotopyTruncated 0 (rightMappingSpace x y)) :
    SimplicialMap.IsCategoricalEquivalence (nerveAdjunction.unit.app T) := by
  obtain ⟨D, f, hD, hf⟩ := ((tfae_categoricalEquivalence_isNCategory (C := T) (n := 1)
    (by norm_num)).out 3 2).1 hT
  have : D.Quasicategory := hD.quasicategory
  have : IsIso (nerveAdjunction.unit.app D) := hD.isIso_nerveAdjunction_unit
  have : (SSet.mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  refine hf.of_precomp ?_
  have hnat : f ≫ nerveAdjunction.unit.app T =
      nerveAdjunction.unit.app D ≫ nerveMap (SSet.mapHomotopyCategory f) :=
    nerveAdjunction.unit.naturality f
  rw [hnat]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (isCategoricalEquivalence_nerveMap _)

/-- **HTT Remark 5.3.5.6**, the ordinary case. `Ind(N(I))` is equivalent to the nerve of its
homotopy category. -/
theorem isCategoricalEquivalence_nerveUnit_indObjects_nerve (I : Type u) [SmallCategory I] :
    SimplicialMap.IsCategoricalEquivalence (nerveAdjunction.unit.app
      (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1})) :=
  isCategoricalEquivalence_nerveUnit isHomotopyTruncated_indNerve

/-- **HTT Remark 5.3.5.6**, the ordinary case. `Ind(N(I))` is equivalent to the nerve of the
ordinary category of Ind-objects of `I`. -/
theorem exists_isCategoricalEquivalence_indObjects_nerve_ind (I : Type u) [SmallCategory I] :
    ∃ f : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶
      nerve (AsSmall.{u + 1} (Ind I)), SimplicialMap.IsCategoricalEquivalence f :=
  let E := (homotopyCategoryIndObjectsNerveEquivalence I).trans AsSmall.equiv
  ⟨_, (isCategoricalEquivalence_nerveUnit_indObjects_nerve I).comp
    (isCategoricalEquivalence_nerveMap E.functor)⟩

/-- The ordinary category `J` with `Ind(N(I)) ≃ N(J)` is unique up to equivalence: it is the
category of Ind-objects of `I`. -/
def equivalenceIndOfIndObjectsNerve {J : Type (u + 1)} [SmallCategory J]
    (f : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve J)
    (hf : SimplicialMap.IsCategoricalEquivalence f) : Ind I ≌ J :=
  have : (mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  (homotopyCategoryIndObjectsNerveEquivalence I).symm.trans
    ((mapHomotopyCategory f).asEquivalence.trans (toNerveHomotopyCategory J).asEquivalence.symm)

/-- The equivalence of `equivalenceIndOfIndObjectsNerve` is induced by the given functor `f`. -/
def equivalenceIndOfIndObjectsNerveIso {J : Type (u + 1)} [SmallCategory J]
    (f : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve J)
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (F : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌) :
    (equivalenceIndOfIndObjectsNerve f hf).functor.obj
      ((homotopyCategoryIndObjectsNerveEquivalence I).functor.obj (.mk F)) ≅
        nerveEquiv (f.app (op ⦋0⦌) F) :=
  have : (mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  let N := toNerveHomotopyCategory J
  (mapHomotopyCategory f ⋙ N.asEquivalence.inverse).mapIso
    ((homotopyCategoryIndObjectsNerveEquivalence I).unitIso.app _).symm ≪≫
    N.asEquivalence.inverse.mapIso (eqToIso (congrArg HomotopyCategory.mk
      (nerveEquiv.symm_apply_apply (f.app (op ⦋0⦌) F)).symm)) ≪≫
      (N.asEquivalence.unitIso.app (nerveEquiv (f.app (op ⦋0⦌) F))).symm

/-! ### Representable presheaves -/

private def valueIso (F : (printedPresheaves (nerve I)) _⦋0⦌) (v) :
    HomotopyCategory.mk ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) F) ≅
      HomotopyCategory.mk ((diagramOf F).app (op ⦋0⦌) v) :=
  eqToIso (congrArg HomotopyCategory.mk (eval_vertex F v))

private theorem map_valueIso_hom {F G : (printedPresheaves (nerve I)) _⦋0⦌}
    (φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G) (v)
    (x : spacesπ₀.obj (.mk ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) F))) :
    spacesπ₀.map (valueHom φ v) (spacesπ₀.map (valueIso F v).hom x) =
      spacesπ₀.map (valueIso G v).hom
        ((mapHomotopyCategory (evalAtVertex v spaces.{u}) ⋙ spacesπ₀).map φ x) := by
  have h : (valueIso F v).hom ≫ valueHom φ v =
      (mapHomotopyCategory (evalAtVertex v spaces.{u})).map φ ≫ (valueIso G v).hom := by
    unfold valueHom valueIso
    rw [eqToIso.hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl]
    exact Category.id_comp _
  exact (Functor.map_comp_apply spacesπ₀ (valueIso F v).hom (valueHom φ v) x).symm.trans
    ((ConcreteCategory.congr_hom (congrArg spacesπ₀.map h) x).trans
      (Functor.map_comp_apply spacesπ₀
        ((mapHomotopyCategory (evalAtVertex v spaces.{u})).map φ) (valueIso G v).hom x))

private theorem presheafπ₀_map_app {F G : (printedPresheaves (nerve I)) _⦋0⦌}
    (φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk G) (i : I) (x) :
    ((presheafπ₀ I).map φ).app (op i) x =
      spacesπ₀.map (valueHom φ (printedYonedaEvaluationVertex (A := nerve I) (nerveVertex i))) x :=
  rfl

/-- The value at `i` of the presheaf of path components consists of the path components of the
value at the corresponding vertex. -/
private def evaluationIso (i : I) :
    mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (A := nerve I) (nerveVertex i))
      spaces.{u}) ⋙ spacesπ₀ ≅ presheafπ₀ I ⋙ (evaluation Iᵒᵖ (Type u)).obj (op i) :=
  NatIso.ofComponents (fun F ↦ spacesπ₀.mapIso (valueIso (HomotopyCategory.objEquiv F) _))
    fun {F G} φ ↦ by
      ext x
      exact ((presheafπ₀_map_app (F := HomotopyCategory.objEquiv F)
        (G := HomotopyCategory.objEquiv G) φ i _).trans (map_valueIso_hom φ _ x)).symm

/-- If `c` corepresents `Q ⋙ V` and every object of `D` comes from an object of `C` on which `Q`
is fully faithful, then `Q(c)` corepresents `V`. -/
private theorem nonempty_corepresentableBy_obj {C D : Type*} [Category* C] [Category* D]
    (Q : C ⥤ D) (V : D ⥤ Type u) (c : C) (R : (Q ⋙ V).CorepresentableBy c)
    (h : ∀ d : D, ∃ c', Nonempty (Q.obj c' ≅ d) ∧
      Function.Bijective fun φ : c ⟶ c' ↦ Q.map φ) : Nonempty (V.CorepresentableBy (Q.obj c)) := by
  have hb (d : D) : Function.Bijective fun f : Q.obj c ⟶ d ↦ V.map f (R.homEquiv (𝟙 c)) := by
    obtain ⟨c', ⟨e⟩, hc'⟩ := h d
    refine (Function.Bijective.of_comp_iff _
      (((Iso.refl _).homCongr e).bijective.comp hc')).1 ?_
    convert (V.mapIso e).toEquiv.bijective.comp R.homEquiv.bijective using 1
    funext φ
    have := R.homEquiv_eq φ
    simp only [Function.comp_apply, Iso.homCongr_apply, this]
    simp
  exact ⟨{ homEquiv := fun {d} ↦ Equiv.ofBijective _ (hb d)
           homEquiv_comp := fun g f ↦ Functor.map_comp_apply V f g _ }⟩

/-- The presheaf of path components of the representable presheaf of spaces at `i` is the
representable presheaf of sets at `i`. -/
theorem nonempty_presheafπ₀_printedYonedaVertex_iso (i : I) :
    Nonempty ((presheafπ₀ I).obj (.mk (printedYonedaVertex (nerveVertex i))) ≅ yoneda.obj i) := by
  obtain ⟨R₀⟩ := nonempty_corepresentableBy_printedYonedaVertex (A := nerve I) (nerveVertex i)
  obtain ⟨R⟩ := nonempty_corepresentableBy_obj _ _ _ (R₀.ofIso (evaluationIso i)) fun G ↦
    ⟨.mk (discretePresheaf G), ⟨presheafπ₀DiscretePresheafIso G⟩,
      bijective_presheafπ₀_map _ _ (isTruncatedObject_discretePresheaf G)⟩
  let R' : ((evaluation Iᵒᵖ (Type u)).obj (op i)).CorepresentableBy (yoneda.obj i) :=
    { homEquiv := yonedaEquiv
      homEquiv_comp := fun _ _ ↦ rfl }
  exact ⟨R.uniqueUpToIso R'⟩

/-- Representable presheaves are Ind-objects of the nerve. -/
theorem isIndObject_printedYonedaVertex_nerve (i : I) :
    IsIndObject (nerve I) Cardinal.aleph0.{u + 1} (printedYonedaVertex (nerveVertex i)) := by
  have h : IsTruncatedObject 0 (printedYonedaVertex (nerveVertex i : (nerve I) _⦋0⦌)) :=
    isTruncatedObject_presheaf_iff_value.2 fun x ↦ isTruncatedObject_value_printedYonedaVertex
      (isHomotopyTruncated_rightMappingSpace_of_nCategory (C := nerve I) (n := 1) (by norm_num)
        ⟨nerve I, 𝟙 _, isNCategory_one_nerve I, SimplicialMap.IsCategoricalEquivalence.id _⟩) x _
  obtain ⟨e⟩ := nonempty_presheafπ₀_printedYonedaVertex_iso i
  exact (isIndObject_nerve_iff_presheafπ₀ h).2
    ((Limits.IsIndObject.iff_of_iso e.hom).2 (Limits.isIndObject_yoneda i))

/-- The object `j(i)` of `Ind(N(I))` given by an object `i` of `I`. -/
def indObjectsNerveYoneda (i : I) :
    (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨printedYonedaVertex (nerveVertex i),
    (mem_indObjects_obj_zero _ _ _).2 (isIndObject_printedYonedaVertex_nerve i)⟩

/-- Under the equivalence with the ordinary category of Ind-objects the object `j(i)` corresponds
to the Ind-object represented by `i`. -/
theorem nonempty_homotopyCategoryIndObjectsNerveEquivalence_yoneda_iso (i : I) :
    Nonempty ((homotopyCategoryIndObjectsNerveEquivalence I).functor.obj
      (.mk (indObjectsNerveYoneda i)) ≅
      Ind.yoneda.obj i) := by
  obtain ⟨e⟩ := nonempty_presheafπ₀_printedYonedaVertex_iso i
  exact ⟨(Ind.inclusion.fullyFaithful (C := I)).preimageIso
    ((homotopyCategoryIndObjectsNerveEquivalenceInclusionIso I).app _ ≪≫ e ≪≫
      (Ind.yonedaCompInclusion.app i).symm)⟩

/-! ### Compact generation -/

/-- The Ind-objects represented by the objects of `I` are finitely presentable. -/
theorem isFinitelyPresentable_ind_yoneda (i : I) :
    IsFinitelyPresentable.{u} (Ind.yoneda.obj i : Ind I) := by
  let a : (Ind.inclusion I).obj (Ind.yoneda.obj i) ≅ yoneda.obj i := Ind.yonedaCompInclusion.app i
  let e : coyoneda.obj (op (Ind.yoneda.obj i : Ind I)) ≅
      Ind.inclusion I ⋙ (evaluation Iᵒᵖ (Type u)).obj (op i) :=
    NatIso.ofComponents (fun X ↦ (((Ind.inclusion.fullyFaithful (C := I)).homEquiv.trans
      (a.homCongr (Iso.refl _))).trans yonedaEquiv).toIso) fun {X Y} g ↦ by
        ext f
        change yonedaEquiv (a.inv ≫ (Ind.inclusion I).map (f ≫ g) ≫ 𝟙 _) =
          ((Ind.inclusion I).map g).app (op i)
            (yonedaEquiv (a.inv ≫ (Ind.inclusion I).map f ≫ 𝟙 _))
        rw [Functor.map_comp, Category.comp_id, Category.comp_id,
          ← CategoryTheory.yonedaEquiv_comp, Category.assoc]
  have : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  refine ⟨fun A _ hA ↦ ?_⟩
  have : CategoryTheory.IsFiltered A := (isCardinalFiltered_aleph0_iff A).1 hA
  exact preservesColimitsOfShape_of_natIso e.symm

section Model

variable {J : Type (u + 1)} [SmallCategory J]
  (f : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve J)
  (hf : SimplicialMap.IsCategoricalEquivalence f)

include hf

/-- **HTT Remark 5.3.5.6**, the ordinary case. A category `J` with `Ind(N(I)) ≃ N(J)` has small
filtered colimits. -/
theorem hasFilteredColimitsOfSize_of_indObjects_nerve_equivalence :
    HasFilteredColimitsOfSize.{u, u} J :=
  let E := equivalenceIndOfIndObjectsNerve f hf
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence E.inverse⟩

/-- **HTT Remark 5.3.5.6**, the ordinary case. Let `J` be a category with `Ind(N(I)) ≃ N(J)`. Then
there is a fully faithful functor `F : I ⥤ J`, which corresponds on objects to the Yoneda embedding
of `N(I)` in `Ind(N(I))`. The objects `F(i)` are finitely presentable, that is compact, and every
object of `J` is a small filtered colimit of such objects. -/
theorem exists_fullyFaithful_compact_generators_of_indObjects_nerve_equivalence :
    ∃ F : I ⥤ J, F.Full ∧ F.Faithful ∧
      (∀ i, Nonempty (F.obj i ≅ nerveEquiv (f.app (op ⦋0⦌) (indObjectsNerveYoneda i)))) ∧
      (∀ i, IsFinitelyPresentable.{u} (F.obj i)) ∧
      ∀ X : J, ∃ (A : Type u) (_ : SmallCategory A) (_ : CategoryTheory.IsFiltered A) (D : A ⥤ I)
        (c : Cocone (D ⋙ F)), c.pt = X ∧ Nonempty (IsColimit c) := by
  let E := equivalenceIndOfIndObjectsNerve f hf
  have : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  refine ⟨Ind.yoneda ⋙ E.functor, inferInstance, inferInstance, fun i ↦ ?_, fun i ↦ ?_,
    fun X ↦ ?_⟩
  · obtain ⟨e⟩ := nonempty_homotopyCategoryIndObjectsNerveEquivalence_yoneda_iso i
    exact ⟨E.functor.mapIso e.symm ≪≫ equivalenceIndOfIndObjectsNerveIso f hf _⟩
  · have := isFinitelyPresentable_ind_yoneda i
    exact isCardinalPresentable_of_equivalence (Ind.yoneda.obj i : Ind I) Cardinal.aleph0.{u} E
  · let P := (E.inverse.obj X).presentation
    let c := colimit.cocone (P.F ⋙ Ind.yoneda)
    let e : E.functor.obj c.pt ≅ X :=
      E.functor.mapIso (Ind.colimitPresentationCompYoneda (E.inverse.obj X)) ≪≫ E.counitIso.app X
    exact ⟨P.I, inferInstance, inferInstance, P.F, (E.functor.mapCocone c).extend e.hom, rfl,
      ⟨IsColimit.extendIso e.hom (isColimitOfPreserves E.functor (colimit.isColimit _))⟩⟩

end Model

end SetValued
end
end HigherToposTheory
