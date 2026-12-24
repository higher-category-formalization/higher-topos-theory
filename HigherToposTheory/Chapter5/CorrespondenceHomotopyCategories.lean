module

public import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
public import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
public import HigherToposTheory.Chapter5.CollageAdjunctionComparison
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.LeftAdjointableSquares

import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Homotopy categories of an interval correspondence

Let `M` be a correspondence over the walking arrow whose endpoints are the strict fibers, as in
HTT Definition 5.2.2.1 (April 2017). A functor `f` associated to `M` on the left represents the
mixed morphisms in the homotopy category of the total space, and so does a functor `g` associated to
`M` on the right. This gives an adjunction between `hf` and `hg` which is characterized by the
cylinders of `f` and `g`. The strict fibers themselves are treated in
`HigherToposTheory.correspondenceHomotopyAdjunction`; here the endpoints are only isomorphic to
them, as for the collage of HTT Proposition 5.2.4.6.

## Main definitions and results

- `homotopyAdjunction`: the adjunction `hf ⊣ hg` induced by the two cylinders.
- `homotopyAdjunction_homEquiv_eq_iff`, `eq_homotopyAdjunction`: its characterization by the edges
  `x ⟶ f x` and `g y ⟶ y` of the correspondence, and the uniqueness.
- `exists_isUnit_homotopyAdjunction`: its unit is the class of a unit transformation of the
  ∞-categorical adjunction.
- `exists_homotopyCategory_comparison`: the comparison with an adjunction of ordinary categories.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.CollageComparison
open scoped Simplicial

universe u v₁ v₂ u₁ u₂

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

/-- Passage to homotopy categories respects composition; the components are identities. -/
@[expose] def mapHomotopyCategoryCompIso {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    mapHomotopyCategory (a ≫ b) ≅ mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _)
    fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

private theorem mapHomotopyCategory_comp_map {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    {x y : X _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (a ≫ b)).map φ =
      (mapHomotopyCategory b).map ((mapHomotopyCategory a).map φ) :=
  (Category.comp_id _).symm.trans
    (((mapHomotopyCategoryCompIso a b).hom.naturality φ).trans (Category.id_comp _))

variable {C D : SSet.{u}} {M : IntervalCorrespondence C D}

namespace Cylinder

variable {K : SSet.{u}} {left right : K ⟶ M.total}

/-- A cylinder is a homotopy between its two ends. -/
def homotopy (H : M.Cylinder left right) : SSet.Homotopy left right where
  h := H.hom
  h₀ := H.atSource
  h₁ := H.atTarget
  rel := ((Subcomplex.isInitialBot (X := K)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The component of a cylinder at a vertex. -/
def edge (H : M.Cylinder left right) (x : K _⦋0⦌) :
    M.total.Edge (left.app (op ⦋0⦌) x) (right.app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy H.homotopy.toSimplicialObjectHomotopy x

theorem yonedaEquiv_symm_edge (H : M.Cylinder left right) (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (H.edge x).edge = intervalEdge x ≫ H.hom :=
  simplicialHomotopy_component_yoneda H.homotopy x

/-- The natural transformation which a cylinder induces on homotopy categories. -/
def homotopyTrans [M.total.Quasicategory] (H : M.Cylinder left right) :
    mapHomotopyCategory left ⟶ mapHomotopyCategory right :=
  homotopyNatTransOfHomotopy H.homotopy

@[simp]
theorem homotopyTrans_app [M.total.Quasicategory] (H : M.Cylinder left right) (x : K _⦋0⦌) :
    H.homotopyTrans.app (HomotopyCategory.mk x) = HomotopyCategory.homMk (H.edge x) := by
  rfl

end Cylinder

variable [M.total.Quasicategory]

/-- The transformation of homotopy categories given by a cylinder of a left associated functor. -/
def leftHomotopyTrans {f : C ⟶ D} (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion)) :
    mapHomotopyCategory M.sourceInclusion ⟶
      mapHomotopyCategory f ⋙ mapHomotopyCategory M.targetInclusion :=
  H.homotopyTrans ≫ (mapHomotopyCategoryCompIso _ _).hom

theorem leftHomotopyTrans_app {f : C ⟶ D}
    (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion)) (x : C _⦋0⦌) :
    (leftHomotopyTrans H).app (HomotopyCategory.mk x) = HomotopyCategory.homMk (H.edge x) :=
  Category.comp_id _

/-- The transformation of homotopy categories given by a cylinder of a right associated functor. -/
def rightHomotopyTrans {g : D ⟶ C} (H : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion) :
    mapHomotopyCategory g ⋙ mapHomotopyCategory M.sourceInclusion ⟶
      mapHomotopyCategory M.targetInclusion :=
  (mapHomotopyCategoryCompIso _ _).inv ≫ H.homotopyTrans

theorem rightHomotopyTrans_app {g : D ⟶ C}
    (H : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion) (y : D _⦋0⦌) :
    (rightHomotopyTrans H).app (HomotopyCategory.mk y) = HomotopyCategory.homMk (H.edge y) :=
  Category.id_comp _

private theorem bijective_map_of_isIso {X Y : SSet.{u}} (e : X ⟶ Y) [IsIso e]
    (x y : X.HomotopyCategory) :
    Function.Bijective fun φ : x ⟶ y ↦ (mapHomotopyCategory e).map φ := by
  let E := Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso e))
  have : (mapHomotopyCategory e).IsEquivalence := inferInstanceAs E.functor.IsEquivalence
  exact (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory e)).map_bijective x y

theorem representsLeft [IsIso M.target] [InnerFibration M.projection] {f : C ⟶ D}
    (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hH : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ H.hom)) :
    RepresentsLeft (leftHomotopyTrans H) := by
  intro x y
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  have h := (bijective_precomp_cocartesianEdge M.projection
    (x := M.source.app (op ⦋0⦌) x) (y := M.target.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (H.edge x)
    ((H.yonedaEquiv_symm_edge x).symm ▸ hH x)
    (M.target.app (op ⦋0⦌) y)).comp (bijective_map_of_isIso M.target
      (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) (HomotopyCategory.mk y))
  convert! h using 1
  funext φ
  exact congrArg₂ (· ≫ ·) (leftHomotopyTrans_app H x)
    (mapHomotopyCategory_comp_map M.target _ (x := f.app (op ⦋0⦌) x) φ)

theorem representsRight [IsIso M.source] [InnerFibration M.projection] {g : D ⟶ C}
    (H : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hH : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ H.hom)) :
    RepresentsRight (rightHomotopyTrans H) := by
  intro x y
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  have h := (bijective_postcomp_cartesianEdge M.projection
    (x := M.source.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)) (y := M.target.app (op ⦋0⦌) y) (H.edge y)
    ((H.yonedaEquiv_symm_edge y).symm ▸ hH y)
    (M.source.app (op ⦋0⦌) x)).comp (bijective_map_of_isIso M.source
      (HomotopyCategory.mk x) (HomotopyCategory.mk (g.app (op ⦋0⦌) y)))
  convert! h using 1
  funext φ
  exact congrArg₂ (· ≫ ·) (mapHomotopyCategory_comp_map M.source _ (y := g.app (op ⦋0⦌) y) φ)
    (rightHomotopyTrans_app H y)

section Adjunction

variable [IsIso M.source] [IsIso M.target] [InnerFibration M.projection] {f : C ⟶ D} {g : D ⟶ C}
  (K : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
  (hK : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ K.hom))
  (J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
  (hJ : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ J.hom))

/-- **The adjunction on homotopy categories induced by an adjunction of ∞-categories.** Let `f` and
`g` be the functors associated to a correspondence `M` by the cylinders `K` and `J`. The adjunction
`hf ⊣ hg` sends `φ : f x ⟶ y` to the unique `ψ : x ⟶ g y` such that the composites
`x ⟶ f x ⟶ y` and `x ⟶ g y ⟶ y` in the homotopy category of `M` agree, see
`homotopyAdjunction_homEquiv_eq_iff`. Its unit is a unit transformation of ∞-categories, see
`exists_isUnit_homotopyAdjunction`. -/
def homotopyAdjunction : mapHomotopyCategory f ⊣ mapHomotopyCategory g :=
  CollageComparison.adjunction (representsLeft K hK) (representsRight J hJ)

/-- The characterization of the induced adjunction by the edges `x ⟶ f x` and `g y ⟶ y` of the
correspondence. -/
theorem homotopyAdjunction_homEquiv_eq_iff {x : C _⦋0⦌} {y : D _⦋0⦌}
    (φ : (mapHomotopyCategory f).obj (HomotopyCategory.mk x) ⟶ HomotopyCategory.mk y)
    (ψ : HomotopyCategory.mk x ⟶ (mapHomotopyCategory g).obj (HomotopyCategory.mk y)) :
    (homotopyAdjunction K hK J hJ).homEquiv _ _ φ = ψ ↔
      HomotopyCategory.homMk (K.edge x) ≫ (mapHomotopyCategory M.targetInclusion).map φ =
        (mapHomotopyCategory M.sourceInclusion).map ψ ≫ HomotopyCategory.homMk (J.edge y) := by
  refine (adjunction_homEquiv_eq_iff (representsLeft K hK) (representsRight J hJ) φ ψ).trans ?_
  rw [leftHomotopyTrans_app, rightHomotopyTrans_app]
  rfl

/-- The unit of the induced adjunction, followed by the edge `g (f x) ⟶ f x`, is `x ⟶ f x`. -/
theorem homotopyAdjunction_unit_app (x : C _⦋0⦌) :
    (mapHomotopyCategory M.sourceInclusion).map
        ((homotopyAdjunction K hK J hJ).unit.app (HomotopyCategory.mk x)) ≫
      HomotopyCategory.homMk (J.edge (f.app (op ⦋0⦌) x)) = HomotopyCategory.homMk (K.edge x) := by
  refine ((homotopyAdjunction_homEquiv_eq_iff K hK J hJ (y := f.app (op ⦋0⦌) x) (𝟙 _) _).1
    (Adjunction.homEquiv_id _ _)).symm.trans ?_
  exact (congrArg (HomotopyCategory.homMk (K.edge x) ≫ ·)
    ((mapHomotopyCategory M.targetInclusion).map_id _)).trans (Category.comp_id _)

/-- The induced adjunction is the only one whose unit is compatible with the two cylinders. -/
theorem eq_homotopyAdjunction (B : mapHomotopyCategory f ⊣ mapHomotopyCategory g)
    (hB : ∀ x : C _⦋0⦌,
      (mapHomotopyCategory M.sourceInclusion).map (B.unit.app (HomotopyCategory.mk x)) ≫
        HomotopyCategory.homMk (J.edge (f.app (op ⦋0⦌) x)) = HomotopyCategory.homMk (K.edge x)) :
    B = homotopyAdjunction K hK J hJ := by
  apply Adjunction.ext
  apply NatTrans.ext
  funext x
  induction x using HomotopyCategory.rec with | mk x
  refine (representsRight J hJ (HomotopyCategory.mk x)
    (HomotopyCategory.mk (f.app (op ⦋0⦌) x))).1 ?_
  dsimp only
  rw [rightHomotopyTrans_app]
  exact (hB x).trans (homotopyAdjunction_unit_app K hK J hJ x).symm

/-- **The induced adjunction comes from the ∞-adjunction.** There is a unit transformation
`η : 𝟙 ⟶ f ≫ g` in the sense of HTT Definition 5.2.2.7 and Proposition 5.2.2.8 (April 2017) whose
components represent the unit of `homotopyAdjunction`. -/
theorem exists_isUnit_homotopyAdjunction [C.Quasicategory] [D.Quasicategory]
    (hM : IsCartesianFibration M.projection) :
    ∃ η : AdjunctionUnitTransformation f g, η.IsUnit ∧ ∀ x : C _⦋0⦌,
      (homotopyAdjunction K hK J hJ).unit.app (HomotopyCategory.mk x) =
        HomotopyCategory.homMk (η.component x) := by
  obtain ⟨η, T, h₀, h₁, -, h₂⟩ :=
    exists_adjunctionUnitTransformation_of_isIso_source M hM f g K J hJ
  let B := homotopyAdjunction K hK J hJ
  have key (x : C _⦋0⦌) : B.unit.app (HomotopyCategory.mk x) =
      HomotopyCategory.homMk (η.component x) := by
    let t : Edge.CompStruct ((η.component x).map M.sourceInclusion)
        (J.edge (f.app (op ⦋0⦌) x)) (K.edge x) := by
      refine vertexEvaluation_compStruct x T ?_ ?_ ?_
      · rw [← h₂, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η.component_yoneda]
        exact vertexEvaluation_postcomp x η.h _
      · rw [h₀, J.yonedaEquiv_symm_edge]
        exact vertexEvaluation_whiskerRight x f J.hom
      · rw [h₁, K.yonedaEquiv_symm_edge]
        rfl
    refine (representsRight J hJ (HomotopyCategory.mk x)
      (HomotopyCategory.mk (f.app (op ⦋0⦌) x))).1 ?_
    dsimp only
    rw [rightHomotopyTrans_app]
    exact (homotopyAdjunction_unit_app K hK J hJ x).trans (HomotopyCategory.homMk_comp_homMk t).symm
  have hM' := M.isCocartesianFibration_of_associatedLeft ⟨K, hK⟩
  let N : QuasicategoryAdjunction C D :=
    { M with
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := hM
      cocartesian := hM' }
  have hfg : IsQuasicategoryLeftAdjoint f g := ⟨N, ⟨K, hK⟩, ⟨J, hJ⟩⟩
  refine ⟨η, hfg.isUnit_of_bijective_component_comp η fun x y ↦ ?_, key⟩
  convert! (B.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk y)).bijective using 1
  funext φ
  exact ((B.homEquiv_unit _ _ _).trans (congrArg (· ≫ (mapHomotopyCategory g).map φ) (key x))).symm

end Adjunction

/-- Comparison of the adjunction `homotopyAdjunction` of a correspondence with an adjunction
`L ⊣ R`. The input is a functor `Ψ` on the homotopy category of the total space which restricts to
`k ⋙ L` on the source and to `m` on the target, for equivalences `k` and `m`, and which is bijective
on mixed morphisms. The isomorphisms `α` and `β` are given by `Ψ` on the edges of the two cylinders,
and they carry the adjunction `hf ⊣ hg` induced by these cylinders to `L ⊣ R`. -/
theorem exists_homotopyCategory_comparison [IsIso M.source] [IsIso M.target]
    [InnerFibration M.projection] {A' : Type u₁} [Category.{v₁} A'] {B' : Type u₂}
    [Category.{v₂} B'] {k : C.HomotopyCategory ⥤ A'} {m : D.HomotopyCategory ⥤ B'}
    [k.IsEquivalence] [m.IsEquivalence] {L : A' ⥤ B'} {R : B' ⥤ A'} (adj : L ⊣ R)
    {Ψ : M.total.HomotopyCategory ⥤ B'} (σ : k ⋙ L ≅ mapHomotopyCategory M.sourceInclusion ⋙ Ψ)
    (τ : mapHomotopyCategory M.targetInclusion ⋙ Ψ ≅ m)
    (hΨ : ∀ x y, Function.Bijective fun φ : (mapHomotopyCategory M.sourceInclusion).obj x ⟶
      (mapHomotopyCategory M.targetInclusion).obj y ↦ Ψ.map φ)
    {f : C ⟶ D} {g : D ⟶ C} (K : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hK : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ K.hom))
    (J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hJ : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ J.hom)) :
    ∃ (α : k ⋙ L ≅ mapHomotopyCategory f ⋙ m) (β : mapHomotopyCategory g ⋙ k ≅ m ⋙ R),
      (∀ x : C _⦋0⦌, α.hom.app (HomotopyCategory.mk x) = σ.hom.app (HomotopyCategory.mk x) ≫
        Ψ.map (HomotopyCategory.homMk (K.edge x)) ≫
          τ.hom.app (HomotopyCategory.mk (f.app (op ⦋0⦌) x))) ∧
      (∀ y : D _⦋0⦌, β.hom.app (HomotopyCategory.mk y) = adj.homEquiv _ _
        (σ.hom.app (HomotopyCategory.mk (g.app (op ⦋0⦌) y)) ≫
          Ψ.map (HomotopyCategory.homMk (J.edge y)) ≫ τ.hom.app (HomotopyCategory.mk y))) ∧
      ∀ (x) (y) (φ : (mapHomotopyCategory f).obj x ⟶ y),
        adj.homEquiv _ _ (α.hom.app x ≫ m.map φ) =
          k.map ((homotopyAdjunction K hK J hJ).homEquiv x y φ) ≫ β.hom.app y := by
  have hl := representsLeft K hK
  have hr := representsRight J hJ
  have := isIso_leftTrans σ τ hΨ hl
  have := isIso_rightTrans σ τ hΨ adj hr
  refine ⟨asIso (leftTrans σ τ _), asIso (rightTrans σ τ adj _), fun x ↦ ?_, fun y ↦ ?_,
    fun _ _ φ ↦ homEquiv_leftTrans σ τ adj hl hr φ⟩
  · exact congrArg (fun e ↦ σ.hom.app (HomotopyCategory.mk x) ≫ Ψ.map e ≫ τ.hom.app _)
      (leftHomotopyTrans_app K x)
  · exact congrArg (fun e ↦ adj.homEquiv _ _
      (σ.hom.app (HomotopyCategory.mk (g.app (op ⦋0⦌) y)) ≫ Ψ.map e ≫ τ.hom.app _))
        (rightHomotopyTrans_app J y)

end

end HigherToposTheory.IntervalCorrespondence
