module

public import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
public import HigherToposTheory.Chapter7.SpacesArrowsOverEdge
public import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupsDetermined
public import HigherToposTheory.Chapter7.SpacesSphereEvaluation
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter7.SpacesArrowsOverEdge
import all HigherToposTheory.Chapter7.SpacesSphereEvaluation
import all HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupsDetermined
import all HigherToposTheory.Chapter7.YonedaPathComponents

/-!
# Points of the fibres of a space over `X`

Let `X` be a Kan complex with a vertex `x`, let `P` be a pullback functor along `x : * ⟶ X`, and let
`v` be an object of the slice of `spaces` over `X`. We describe the set `fibreComponents P v` of
path components of the fibre `x^* v`.

- `fibrePoint P ψ`: the component of `x^* v` given by a morphism `ψ` from `x : * ⟶ X` to `v` in the
  homotopy category of the slice. It is the image of the tautological point of the fibre of
  `x : * ⟶ X`.
- `bijective_fibrePoint`: this is a bijection from the set of these morphisms to
  `fibreComponents P v`, natural in `v` (`fibreComponentsMap_fibrePoint`).
- `simplicialHomotopyGroupEquiv_eq_fibrePoint`: let `σ : X ^ Sⁿ ⟶ t` be a `0`-truncation over `X`.
  The bijection from `πₙ(X, x)` to the components of `x^* t` given by `σ` sends the class of a
  pointed sphere `s` to the point given by `s : * ⟶ X ^ Sⁿ` followed by `σ`.

The proof takes place in the homotopy category of the arrows over the edge `x`: the morphism from
`* ⟶ *` to `x : * ⟶ X` is coCartesian, and the projection `x^* v ⟶ v` is Cartesian.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : KanCat.{u}} {x : X.obj _⦋0⦌}
  (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))

/-- The set of path components of the fibre `x^* v`. -/
abbrev fibreComponents (v : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) : Type u :=
  spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) v)))

/-- The map on the path components of the fibres given by a morphism of the slice over `X`. -/
abbrev fibreComponentsMap {v w : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    fibreComponents P v → fibreComponents P w :=
  spacesπ₀.map (homotopyCategoryMap (simplicialOvercategoryProjection _)
    (homotopyCategoryMap P.functor φ))

/-- The morphism from `* ⟶ *` to `x : * ⟶ X` over the edge `x`. -/
private def pointSquare : Edge
    ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
      (spaceOver (𝟙 onePointSpace)))
    ((ArrowsOver.ofTarget (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌) (spaceOver (pointHom x))) :=
  spacesOverMapEdge (𝟙 _) rfl

/-- The tautological point of the fibre of `x : * ⟶ X` exists. -/
private theorem exists_pointLift : ∃ κ : HomotopyCategory.mk (spaceOver (𝟙 onePointSpace.{u})) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (spaceOver (pointHom x))),
    homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))) κ ≫
      homMk (P.overEdge _) = homMk pointSquare := by
  obtain ⟨κ, hκ, -⟩ := P.existsUnique_comp_overEdge (homMk (pointSquare (x := x)))
  obtain ⟨κ, rfl⟩ := (ArrowsOver.bijective_map_ofSource _ _).2 κ
  exact ⟨κ, hκ⟩

/-- The tautological point of the fibre of `x : * ⟶ X`. -/
private def pointLift := (exists_pointLift P).choose

private theorem pointLift_comp :
    homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))) (pointLift P) ≫
      homMk (P.overEdge _) =
      homMk pointSquare :=
  (exists_pointLift P).choose_spec

variable {v w : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}

/-- The component of a space `v` over the point which contains the image of a map `* ⟶ v`. -/
private def sectionValue (v : (simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (χ : HomotopyCategory.mk (spaceOver (𝟙 onePointSpace.{u})) ⟶ HomotopyCategory.mk v) :
    spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace v)) :=
  spacesπ₀CorepresentableBy.homEquiv
    (eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (spacesEdgeOfHom (𝟙 _))).symm) ≫
      homotopyCategoryMap (simplicialOvercategoryProjection _) χ)

private theorem bijective_sectionValue (v : (simplicialOvercategory
      (SSet.const (spaces.ofKan onePointSpace.{u}) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    Function.Bijective (sectionValue v) := by
  obtain ⟨ff⟩ := fullyFaithful_homotopyCategory_of_trivialKanFibrations _
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1
      isFinal_onePointSpace.{u})
  have h := congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex
      (spacesEdgeOfHom (𝟙 onePointSpace.{u}))).symm
  refine (spacesπ₀CorepresentableBy.homEquiv.bijective).comp (Function.Bijective.comp
    (g := fun f ↦ eqToHom h ≫ f) ?_ (ff.map_bijective _ _))
  exact ⟨fun _ _ h ↦ (cancel_epi _).1 h, fun f ↦ ⟨inv (eqToHom h) ≫ f, IsIso.hom_inv_id_assoc _ _⟩⟩

private theorem map_ofTarget_naturality (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    homMk (P.overEdge v) ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) φ =
      homotopyCategoryMap (ArrowsOver.ofSource _) (homotopyCategoryMap P.functor φ) ≫
        homMk (P.overEdge w) := by
  obtain ⟨φ, rfl⟩ := HigherToposTheory.SliceClassification.exists_homMk_eq φ
  exact P.homMk_overEdge_naturality φ

private theorem pointLift_comp_map (ψ : HomotopyCategory.mk (spaceOver (pointHom x)) ⟶
      HomotopyCategory.mk v) :
    homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x)))
        (pointLift P ≫ homotopyCategoryMap P.functor ψ) ≫ homMk (P.overEdge v) =
      homMk pointSquare ≫ homotopyCategoryMap (ArrowsOver.ofTarget _) ψ := by
  rw [homotopyCategoryMap_comp, ← pointLift_comp P, Category.assoc, Category.assoc,
    map_ofTarget_naturality]

private theorem bijective_map_ofSource_comp (u : (simplicialOvercategory
      (SSet.const (spaces.ofKan onePointSpace.{u}) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    Function.Bijective fun χ : HomotopyCategory.mk u ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v) ↦
      homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))) χ ≫
        homMk (P.overEdge v) :=
  (ArrowsOver.bijective_comp (P.overEdge v) (P.isCartesianEdge_overEdge v)
    (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource u _)

/-- The point of the fibre `x^* v` given by a morphism from `x : * ⟶ X` to `v` over `X`. -/
def fibrePoint (ψ : HomotopyCategory.mk (spaceOver (pointHom x)) ⟶ HomotopyCategory.mk v) :
    fibreComponents P v :=
  sectionValue _ (pointLift P ≫ homotopyCategoryMap P.functor ψ)

/-- **Points of fibres.** The path components of the fibre `x^* v` are the morphisms from `x : * ⟶
X` to `v` in the homotopy category of the slice over `X`. -/
theorem bijective_fibrePoint :
    Function.Bijective (fibrePoint P (v := v)) := by
  refine (bijective_sectionValue _).comp
    ((Function.Bijective.of_comp_iff' (bijective_map_ofSource_comp P _) _).1 ?_)
  refine (congrArg Function.Bijective (funext fun ψ ↦ (pointLift_comp_map P ψ).symm)).mp ?_
  exact ArrowsOver.bijective_homMk_comp_ofTarget _ (isCocartesianEdge_spacesOverMapEdge_id _) _

/-- The point of the fibre given by a morphism is natural in the target of the morphism. -/
theorem fibreComponentsMap_fibrePoint (ψ : HomotopyCategory.mk (spaceOver (pointHom x)) ⟶
      HomotopyCategory.mk v) (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    fibreComponentsMap P φ (fibrePoint P ψ) = fibrePoint P (ψ ≫ φ) := by
  rw [fibrePoint, fibrePoint, homotopyCategoryMap_comp, sectionValue, sectionValue,
    ← Category.assoc, homotopyCategoryMap_comp _ (pointLift P ≫ _), ← Category.assoc]
  exact (spacesπ₀CorepresentableBy.homEquiv_comp _ _).symm

private theorem spacesπ₀_map_pointHom {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    spacesπ₀.map (homMk (spacesEdgeOfHom (pointHom y)))
      (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit) = π₀.mk (X := Y.obj) y := by
  refine (spacesπ₀_map_homMk _ _).trans ?_
  refine (congrArg (fun f : onePointSpace.{u} ⟶ Y ↦
    mapπ₀ f.hom (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit))
      (spacesHom_spacesEdgeOfHom (pointHom y))).trans ((mapπ₀_mk _ _).trans (congrArg π₀.mk ?_))
  change Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem eqToHom_comp_homMk {D : SSet.{u + 1}} {a a' b : D _⦋0⦌} (h : a' = a) (c : Edge a b)
    {c' : Edge a' b} (hc : c'.edge = c.edge) :
    eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk c = homMk c' := by
  subst h
  obtain rfl := Edge.ext hc
  exact Category.id_comp _

private theorem sectionValue_eq (v : (simplicialOvercategory
      (SSet.const (spaces.ofKan onePointSpace.{u}) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (χ : HomotopyCategory.mk (spaceOver (𝟙 onePointSpace.{u})) ⟶ HomotopyCategory.mk v) :
    sectionValue v χ = spacesπ₀.map (ArrowsOver.sourceHom (ArrowsOver.source_ofSource _)
      (ArrowsOver.source_ofSource_vertex v)
        (homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))) χ))
          (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit) := by
  obtain ⟨c, rfl⟩ := HigherToposTheory.SliceClassification.exists_homMk_eq χ
  have h := simplicialOvercategoryProjection_overcategoryVertex
    (spacesEdgeOfHom (𝟙 onePointSpace.{u}))
  have h₁ : ArrowsOver.sourceHom (ArrowsOver.source_ofSource _)
      (ArrowsOver.source_ofSource_vertex v)
      (homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))) (homMk c)) =
        homMk ((c.map (simplicialOvercategoryProjection _)).ofEq h rfl) :=
    ArrowsOver.sourceHom_homMk _ _ _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ArrowsOver.ofSource_source _) (op ⦋1⦌)) _)
  rw [h₁, sectionValue, homotopyCategoryMap_homMk]
  exact congrArg spacesπ₀CorepresentableBy.homEquiv (eqToHom_comp_homMk h.symm
    (c.map (simplicialOvercategoryProjection _))
    (c' := (c.map (simplicialOvercategoryProjection _)).ofEq h rfl) rfl)

private theorem comp_sphereFibreMap {n : ℕ} (σ : Edge (sphereVertex X n) v)
    (s : (pointedSphereMapSpace X n x).obj _⦋0⦌)
    (w : pointHom s ≫ (ObjectProperty.homMk (SSet.const PUnit.unit) :
      pointedSphereMapSpace X n x ⟶ onePointSpace.{u}) = 𝟙 _) :
    homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x)))
        (homMk (spaceOverEdge (pointHom s) _ w)) ≫ sphereFibreMap P σ =
      homotopyCategoryMap (ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x)))
        (pointLift P ≫ homotopyCategoryMap P.functor (homMk (spaceOverEdge (pointedSphereHom x s)
          (sphereMapEvaluation X n) (pointedSphereHom_evaluation x s)) ≫ homMk σ)) := by
  refine (ArrowsOver.bijective_comp (P.overEdge v) (P.isCartesianEdge_overEdge v)
    (ArrowsOver.ofSource_app_toInterval _ _ _)).1 ?_
  change (_ ≫ _) ≫ _ = _ ≫ _
  rw [pointLift_comp_map, Category.assoc, sphereFibreMap_comp, homotopyCategoryMap_comp,
    homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
    ← Category.assoc, ← Category.assoc, pointSquare,
    homMk_spacesOverMapEdge_comp_spaceOverEdge _ _ _ _ _ (Category.id_comp _)]
  refine congrArg (· ≫ _) ?_
  exact homMk_spaceOverEdge_comp_spacesOverMapEdge _ w (pointedSphereMapInclusion X n x)
    (ObjectProperty.hom_ext _ (isPullback_pointedSphereMapSpace X n x).w) _ rfl

/-- **The bijection on the class of a pointed sphere.** Let `σ` be a `0`-truncation from the space
of spheres in `X` to `v` over `X`. The bijection of HTT Remark 6.5.1.6 given by `σ` sends the class
of a pointed sphere `s` to the point of `x^* v` given by the morphism `s` followed by `σ`. -/
theorem simplicialHomotopyGroupEquiv_eq_fibrePoint {n : ℕ} {σ : Edge (sphereVertex X n) v}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (g : SimplicialHomotopyGroup X.obj n x) (s : (pointedSphereMapSpace X n x).obj _⦋0⦌)
    (hs : equivPointedSphereMapSpace X x n g = π₀.mk s) :
    simplicialHomotopyGroupEquiv P hσ g = fibrePoint P
      (homMk (spaceOverEdge (pointedSphereHom x s) (sphereMapEvaluation X n)
        (pointedSphereHom_evaluation x s)) ≫ homMk σ) := by
  have w : pointHom s ≫ (ObjectProperty.homMk (SSet.const PUnit.unit) :
      pointedSphereMapSpace X n x ⟶ onePointSpace.{u}) = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    ext m z
    exact Subsingleton.elim (α := PUnit) _ _
  rw [simplicialHomotopyGroupEquiv_apply, hs, fibrePoint, sectionValue_eq (x := x),
    ← comp_sphereFibreMap P σ s w, ArrowsOver.sourceHom_comp _ (ArrowsOver.source_ofSource _),
    homotopyCategoryMap_homMk, ArrowsOver.sourceHom_homMk (f := spacesEdgeOfHom (pointHom s)),
    Functor.map_comp]
  · refine Eq.trans ?_ (ConcreteCategory.comp_apply (spacesπ₀.map (homMk (spacesEdgeOfHom
      (pointHom s)))) _ (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit)).symm
    refine congrArg (spacesπ₀.map (ArrowsOver.sourceHom _ _ _)) ?_
    exact (spacesπ₀_map_pointHom s).symm
  · refine Eq.trans ?_ (spaceOverEdge_map_projection (pointHom s) _ w)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ArrowsOver.ofSource_source _) (op ⦋1⦌)) _

end

end HigherToposTheory
