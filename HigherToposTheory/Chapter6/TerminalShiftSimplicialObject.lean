module

public import HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits
public import HigherToposTheory.Chapter6.CartesianTransformations
public import HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.CechShiftedSquares
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The terminal shift of a simplicial object

[HTT Lemma 6.1.3.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=572),
April 2017, printed pp. 554–555. Adjoining a final element factors through the
endpoint simplex category. For a groupoid object, the square over a vertex
inclusion is the face square for the original ordinal and the edge from that
vertex to the new endpoint. Pullback cancellation gives the square over every
ordinal map. The comparison uses the ordinal-indexed face square of
`GroupoidObjects` and the square shape of `CechShiftedSquares`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace EndpointSimplexCategory

/-- View the marked ordinal as an ordinary ordinal, retaining its endpoint and
the entire underlying map. -/
@[expose] def toSimplexCategory : EndpointSimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.size⦌
  map f := SimplexCategory.Hom.mk f.val
  map_id _ := rfl
  map_comp _ _ := rfl

end EndpointSimplexCategory

namespace TerminalShift

/-- Adjoin a new terminal element to an augmented ordinal, including the empty
ordinal, and extend every map by sending the new endpoint to the new endpoint. -/
@[expose] def ordinal : AugmentedSimplexCategory ⥤ SimplexCategory :=
  EndpointSimplexCategory.inclusion ⋙ EndpointSimplexCategory.toSimplexCategory

/-- The ordinary restriction of terminal adjunction. -/
@[expose] def ordinary : SimplexCategory ⥤ SimplexCategory :=
  EndpointSimplexCategory.ordinaryInclusion ⋙ EndpointSimplexCategory.toSimplexCategory

/-- Include each ordinary ordinal as the initial segment of its terminal shift. -/
@[expose] def inclusion : 𝟭 SimplexCategory ⟶ ordinary where
  app _ := SimplexCategory.Hom.mk Fin.castSuccOrderEmb.toOrderHom
  naturality _ _ f := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact (EndpointSimplexCategory.extendLast_castSucc
      (Fin.castSuccOrderEmb.toOrderHom.comp f.toOrderHom) i).symm

/-- The opposite nerve of terminal adjunction on augmented ordinals. -/
@[expose] def indexMap : augmentedSimplicialObjectIndex.{u} ⟶ (simplexCategoryNerve.{u}).op :=
  nerveMap (AsSmall.down ⋙ ordinal ⋙ AsSmall.up).op ≫
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom

/-- The ordinary category underlying the opposite simplex nerve. -/
abbrev Index := (AsSmall.{u} SimplexCategory)ᵒᵖ

/-- Terminal adjunction on the ordinary opposite index. -/
abbrev indexShift : Index.{u} ⥤ Index.{u} :=
  (AsSmall.down ⋙ ordinary ⋙ AsSmall.up).op

/-- The opposite of the inclusions of the initial segments. -/
@[expose] def projection : indexShift.{u} ⟶ 𝟭 Index.{u} where
  app a := (AsSmall.up.map (inclusion.app (AsSmall.down.obj a.unop))).op
  naturality _ _ f := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    exact (inclusion.naturality f.unop.down).symm

/-- Compare the nerve of the opposite ordinal category with the opposite nerve. -/
abbrev indexIso := nerveOpIso (AsSmall.{u} SimplexCategory)

open CechShiftedSquares (edgeFunctor yonedaEquiv_symm_mk₁)

/-- The ordinary comparison as an interval of endofunctors of the ordinal index. -/
@[expose] def arrowCurried : ULift.{u} (Fin 2) ⥤ (Index.{u} ⥤ Index.{u}) :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
    ComposableArrows.mk₁ projection

/-- The nerve of the inclusion-induced comparison, with the interval factor first. -/
@[expose] def arrow : (Δ[1] : SSet.{u}) ⊗ nerve Index.{u} ⟶ nerve Index.{u} :=
  ((stdSimplex.isoNerve.{u} 1).hom ▷ nerve Index.{u}) ≫
    nerveProdComparison _ _ ≫ nerveMap (Functor.uncurry.obj arrowCurried.{u})

private theorem arrow_restrict (i : Fin 2) :
    leftCylinderEndpoint i (nerve Index.{u}) ≫
      arrow.{u} = nerveMap (arrowCurried.{u}.obj (ULift.up i)) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun a ha ↦ ?_)
  have h (g : (ULift.up i : ULift.{u} (Fin 2)) ⟶ ULift.up i) :
      arrowCurried.{u}.map g = 𝟙 _ := by
    rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
  change (arrowCurried.{u}.map (_ : ULift.up i ⟶ ULift.up i)).app _ ≫
    (arrowCurried.{u}.obj (ULift.up i)).map _ = _
  erw [h, NatTrans.id_app, Category.id_comp]

open CechShiftedSquares
  (coneToSquarePoset squarePosetToProd tensorHom_isoNerve_comp_nerveProdComparison
    faceSquareShapeIso_hom_comp_squareIsoNerve_assoc initialFace card_initialFace
    ordinalProjection_map_homMk faceSimplexMap_apply_eq)
open SimplicialObjectRestriction (FaceCospan)

private abbrev FaceCone := Join PointCat.{u} FaceCospan.{u}

private def squareFunctor {a b : Index.{u}} (g : a ⟶ b) :
    FaceCone.{u} ⥤ Index.{u} :=
  coneToSquarePoset ⋙ squarePosetToProd ⋙
    (𝟭 (ULift.{u} (Fin 2))).prod (edgeFunctor g) ⋙ Functor.uncurry.obj arrowCurried.{u}

private abbrev edge {a b : Index.{u}} (g : a ⟶ b) : (Δ[1] : SSet.{u}) ⟶ nerve Index.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g)

private theorem square_eq {a b : Index.{u}} (g : a ⟶ b) :
    faceSquareShapeIso.{u}.hom ≫ ((Δ[1] : SSet.{u}) ◁ edge g) ≫ arrow =
      (leftConeNerveIso FaceCospan.{u}).hom ≫ nerveMap (squareFunctor g) := by
  unfold edge
  rw [yonedaEquiv_symm_mk₁]
  have h :
      ((Δ[1] : SSet.{u}) ◁ ((stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap (edgeFunctor g))) ≫
          arrow =
        ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
          nerveProdComparison (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ≫
            nerveMap ((𝟭 (ULift.{u} (Fin 2))).prod (edgeFunctor g) ⋙
              Functor.uncurry.obj arrowCurried.{u}) :=
    rfl
  rw [h, ← Category.assoc ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom),
    tensorHom_isoNerve_comp_nerveProdComparison, Category.assoc]
  erw [faceSquareShapeIso_hom_comp_squareIsoNerve_assoc]
  rfl

private abbrev vertex (n : ℕ) (j : Fin (n + 1)) :
    (op (AsSmall.up.obj ⦋n⦌) : Index.{u}) ⟶ op (AsSmall.up.obj ⦋0⦌) :=
  (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).op

private abbrev vertexFace {n : ℕ} (j : Fin (n + 1)) : Finset (Fin (n + 2)) :=
  {j.castSucc, Fin.last (n + 1)}

private theorem vertexFace_inter {n : ℕ} (j : Fin (n + 1)) :
    initialFace n ∩ vertexFace j = {j.castSucc} := by
  ext x
  simp only [initialFace, vertexFace, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl⟩
    · rfl
    · exact absurd rfl hx
  · rintro rfl
    exact ⟨Fin.castSucc_ne_last _, Or.inl rfl⟩

private theorem vertexFace_union {n : ℕ} (j : Fin (n + 1)) :
    initialFace n ∪ vertexFace j = Finset.univ := by
  ext x
  simp only [initialFace, vertexFace, Finset.mem_union, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_insert, Finset.mem_singleton, iff_true]
  by_cases hx : x = Fin.last (n + 1)
  · exact Or.inr (Or.inr hx)
  · exact Or.inl hx

private theorem vertex_mem_initialFace {n : ℕ} (j : Fin (n + 1)) : j.castSucc ∈ initialFace n :=
  Finset.mem_erase.2 ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩

private theorem vertex_mem_vertexFace {n : ℕ} (j : Fin (n + 1)) : j.castSucc ∈ vertexFace j :=
  Finset.mem_insert_self _ _

private theorem card_vertexFace {n : ℕ} (j : Fin (n + 1)) : (vertexFace j).card - 1 = 1 := by
  rw [Finset.card_pair (Fin.castSucc_ne_last _)]

private abbrev faceFunctor {N : ℕ} (S T : Finset (Fin (N + 1))) (s : Fin (N + 1))
    (hS : s ∈ S) (hT : s ∈ T) : FaceCone.{u} ⥤ Index.{u} :=
  (opOpEquivalence _).inverse ⋙ (mySquareData S T s hS hT ⋙
    SimplicialObjectRestriction.ordinalProjection Δ[N]).op

private theorem faceFunctor_eq_diagram {C : SSet.{u}} (U : SimplicialObjectIn C)
    {N : ℕ} (S T : Finset (Fin (N + 1))) (s : Fin (N + 1)) (hS : s ∈ S) (hT : s ∈ T) :
    mySquareIndexMap S T s hS hT ≫ SimplicialObjectRestriction.diagram U Δ[N] =
      (leftConeNerveIso FaceCospan.{u}).hom ≫ nerveMap (faceFunctor S T s hS hT) ≫
        indexIso.hom ≫ U := by
  simp only [SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
    mySquareIndexMap, Category.assoc]
  congr 1

private abbrev faceVertexFunctor {n : ℕ} (j : Fin (n + 1)) : FaceCone.{u} ⥤ Index.{u} :=
  faceFunctor (initialFace n) (vertexFace j) j.castSucc
    (vertex_mem_initialFace j) (vertex_mem_vertexFace j)

private abbrev coneApex : FaceCone.{u} := Join.left (ULift.up 0 : PointCat.{u})

private def coneLeg (x : FaceCone.{u}) : coneApex ⟶ x :=
  match x with
  | .left p => (Join.inclLeft _ _).map (homOfLE (Fin.zero_le p.down))
  | .right c => Join.edge (ULift.up 0) c

private theorem faceVertexFunctor_obj {n : ℕ} (j : Fin (n + 1)) (x : FaceCone.{u}) :
    (faceVertexFunctor j).obj x = (squareFunctor (vertex n j)).obj x := by
  rcases x with _ | ⟨⟨_ | (_ | _)⟩⟩
  · rfl
  · rfl
  · change op (AsSmall.up.obj ⦋(initialFace n).card - 1⦌) = _
    rw [card_initialFace]
    rfl
  · change op (AsSmall.up.obj ⦋(vertexFace j).card - 1⦌) = _
    rw [card_vertexFace]
    rfl

private theorem index_hom_eq {a b b' : ℕ}
    (f : (op (AsSmall.up.obj ⦋a⦌) : Index.{u}) ⟶ op (AsSmall.up.obj ⦋b⦌))
    (g : (op (AsSmall.up.obj ⦋a⦌) : Index.{u}) ⟶ op (AsSmall.up.obj ⦋b'⦌))
    (h : b = b') (p : op (AsSmall.up.obj ⦋b⦌) = op (AsSmall.up.obj ⦋b'⦌))
    (he : ∀ i, (f.unop.down.toOrderHom i).val =
      (g.unop.down.toOrderHom (Fin.cast (congrArg (· + 1) h) i)).val) :
    f ≫ eqToHom p = g := by
  subst b'
  simp only [eqToHom_refl, Category.comp_id]
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  ext i
  exact he i

set_option backward.isDefEq.respectTransparency false in
private theorem faceVertexFunctor_leg {n : ℕ} (j : Fin (n + 1)) (x : FaceCone.{u}) :
    (faceVertexFunctor j).map (coneLeg x) ≫ eqToHom (faceVertexFunctor_obj j x) =
      (squareFunctor (vertex n j)).map (coneLeg x) := by
  rcases x with p | ⟨⟨_ | (_ | _)⟩⟩
  · obtain rfl : p = (ULift.up 0 : PointCat.{u}) := Subsingleton.elim _ _
    have h : coneLeg coneApex = 𝟙 _ := Subsingleton.elim _ _
    rw [h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rw [Category.id_comp]
    rfl
  · refine index_hom_eq _ _ rfl _ fun i ↦ ?_
    dsimp [faceVertexFunctor, faceFunctor, coneLeg, mySquareData]
    rw [ordinalProjection_map_homMk]
    change ((faceSimplexMap {j.castSucc} _).toOrderHom i).val = j.val
    rw [faceSimplexMap_singleton]
    rfl
  · refine index_hom_eq _ _ (card_initialFace n) _ fun i ↦ ?_
    dsimp [faceVertexFunctor, faceFunctor, coneLeg, mySquareData]
    rw [ordinalProjection_map_homMk]
    change ((faceSimplexMap (initialFace n) _).toOrderHom i).val = i.val
    erw [faceSimplexMap_apply_eq (initialFace n) _
      (fun x ↦ (⟨x.val, by have := x.isLt; have he := card_initialFace n; omega⟩ :
        Fin (n + 2)))
      (fun x ↦ Finset.mem_erase.2 ⟨Fin.ne_of_lt (by
        have hx := x.isLt
        have he := card_initialFace n
        change x.val < n + 1
        omega), Finset.mem_univ _⟩)
      (fun _ _ h ↦ h)]
  · refine index_hom_eq _ _ (card_vertexFace j) _ fun i ↦ ?_
    dsimp [faceVertexFunctor, faceFunctor, coneLeg, mySquareData]
    rw [ordinalProjection_map_homMk]
    let hSize : Fin ((vertexFace j).card - 1 + 1) ≃o Fin 2 :=
      Fin.castOrderIso (congrArg (· + 1) (card_vertexFace j))
    let f (x : Fin ((vertexFace j).card - 1 + 1)) : Fin (n + 2) :=
      if hSize x = 0 then j.castSucc else Fin.last (n + 1)
    have hf : ∀ x, f x ∈ vertexFace j := by
      intro x
      unfold f
      split <;> simp [vertexFace]
    have hm : StrictMono f := by
      intro x y hxy
      have hlt := hSize.strictMono hxy
      have hx : hSize x = 0 := Fin.ext (by omega)
      have hy : hSize y ≠ 0 := Fin.ne_of_gt (hx ▸ hlt)
      simp [f, hx, hy]
    let right : FaceCone.{u} := Join.right (AsSmall.up.obj WalkingCospan.right)
    have hRight (k : Fin 2) :
        (((squareFunctor (vertex n j)).map (coneLeg right)).unop.down.toOrderHom k).val =
          (if k = 0 then j.castSucc else Fin.last (n + 1)).val := by
      fin_cases k <;> rfl
    change ((faceSimplexMap (vertexFace j) _).toOrderHom i).val =
      (((squareFunctor (vertex n j)).map (coneLeg right)).unop.down.toOrderHom
        (Fin.cast (congrArg (· + 1) (card_vertexFace j)) i)).val
    erw [faceSimplexMap_apply_eq (vertexFace j) _ f hf hm, hRight]
    simp only [f, hSize, Fin.castOrderIso_apply]

private theorem faceVertexFunctor_epi {n : ℕ} (j : Fin (n + 1)) (x : FaceCone.{u}) :
    Epi ((faceVertexFunctor j).map (coneLeg x)) := by
  rcases x with p | ⟨⟨_ | (_ | _)⟩⟩
  · obtain rfl : p = (ULift.up 0 : PointCat.{u}) := Subsingleton.elim _ _
    rw [show coneLeg coneApex = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    infer_instance
  all_goals
    dsimp [faceVertexFunctor, faceFunctor, coneLeg, mySquareData]
    rw [ordinalProjection_map_homMk]
    constructor
    intro Z f g h
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply SimplexCategory.Hom.ext
    ext i
    apply congrArg Fin.val
    exact faceSimplexMap_injective _
      (spanSubset_nonempty (vertex_mem_initialFace j) (vertex_mem_vertexFace j) _)
      (congrArg (fun v ↦ v.unop.down.toOrderHom i) h)

set_option backward.isDefEq.respectTransparency false in
private theorem faceVertexFunctor_eq {n : ℕ} (j : Fin (n + 1)) :
    faceVertexFunctor.{u} j = squareFunctor (vertex n j) := by
  let h := faceVertexFunctor_obj.{u} j
  refine Functor.ext_of_iso (NatIso.ofComponents (fun x ↦ eqToIso (h x)) ?_) h (fun _ ↦ rfl)
  intro x y f
  change (faceVertexFunctor j).map f ≫ eqToHom (h y) =
    eqToHom (h x) ≫ (squareFunctor (vertex n j)).map f
  have := faceVertexFunctor_epi j x
  apply (cancel_epi ((faceVertexFunctor j).map (coneLeg x))).1
  have hl : coneLeg x ≫ f = coneLeg y := Subsingleton.elim _ _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hl, faceVertexFunctor_leg]
  rw [← Category.assoc ((faceVertexFunctor j).map (coneLeg x)), faceVertexFunctor_leg,
    ← CategoryTheory.Functor.map_comp, hl]

end TerminalShift

namespace SimplicialObjectIn

open TerminalShift

variable {C : SSet.{u}}

/-- The augmented simplicial object obtained by terminal adjunction on the index. -/
@[expose] def terminalShift (U : SimplicialObjectIn C) : AugmentedSimplicialObjectIn C :=
  indexMap ≫ U

/-- The split extension retains the ordinal and all maps after forgetting the
mark on the endpoint. -/
@[expose] def terminalShiftExtension (U : SimplicialObjectIn C) :
    EndpointSimplexCategory.index.{u} ⟶ C :=
  nerveMap (AsSmall.down ⋙ EndpointSimplexCategory.toSimplexCategory ⋙ AsSmall.up).op ≫
    TerminalShift.indexIso.hom ≫ U

set_option backward.isDefEq.respectTransparency false in
/-- The split extension restricts to the actual augmented terminal shift. -/
@[reassoc] theorem terminalShiftExtension_restrict (U : SimplicialObjectIn C) :
    EndpointSimplexCategory.augmentationInclusion ≫ U.terminalShiftExtension = U.terminalShift := by
  simp only [terminalShiftExtension, terminalShift, indexMap,
    EndpointSimplexCategory.augmentationInclusion, Category.assoc]
  rfl

/-- HTT Lemma 6.1.3.17(1). The shifted augmentation realizes its ordinary diagram,
whose coefficients are those of the original object at the shifted ordinals. -/
theorem isGeometricRealization_terminalShift [C.Quasicategory] (U : SimplicialObjectIn C) :
    IsGeometricRealization U.terminalShift.forget U.terminalShift :=
  U.terminalShift.isGeometricRealization_of_endpointExtension _
    (terminalShiftExtension_restrict U)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the shift to ordinary ordinals uses the shifted ordinary
index functor, with the empty ordinal removed. -/
theorem terminalShift_forget (U : SimplicialObjectIn C) :
    U.terminalShift.forget = TerminalShift.indexIso.inv ≫ nerveMap indexShift.{u} ≫
      TerminalShift.indexIso.hom ≫ U := by
  simp only [AugmentedSimplicialObjectIn.forget_eq, terminalShift, indexMap,
    simplicialObjectAugmentationInclusion_eq, Category.assoc]
  rfl

/-- The inclusion-induced transformation from the shifted ordinary restriction to
the original simplicial object. Its components and squares come from the same
ordinary natural transformation before taking nerves. -/
@[expose] def terminalShiftTransformation (U : SimplicialObjectIn C) :
    (simplexCategoryNerve.{u}).op ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  TerminalShift.indexIso.inv ≫ curry (arrow ≫ TerminalShift.indexIso.hom ≫ U)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem terminalShiftTransformation_source (U : SimplicialObjectIn C) :
    U.terminalShiftTransformation ≫ arrowEndpoint C 0 = U.terminalShift.forget := by
  rw [terminalShiftTransformation, Category.assoc,
    LeanFormalizations.Quasicategories.curry_arrowEndpoint, terminalShift_forget]
  rw [← Category.assoc (leftCylinderEndpoint 0 _), TerminalShift.arrow_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem terminalShiftTransformation_target (U : SimplicialObjectIn C) :
    U.terminalShiftTransformation ≫ arrowEndpoint C 1 = U := by
  rw [terminalShiftTransformation, Category.assoc,
    LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  rw [← Category.assoc (leftCylinderEndpoint 1 _), TerminalShift.arrow_restrict]
  change TerminalShift.indexIso.inv ≫ nerveMap (𝟭 Index.{u}) ≫ _ = _
  rw [nerveMap_id, Category.id_comp, Iso.inv_hom_id_assoc]


set_option backward.isDefEq.respectTransparency false in
/-- The empty ordinal shifts to `[0]`, giving the original zeroth term at the apex. -/
theorem terminalShift_augmentationVertex (U : SimplicialObjectIn C) :
    U.terminalShift.augmentationVertex = U.degree 0 := by
  rw [AugmentedSimplicialObjectIn.augmentationVertex, terminalShift, indexMap]
  let a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ := op (AsSmall.up.obj WithInitial.star)
  let t := nerveMap (AsSmall.down ⋙ ordinal ⋙ AsSmall.up).op
  change SSet.const (nerveVertex a) ≫ (t ≫ TerminalShift.indexIso.hom) ≫ U = U.degree 0
  rw [Category.assoc, ← Category.assoc (SSet.const _) t, SSet.const_comp, SimplicialObjectIn.degree]
  have hp : t.app (op ⦋0⦌) (nerveVertex a) =
      nerveVertex (op (AsSmall.up.obj ⦋0⦌) : Index.{u}) := ComposableArrows.ext₀ rfl
  rw [hp]
  rfl

private theorem terminalShift_vertex_cartesian_iff [C.Quasicategory] (U : SimplicialObjectIn C)
    (n : ℕ) (j : Fin (n + 1)) :
    IsCartesianEdge (arrowEndpoint C 1)
        (edge (vertex n j) ≫ curry (arrow ≫ TerminalShift.indexIso.hom ≫ U)) ↔
      IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U
        (CechShiftedSquares.initialFace n) (vertexFace j) j.castSucc (vertexFace_inter j)) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram_faceSquareShapeIso,
    uncurry_natural_left, uncurry_curry]
  have h := congrArg (· ≫ TerminalShift.indexIso.hom ≫ U) (square_eq (vertex n j))
  simp only [Category.assoc] at h
  rw [← Category.assoc (faceSquareShapeIso.hom), Category.assoc,
    h, ← faceVertexFunctor_eq, ← faceFunctor_eq_diagram,
    isLimitDiagram_mySquare_iff_faceSquareDiagram U _ _ _ (vertexFace_inter j)]

private theorem terminalShift_vertex_cartesian [C.Quasicategory] {U : SimplicialObjectIn C}
    (hU : IsGroupoidObject U) (n : ℕ) (j : Fin (n + 1)) :
    IsCartesianEdge (arrowEndpoint C 1)
      (edge (vertex n j) ≫ curry (arrow ≫ TerminalShift.indexIso.hom ≫ U)) :=
  (terminalShift_vertex_cartesian_iff U n j).2
    ((isGroupoidObject_iff_faceSquare U).1 hU (n + 1) _ _ _ (vertexFace_union j)
      (vertexFace_inter j))

set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma 6.1.3.17(2). The inclusion-induced transformation of a shifted
groupoid object is Cartesian on every edge. -/
theorem isCartesianTransformation_terminalShift [C.Quasicategory] {U : SimplicialObjectIn C}
    (hU : IsGroupoidObject U) : IsCartesianTransformation U.terminalShiftTransformation := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  let T := curry (arrow ≫ TerminalShift.indexIso.hom ≫ U)
  change IsCartesianEdge (arrowEndpoint C 1) (e ≫ TerminalShift.indexIso.inv ≫ T)
  obtain ⟨a, b, g, hg⟩ := ComposableArrows.mk₁_surjective
    (SSet.yonedaEquiv (e ≫ TerminalShift.indexIso.inv))
  have he : e ≫ TerminalShift.indexIso.inv = edge g :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hg)
  rw [← Category.assoc, he]
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  let v := vertex b.len (0 : Fin (b.len + 1))
  have hv : g ≫ v = vertex a.len (g.unop.down.toOrderHom 0) := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rfl
  let triangle : (Δ[2] : SSet.{u}) ⟶ nerve Index.{u} :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂ g v)
  have h₀ : stdSimplex.δ 0 ≫ triangle = edge v :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ 0).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₀_mk₂_eq _ _))
  have h₁ : stdSimplex.δ 1 ≫ triangle = edge (g ≫ v) :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ 1).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₁_mk₂_eq _ _))
  have h₂ : stdSimplex.δ 2 ≫ triangle = edge g :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ 2).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq _ _))
  have cancel := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
    (triangle ≫ T) (by rw [← Category.assoc, h₀]; exact terminalShift_vertex_cartesian hU _ _)
  rw [← Category.assoc, h₂, ← Category.assoc, h₁, hv] at cancel
  exact cancel.2 (terminalShift_vertex_cartesian hU _ _)

end SimplicialObjectIn

end
end HigherToposTheory
