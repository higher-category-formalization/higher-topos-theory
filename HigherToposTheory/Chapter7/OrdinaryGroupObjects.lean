module

public import HigherToposTheory.Chapter7.GroupObjects
public import HigherToposTheory.Chapter4.OrdinaryNerveJoinCones
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
# Group objects of the nerve of an ordinary category

Toward [HTT Example 7.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743) (April 9,
2017, printed p. 725): for an ordinary category `C`, the group objects of `N(C)` (Definition
7.2.2.1, `IsGroupObject`) that come from ordinary simplicial objects of `C` are characterized by
ordinary limit conditions in `C`.

* `nerveSimplicialObject V : N(Δ)ᵒᵖ ⟶ N(C)` is the simplicial object of `N(C)` given by an
  ordinary simplicial object `V`. It is the vertex named by `V` under
  `ordinarySimplicialObjectNerveIso`
  (`simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso`), and its degree-`n` term is
  `V([n])` (`yonedaEquiv_degree_nerveSimplicialObject`).
* `faceSquareFunctor V S T s h : [0] ⋆ (S → {s} ← S′) ⥤ C` is the ordinary square of values of
  `V` on `[n]`, on the faces `S`, `S′` and on the vertex `{s}`, with the face maps between them
  (`faceSquareFunctor_obj_left`, `faceSquareFunctor_obj_left_face`,
  `faceSquareFunctor_obj_right_face`, `faceSquareFunctor_obj_vertex`). The face square of
  Proposition 6.1.2.6 `(4'')` of `nerveSimplicialObject V` is its nerve
  (`faceSquareDiagram_nerveSimplicialObject`), and `faceFanFunctor` is its restriction to the
  two faces (`faceProductDiagram_nerveSimplicialObject`).
* `isGroupoidObject_nerveSimplicialObject_iff`: `nerveSimplicialObject V` is a groupoid object
  exactly when these ordinary squares are pullbacks.
* `isGroupObject_nerveSimplicialObject_iff`: it is a group object exactly when `V([0])` is
  terminal and the fans `V(S) ← V([n]) → V(S′)` are products in `C`.
* `mem_groupObjects_ordinarySimplicialObjectNerveIso_iff`: the same criterion for membership of
  the vertex named by `V` in `Grp(N(C))`. Writing `IsOrdinaryGroupObject` for that criterion,
  `groupObjectsNerveIso` identifies `Grp(N(C))` with the nerve of the full subcategory of
  `Fun(Δᵒᵖ, C)` on the simplicial objects satisfying it: an `m`-simplex of `N(Fun(Δᵒᵖ, C))` lies
  in `Grp(N(C))` exactly when each of its vertices does
  (`ordinarySimplicialObjectNerveIso_app_mem_groupObjects_iff`).

What remains of Example 7.2.2.2 is ordinary category theory: an equivalence between `Grp C` and
that full subcategory (the bar construction), whose nerve is then a categorical equivalence.

Universe scope: `C : Type u` with `SmallCategory C`, as for `ordinarySimplicialObjectNerveIso`.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialObjectRestriction

variable {C : Type u} [SmallCategory C]

/-- The simplicial object `N(Δ)ᵒᵖ ⟶ N(C)` given by an ordinary simplicial object of `C`. -/
def nerveSimplicialObject (V : SimplicialObject C) : SimplicialObjectIn (nerve C) :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap (AsSmall.down.op ⋙ V)

/-- The ordinary square `[0] ⋆ (S → {s} ← S′) ⥤ C` of a simplicial object `V`: the values of `V`
on `[n]`, on the faces `S`, `S′` and on the vertex `{s}`, with the face maps between them. -/
def faceSquareFunctor (V : SimplicialObject C) {n : ℕ} (S T : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) (h : S ∩ T = {s}) : Join (ULift.{u} (Fin 1)) FaceCospan.{u} ⥤ C :=
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  (opOpEquivalence (Join (ULift.{u} (Fin 1)) FaceCospan.{u})).inverse ⋙
    (squareData S T s (Finset.mem_inter.1 hs).1 (Finset.mem_inter.1 hs).2 ⋙
      ordinalProjection Δ[n]).op ⋙ AsSmall.down.op ⋙ V

private theorem faceSquareFunctor_obj (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s})
    (x : Join (ULift.{u} (Fin 1)) FaceCospan.{u}) :
    (faceSquareFunctor V S T s h).obj x =
      V.obj (op ⦋(squareLabel S T s (op x)).card - 1⦌) := by
  change V.obj (op ⦋((squareData S T s _ _).obj (op x)).dim⦌) = _
  rw [simplexFaceDiagram_obj_dim]

/-- The cone point of the face square of `V` is `V([n])`. -/
theorem faceSquareFunctor_obj_left (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) (x : ULift.{u} (Fin 1)) :
    (faceSquareFunctor V S T s h).obj (Join.left x) = V.obj (op ⦋n⦌) := by
  rw [faceSquareFunctor_obj]
  change V.obj (op ⦋(Finset.univ : Finset (Fin (n + 1))).card - 1⦌) = _
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- The first face of the face square of `V` is `V(S) = V([|S| - 1])`. -/
theorem faceSquareFunctor_obj_left_face (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareFunctor V S T s h).obj (Join.right (AsSmall.up.obj WalkingCospan.left)) =
      V.obj (op ⦋S.card - 1⦌) :=
  faceSquareFunctor_obj V S T s h _

/-- The second face of the face square of `V` is `V(S′) = V([|S′| - 1])`. -/
theorem faceSquareFunctor_obj_right_face (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareFunctor V S T s h).obj (Join.right (AsSmall.up.obj WalkingCospan.right)) =
      V.obj (op ⦋T.card - 1⦌) :=
  faceSquareFunctor_obj V S T s h _

/-- The common vertex of the face square of `V` is `V({s}) = V([0])`. -/
theorem faceSquareFunctor_obj_vertex (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareFunctor V S T s h).obj (Join.right (AsSmall.up.obj WalkingCospan.one)) =
      V.obj (op ⦋0⦌) := by
  rw [faceSquareFunctor_obj]
  change V.obj (op ⦋({s} : Finset (Fin (n + 1))).card - 1⦌) = _
  rw [Finset.card_singleton]

/-- The face square of the simplicial object of `N(C)` given by `V` is the nerve of the ordinary
square `faceSquareFunctor V S T s h`. -/
theorem faceSquareDiagram_nerveSimplicialObject (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceSquareDiagram (nerveSimplicialObject V) S T s h =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve FaceCospan)) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) FaceCospan).inv ≫ nerveMap (faceSquareFunctor V S T s h) := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  let G := squareData.{u} S T s (Finset.mem_inter.1 hs).1 (Finset.mem_inter.1 hs).2 ⋙
    ordinalProjection Δ[n]
  have key : (nerveOpIso (Join (ULift.{u} (Fin 1)) FaceCospan.{u})ᵒᵖ).hom ≫
      opFunctor.map (nerveMap G) ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv =
        nerveMap G.op := by
    rw [← nerveMap_op_comp_nerveOpIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]
  change squareShapeIso.hom ≫ (nerveMap (opOpEquivalence _).inverse ≫
      (nerveOpIso (Join (ULift.{u} (Fin 1)) FaceCospan.{u})ᵒᵖ).hom) ≫
    opFunctor.map (nerveMap G) ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
      nerveMap (AsSmall.down.op ⋙ V) = squareShapeIso.hom ≫ nerveMap _
  rw [Category.assoc, reassoc_of% key]
  rfl

/-- A face square of the simplicial object of `N(C)` given by `V` is a Book limit diagram exactly
when the corresponding ordinary square of `V` is a pullback. -/
theorem isLimitDiagram_faceSquareDiagram_nerveSimplicialObject_iff (V : SimplicialObject C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    IsLimitDiagram (faceSquareDiagram (nerveSimplicialObject V) S T s h) ↔
      Nonempty (IsLimit (joinCone (faceSquareFunctor V S T s h))) := by
  rw [faceSquareDiagram_nerveSimplicialObject]
  exact isLimitDiagram_nerveJoin_iff _

/-- The ordinary binary fan `V(S) ← V([n]) → V(S′)` inside `faceSquareFunctor V S T s h`. -/
def faceFanFunctor (V : SimplicialObject C) {n : ℕ} (S T : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    Join (ULift.{u} (Fin 1)) (Discrete FacePairIndex.{u}) ⥤ C :=
  Join.mapPair (𝟭 _) facePairInclusion ⋙ faceSquareFunctor V S T s h

/-- The cone point of the face fan of `V` is `V([n])`. -/
theorem faceFanFunctor_obj_left (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) (x : ULift.{u} (Fin 1)) :
    (faceFanFunctor V S T s h).obj (Join.left x) = V.obj (op ⦋n⦌) :=
  faceSquareFunctor_obj_left V S T s h x

/-- The first factor of the face fan of `V` is `V(S) = V([|S| - 1])`. -/
theorem faceFanFunctor_obj_left_face (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceFanFunctor V S T s h).obj (Join.right ⟨ULift.up WalkingPair.left⟩) =
      V.obj (op ⦋S.card - 1⦌) :=
  faceSquareFunctor_obj_left_face V S T s h

/-- The second factor of the face fan of `V` is `V(S′) = V([|S′| - 1])`. -/
theorem faceFanFunctor_obj_right_face (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceFanFunctor V S T s h).obj (Join.right ⟨ULift.up WalkingPair.right⟩) =
      V.obj (op ⦋T.card - 1⦌) :=
  faceSquareFunctor_obj_right_face V S T s h

private theorem nerveMap_mapPair_facePairInclusion :
    simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{u} (Fin 1))) ×ₘ nerveMap facePairInclusion.{u}) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) FaceCospan.{u}).inv =
      (nerveJoinIso (ULift.{u} (Fin 1)) (Discrete FacePairIndex.{u})).inv ≫
        nerveMap (Join.mapPair (𝟭 _) facePairInclusion.{u}) := by
  have h : nerveMap (Join.mapPair (𝟭 _) facePairInclusion.{u}) ≫
      (nerveJoinIso (ULift.{u} (Fin 1)) FaceCospan.{u}).hom =
        (nerveJoinIso (ULift.{u} (Fin 1)) (Discrete FacePairIndex.{u})).hom ≫
          simplicialJoinBifunctor.map
            (𝟙 (nerve (ULift.{u} (Fin 1))) ×ₘ nerveMap facePairInclusion.{u}) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_naturality
      (𝟭 (ULift.{u} (Fin 1))) facePairInclusion.{u}
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The product cone of the simplicial object of `N(C)` given by `V` is the nerve of the ordinary
binary fan `faceFanFunctor V S T s h`. -/
theorem faceProductDiagram_nerveSimplicialObject (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceProductDiagram (nerveSimplicialObject V) S T s h =
      simplicialJoinBifunctor.map
          ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve (Discrete FacePairIndex.{u}))) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) (Discrete FacePairIndex.{u})).inv ≫
          nerveMap (faceFanFunctor V S T s h) := by
  have hc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap facePairInclusion.{u}) ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve FaceCospan)) =
        simplicialJoinBifunctor.map
          ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve (Discrete FacePairIndex.{u}))) ≫
        simplicialJoinBifunctor.map
          (𝟙 (nerve (ULift.{u} (Fin 1))) ×ₘ nerveMap facePairInclusion.{u}) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  rw [faceProductDiagram, faceSquareDiagram_nerveSimplicialObject, faceProductRestriction,
    reassoc_of% hc, reassoc_of% nerveMap_mapPair_facePairInclusion]
  rfl

/-- The degree-`n` term of the simplicial object of `N(C)` given by `V` is `V([n])`. -/
theorem yonedaEquiv_degree_nerveSimplicialObject (V : SimplicialObject C) (n : ℕ) :
    SSet.yonedaEquiv ((nerveSimplicialObject V).degree n) = nerveEquiv.symm (V.obj (op ⦋n⦌)) := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  change (nerveMap (AsSmall.down.op ⋙ V)).app (op ⦋0⦌)
    ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌)))) = _
  refine (congrArg ((nerveMap (AsSmall.down.op ⋙ V)).app (op ⦋0⦌))
    (nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) _)).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The simplicial object of `N(C)` given by `V` is a groupoid object exactly when every ordinary
face square `faceSquareFunctor V S T s h`, for `[n] = S ∪ S′` with `S ∩ S′ = {s}`, is a pullback
in `C`. -/
theorem isGroupoidObject_nerveSimplicialObject_iff (V : SimplicialObject C) :
    IsGroupoidObject (nerveSimplicialObject V) ↔
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
        ∀ h : S ∩ T = {s}, Nonempty (IsLimit (joinCone (faceSquareFunctor V S T s h))) := by
  rw [isGroupoidObject_iff_faceSquare]
  simp only [isLimitDiagram_faceSquareDiagram_nerveSimplicialObject_iff]

/-- The simplicial object of `N(C)` given by `V` is a group object exactly when `V([0])` is
terminal in `C` and every ordinary fan `V(S) ← V([n]) → V(S′)` (`faceFanFunctor`), for
`[n] = S ∪ S′` with `S ∩ S′ = {s}`, is a product in `C`. -/
theorem isGroupObject_nerveSimplicialObject_iff (V : SimplicialObject C) :
    IsGroupObject (nerveSimplicialObject V) ↔
      Nonempty (IsTerminal (V.obj (op ⦋0⦌))) ∧
        ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
          ∀ h : S ∩ T = {s}, Nonempty (IsLimit (joinCone (faceFanFunctor V S T s h))) := by
  rw [isGroupObject_iff_isProductDiagram, yonedaEquiv_degree_nerveSimplicialObject,
    isFinal_nerve_iff_nonempty_isTerminal]
  refine and_congr Iff.rfl (forall_congr' fun n ↦ forall_congr' fun S ↦ forall_congr' fun T ↦
    forall_congr' fun s ↦ forall_congr' fun _ ↦ forall_congr' fun h ↦ ?_)
  rw [IsProductDiagram, faceProductDiagram_nerveSimplicialObject]
  exact isLimitDiagram_nerveJoin_iff _

/-- Under `N(Fun(Δᵒᵖ, C)) ≅ Fun(N(Δ)ᵒᵖ, N(C))` (`ordinarySimplicialObjectNerveIso`), the vertex
named by an ordinary simplicial object `V` is the simplicial object `nerveSimplicialObject V`. -/
theorem simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso (V : SimplicialObject C) :
    simplicialObjectVertexEquiv (nerve C)
        ((ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm V)) =
      nerveSimplicialObject V := by
  have hy : SSet.yonedaEquiv.symm
      ((ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm V)) =
        SSet.yonedaEquiv.symm (nerveEquiv.symm V) ≫ (ordinarySimplicialObjectNerveIso C).hom :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  change CartesianMonoidalCategory.lift (𝟙 (simplexCategoryNerve.{u}).op)
      (SSet.stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry _ = _
  rw [hy, MonoidalClosed.uncurry_natural_left, uncurry_ordinarySimplicialObjectNerveIso]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change (nerveMap (ordinarySimplicialObjectEvaluation C)).app d
      ((nerveProdComparison _ _).app d
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app d x,
          (SSet.yonedaEquiv.symm (nerveEquiv.symm V)).app d
            ((stdSimplex.isTerminalObj₀.from (simplexCategoryNerve.{u}).op).app d x))) =
    (nerveMap (AsSmall.down.op ⋙ V)).app d ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app d x)
  refine (congrArg ((nerveMap (ordinarySimplicialObjectEvaluation C)).app d)
    (nerveProdComparison_app _ _ d _)).trans ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  exact (Category.id_comp _).symm

/-- **HTT Example 7.2.2.2, on vertices.** Under `N(Fun(Δᵒᵖ, C)) ≅ Fun(N(Δ)ᵒᵖ, N(C))`, the vertex
named by an ordinary simplicial object `V` lies in `Grp(N(C))` exactly when `V([0])` is terminal
and every fan `V(S) ← V([n]) → V(S′)` with `[n] = S ∪ S′`, `S ∩ S′ = {s}` is a product in `C`. -/
theorem mem_groupObjects_ordinarySimplicialObjectNerveIso_iff (V : SimplicialObject C) :
    (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm V) ∈
        (groupObjects (nerve C)).obj (op ⦋0⦌) ↔
      Nonempty (IsTerminal (V.obj (op ⦋0⦌))) ∧
        ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
          ∀ h : S ∩ T = {s}, Nonempty (IsLimit (joinCone (faceFanFunctor V S T s h))) := by
  rw [mem_groupObjects_obj_zero_iff, simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso,
    isGroupObject_nerveSimplicialObject_iff]

/-! ### `Grp(N(C))` as the nerve of a full subcategory of simplicial objects -/

/-- Ordinary simplicial objects `V` of `C` whose degree-zero term is terminal and whose face fans
`V(S) ← V([n]) → V(S′)` (for `[n] = S ∪ S′`, `S ∩ S′ = {s}`) are products. -/
@[expose] def IsOrdinaryGroupObject : ObjectProperty (SimplicialObject C) := fun V ↦
  Nonempty (IsTerminal (V.obj (op ⦋0⦌))) ∧
    ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
      ∀ h : S ∩ T = {s}, Nonempty (IsLimit (joinCone (faceFanFunctor V S T s h)))

/-- `nerveSimplicialObject V` is a group object of `N(C)` exactly when `V` satisfies
`IsOrdinaryGroupObject`. -/
theorem isGroupObject_nerveSimplicialObject_iff_isOrdinaryGroupObject (V : SimplicialObject C) :
    IsGroupObject (nerveSimplicialObject V) ↔ IsOrdinaryGroupObject V :=
  isGroupObject_nerveSimplicialObject_iff V

private theorem vertex_ordinarySimplicialObjectNerveIso {m : ℕ}
    (y : ComposableArrows (SimplicialObject C) m) (v : ⦋0⦌ ⟶ ⦋m⦌) :
    (simplicialObjectCategory (nerve C)).map v.op
        ((ordinarySimplicialObjectNerveIso C).hom.app (op ⦋m⦌) y) =
      (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (y.obj (v.toOrderHom 0))) := by
  have h := ConcreteCategory.congr_hom ((ordinarySimplicialObjectNerveIso C).hom.naturality v.op) y
  refine h.symm.trans ?_
  exact congrArg ((ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- An `m`-simplex of `N(Fun(Δᵒᵖ, C))`, a chain of ordinary simplicial objects, lies in
`Grp(N(C))` under `ordinarySimplicialObjectNerveIso` exactly when every simplicial object in the
chain satisfies `IsOrdinaryGroupObject`. -/
theorem ordinarySimplicialObjectNerveIso_app_mem_groupObjects_iff {m : ℕ}
    (y : ComposableArrows (SimplicialObject C) m) :
    (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋m⦌) y ∈
        (groupObjects (nerve C)).obj (op ⦋m⦌) ↔
      ∀ i, IsOrdinaryGroupObject (y.obj i) := by
  have hP (x : (simplicialObjectCategory (nerve C)) _⦋0⦌) :
      groupObjectProperty (nerve C) (SSet.HomotopyCategory.mk x) ↔
        x ∈ (groupObjects (nerve C)).obj (op ⦋0⦌) := by
    rw [groupObjects, mem_fullSubcategory_obj_zero]
  rw [groupObjects, mem_fullSubcategory_obj]
  constructor
  · intro hy i
    have := hy (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)
    rw [vertex_ordinarySimplicialObjectNerveIso, hP,
      mem_groupObjects_ordinarySimplicialObjectNerveIso_iff] at this
    exact this
  · intro hy v
    rw [vertex_ordinarySimplicialObjectNerveIso, hP,
      mem_groupObjects_ordinarySimplicialObjectNerveIso_iff]
    exact hy _

private theorem range_le_groupObjects :
    Subcomplex.range (nerveMap (IsOrdinaryGroupObject (C := C)).ι ≫
      (ordinarySimplicialObjectNerveIso C).hom) ≤ groupObjects (nerve C) := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  exact (ordinarySimplicialObjectNerveIso_app_mem_groupObjects_iff (x ⋙ ObjectProperty.ι _)).2
    fun i ↦ (x.obj i).property

/-- The map from the nerve of the full subcategory `IsOrdinaryGroupObject` of `Fun(Δᵒᵖ, C)` to
`Grp(N(C))`, the restriction of `ordinarySimplicialObjectNerveIso`. -/
def groupObjectsNerveHom :
    nerve (IsOrdinaryGroupObject (C := C)).FullSubcategory ⟶ (groupObjects (nerve C) : SSet.{u}) :=
  Subcomplex.lift _ range_le_groupObjects

/-- The restriction of `ordinarySimplicialObjectNerveIso` to `groupObjectsNerveHom`. -/
@[reassoc]
theorem groupObjectsNerveHom_ι :
    groupObjectsNerveHom (C := C) ≫ (groupObjects (nerve C)).ι =
      nerveMap (IsOrdinaryGroupObject (C := C)).ι ≫ (ordinarySimplicialObjectNerveIso C).hom := by
  unfold groupObjectsNerveHom
  exact Subcomplex.lift_ι _ _

private theorem lift_eq_of_eq {m : ℕ} {F G : ComposableArrows (SimplicialObject C) m}
    (h : F = G) (hF : ∀ i, IsOrdinaryGroupObject (F.obj i))
    (hG : ∀ i, IsOrdinaryGroupObject (G.obj i)) :
    IsOrdinaryGroupObject.lift F hF = IsOrdinaryGroupObject.lift G hG := by
  subst h
  rfl

instance : IsIso (groupObjectsNerveHom (C := C)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨⟨m⟩⟩
  have hb := (CategoryTheory.isIso_iff_bijective _).1
    (inferInstance : IsIso ((ordinarySimplicialObjectNerveIso C).hom.app (op ⦋m⦌)))
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro x x' hx
    have h1 := congrArg Subtype.val hx
    change (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋m⦌) (x ⋙ ObjectProperty.ι _) =
      (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋m⦌) (x' ⋙ ObjectProperty.ι _) at h1
    exact lift_eq_of_eq (hb.1 h1) (fun i ↦ (x.obj i).property) (fun i ↦ (x'.obj i).property)
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy⟩ := hb.2 w
    have hP : ∀ i, IsOrdinaryGroupObject (y.obj i) :=
      (ordinarySimplicialObjectNerveIso_app_mem_groupObjects_iff y).1 (hy ▸ hw)
    exact ⟨IsOrdinaryGroupObject.lift y hP, Subtype.ext hy⟩

/-- `Grp(N(C))` is isomorphic to the nerve of the full subcategory of `Fun(Δᵒᵖ, C)` on the
simplicial objects satisfying `IsOrdinaryGroupObject`. -/
def groupObjectsNerveIso :
    nerve (IsOrdinaryGroupObject (C := C)).FullSubcategory ≅ (groupObjects (nerve C) : SSet.{u}) :=
  asIso groupObjectsNerveHom

/-- The forward map of `groupObjectsNerveIso` is `groupObjectsNerveHom`. -/
theorem groupObjectsNerveIso_hom :
    (groupObjectsNerveIso (C := C)).hom = groupObjectsNerveHom := by
  unfold groupObjectsNerveIso
  rfl

end

end HigherToposTheory
