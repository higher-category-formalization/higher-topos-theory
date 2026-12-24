module

public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.AdjunctionCounits

import HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SliceProducts
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all LeanFormalizations.Quasicategories.RelativeMappingSpacePullbacks
import LeanFormalizations.Quasicategories.RelativeOvercategoryCommonBase
import LeanFormalizations.Quasicategories.RelativeOvercategoryPushouts

/-!
# Universal arrows

Let `g : C ⟶ D` be a functor of ∞-categories and `p` an object of `D`. An arrow `s : g w ⟶ p` is a
*universal arrow* from `g` to `p` if for every object `z` of `C` the map
`Map_C(z, w) ⟶ Map_D(g z, p)`, `f ↦ s ∘ g f`, is a homotopy equivalence. We also say that `w`
represents the functor `z ↦ Map_D(g z, p)`, with the universal element `s`.

## Main statements

* `isUniversalArrowTo_iff_isFinal`: `s` is universal if and only if the pair `(w, s)` is a final
  object of the ∞-category `arrowsInto g p = C ×_D D_{/p}` of pairs `(z, g z ⟶ p)`.
* `IsUniversalArrowTo.exists_trivialKanFibrations_span`: the equivalences are natural in `z`.
* `IsUniversalArrowTo.iff_isIso`, `IsUniversalArrowTo.iff_exists_isIso`: a universal arrow is unique
  up to an equivalence, which is unique up to homotopy (`IsUniversalArrowTo.homMk_eq`).
* `IsQuasicategoryLeftAdjoint.exists_isUniversalArrowTo`: if `h` is right adjoint to `g`, then the
  components `g (h p) ⟶ p` of the counit are universal arrows.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse
  exists_edge_of_homotopyCategory_hom leftJoinExtensions leftJoinExtensionsProjection
  leftJoinExtensionsPostcomp leftJoinExtensionsRestrictTo toKanHomotopyCategory
  rightMappingSpaceOverEdge rightMappingSpaceOverEdgeToSource rightMappingSpaceOverEdgeToTarget
  vertexFiberMap
  overcategoryConeDiagram
  rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

local notation "mapMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

local notation "Map" => LeanFormalizations.Quasicategories.rightMappingSpace

/-! ### Slices of slices -/

section Joins

open LeanFormalizations.Quasicategories (leftJoinExtensionsRestrict)

private abbrev J : SSet.{u} :=
  LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]

private theorem δ_one_joinStdIso_inv : stdSimplex.δ (1 : Fin 2) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ_zero_joinStdIso_inv : stdSimplex.δ (0 : Fin 2) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

/-- Postcomposition of cones, with a specified image diagram. -/
private def postcompTo {K X Y : SSet.{u}} {a : K ⟶ X} {b : K ⟶ Y} (f : X ⟶ Y) (h : a ≫ f = b) :
    leftJoinExtensions a ⟶ leftJoinExtensions b :=
  leftJoinExtensionsPostcomp a f ≫ eqToHom (congrArg leftJoinExtensions h)

private theorem postcompTo_comp {K X Y Z : SSet.{u}} {a : K ⟶ X} {b : K ⟶ Y} {c : K ⟶ Z}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : a ≫ f = b) (h' : b ≫ g = c) :
    postcompTo f h ≫ postcompTo g h' = postcompTo (f ≫ g) (by rw [← Category.assoc, h, h']) := by
  subst h h'
  simp only [postcompTo, eqToHom_refl, Category.comp_id]
  rfl

private theorem postcompTo_projection {K X Y : SSet.{u}} {a : K ⟶ X} {b : K ⟶ Y} (f : X ⟶ Y)
    (h : a ≫ f = b) : postcompTo f h ≫ leftJoinExtensionsProjection b =
      leftJoinExtensionsProjection a ≫ f := by
  subst h
  simp only [postcompTo, eqToHom_refl, Category.comp_id]
  exact LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_projection a f

/-- An arrow `s` of `D`, as an object of the slice over its target, gives a map from the slice
over this object to the slice over `s`. The two restrictions of this map are the projection of the
slice and the image under the projection. -/
private theorem exists_sliceOverEdge {a b : D _⦋0⦌} (s : Edge a b) :
    ∃ Ψ : leftJoinExtensions (SSet.const (sharedOvercategoryVertex s) : (Δ[0] : SSet.{u}) ⟶ _) ⟶
        leftJoinExtensions (SSet.yonedaEquiv.symm s.edge), IsIso Ψ ∧
      Ψ ≫ leftJoinExtensionsRestrictTo (stdSimplex.δ (0 : Fin 2))
          (s.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero b)) =
        leftJoinExtensionsProjection _ ∧
      Ψ ≫ leftJoinExtensionsRestrictTo (stdSimplex.δ (1 : Fin 2))
          (s.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero a)) =
        postcompTo (leftJoinExtensionsProjection _)
          (by rw [SSet.const_comp, sharedOvercategoryVertex_projection]) := by
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const b
  let v := sharedOvercategoryVertex s
  have h : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
      overcategoryConeDiagram p v = SSet.yonedaEquiv.symm s.edge := by
    rw [overcategoryConeDiagram_sharedOvercategoryVertex, Iso.inv_hom_id_assoc]
  refine ⟨(iteratedOvercategoryIsoLocal p v).hom ≫ leftJoinExtensionsRestrictTo _ h, ?_, ?_, ?_⟩
  · have := LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv
      (overcategoryConeDiagram p v)
    rw [leftJoinExtensionsRestrictTo]
    infer_instance
  · rw [Category.assoc, LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_comp]
    refine Eq.trans ?_ (iteratedOvercategoryIsoLocal_hom_inr p v)
    simp only [δ_zero_joinStdIso_inv]
    rfl
  · rw [Category.assoc, LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_comp,
      postcompTo, ← iteratedOvercategoryIsoLocal_hom_inl p v]
    simp only [δ_one_joinStdIso_inv, Category.assoc, eqToHom_trans]
    rfl

end Joins

/-! ### Arrows from a functor into an object -/

/-- For a functor `g : C ⟶ D` and an object `p` of `D`, the ∞-category of pairs of an object `z`
of `C` and an arrow `g z ⟶ p`. It is a right fibration over `C`, which classifies the functor
`z ↦ Map_D(g z, p)`. -/
abbrev arrowsInto (g : C ⟶ D) (p : D _⦋0⦌) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) g

/-- The projection of a pair `(z, g z ⟶ p)` to `z`. -/
abbrev arrowsIntoProjection (g : C ⟶ D) (p : D _⦋0⦌) : arrowsInto g p ⟶ C :=
  pullback.snd _ _

/-- The projection from pairs `(z, g z ⟶ p)` to `C` is a right fibration. -/
theorem rightFibrations_arrowsIntoProjection [D.Quasicategory] (g : C ⟶ D) (p : D _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightFibrations (arrowsIntoProjection g p) :=
  MorphismProperty.pullback_snd _ _
    (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)

private theorem quasicategory_of_isRightFibration {E B : SSet.{u}} [B.Quasicategory] {p : E ⟶ B}
    (hp : IsRightFibration p) : E.Quasicategory := by
  let : InnerFibration p := ⟨by
    rintro _ _ _ @⟨n, i, hi, _⟩
    exact hp (n + 1) i hi⟩
  exact SSet.quasicategory_of_innerFibration p

/-- The pairs `(z, g z ⟶ p)` form an ∞-category. -/
theorem quasicategory_arrowsInto [C.Quasicategory] [D.Quasicategory] (g : C ⟶ D) (p : D _⦋0⦌) :
    (arrowsInto g p).Quasicategory := by
  have h := (isRightFibration_iff_rightFibrations _).2 (rightFibrations_arrowsIntoProjection g p)
  exact quasicategory_of_isRightFibration h

private theorem sharedVertex_projection {c d : D _⦋0⦌} (f : Edge c d) :
    (leftJoinExtensionsProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌)
      (sharedOvercategoryVertex f) = c :=
  sharedOvercategoryVertex_projection f

/-- The object of `arrowsInto g p` given by an arrow `s : g w ⟶ p`. -/
def arrowsIntoVertex (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌} (s : Edge (g.app (op ⦋0⦌) w) p) :
    (arrowsInto g p) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const (sharedOvercategoryVertex s)) (SSet.const w)
    (by rw [SSet.const_comp, SSet.const_comp, sharedVertex_projection]))

/-- The object `(w, s)`, as a map from the point to the fibre product. -/
theorem const_arrowsIntoVertex (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌}
    (s : Edge (g.app (op ⦋0⦌) w) p) :
    (SSet.const (arrowsIntoVertex g s) : (Δ[0] : SSet.{u}) ⟶ _) =
      pullback.lift (SSet.const (sharedOvercategoryVertex s)) (SSet.const w)
        (by rw [SSet.const_comp, SSet.const_comp, sharedVertex_projection]) := by
  rw [← SSet.yonedaEquiv_symm_zero, arrowsIntoVertex, Equiv.symm_apply_apply]

private theorem const_injective {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = SSet.const y) : x = y := by
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

/-- The arrow of the pair `(w, s)` is `s`. -/
@[simp]
theorem arrowsIntoVertex_fst (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌}
    (s : Edge (g.app (op ⦋0⦌) w) p) :
    (pullback.fst (leftJoinExtensionsProjection (SSet.const p)) g).app (op ⦋0⦌)
      (arrowsIntoVertex g s) = sharedOvercategoryVertex s := by
  apply const_injective
  rw [← SSet.const_comp, const_arrowsIntoVertex, pullback.lift_fst]

/-- The object of the pair `(w, s)` is `w`. -/
@[simp]
theorem arrowsIntoVertex_projection (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌}
    (s : Edge (g.app (op ⦋0⦌) w) p) :
    (arrowsIntoProjection g p).app (op ⦋0⦌) (arrowsIntoVertex g s) = w := by
  apply const_injective
  rw [← SSet.const_comp, const_arrowsIntoVertex, pullback.lift_snd]

/-! ### The comparison map of an arrow -/

/-- For an arrow `s : g w ⟶ p`, the map `Map_C(z, w) ⟶ Map_D(g z, p)` which sends `f` to the
composite of `g f` and `s`. -/
@[expose] def universalArrowComparison [D.Quasicategory] (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌}
    (s : Edge (g.app (op ⦋0⦌) w) p) (z : C _⦋0⦌) : Map z w ⟶ Map (g.app (op ⦋0⦌) z) p :=
  mapMap g z w ≫ edgePostcompose (g.app (op ⦋0⦌) z) s

/-- An arrow `s : g w ⟶ p` is universal if for every `z` the map
`Map_C(z, w) ⟶ Map_D(g z, p)`, `f ↦ s ∘ g f`, is a homotopy equivalence. -/
@[expose] def IsUniversalArrowTo [D.Quasicategory] (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌}
    (s : Edge (g.app (op ⦋0⦌) w) p) : Prop :=
  ∀ z, HasSimplicialHomotopyInverse (universalArrowComparison g s z)

section Criterion

variable [C.Quasicategory] [D.Quasicategory] (g : C ⟶ D) {p : D _⦋0⦌} {w : C _⦋0⦌}
  (s : Edge (g.app (op ⦋0⦌) w) p) (z : C _⦋0⦌)

/-- The slice of `arrowsInto g p` over the vertex of `s`, restricted to the fibre over `z`. -/
private abbrev sliceFiber : SSet.{u} :=
  pullback (leftJoinExtensionsProjection
    (SSet.const (arrowsIntoVertex g s) : (Δ[0] : SSet.{u}) ⟶ _) ≫ arrowsIntoProjection g p)
    (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)

private def sliceFiberToBase : sliceFiber g s z ⟶ Map z w :=
  pullback.lift (pullback.fst _ _ ≫ postcompTo (arrowsIntoProjection g p)
      (by rw [SSet.const_comp, arrowsIntoVertex_projection])) (pullback.snd _ _) (by
    rw [Category.assoc, postcompTo_projection, pullback.condition])

/-- The fibre of `arrowsInto g p` over `z` is the mapping space `Map_D(g z, p)`. -/
def arrowsIntoFiberToMap (p : D _⦋0⦌) :
    pullback (arrowsIntoProjection g p) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      Map (g.app (op ⦋0⦌) z) p :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, SSet.const_comp])

omit [C.Quasicategory] [D.Quasicategory] in
/-- The comparison `arrowsIntoFiberToMap` is an isomorphism. -/
theorem isIso_arrowsIntoFiberToMap (p : D _⦋0⦌) : IsIso (arrowsIntoFiberToMap g z p) := by
  have h := (IsPullback.of_hasPullback (arrowsIntoProjection g p)
    (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).paste_horiz
      (IsPullback.of_hasPullback (leftJoinExtensionsProjection (SSet.const p)) g)
  rw [SSet.const_comp] at h
  have e : arrowsIntoFiberToMap g z p = h.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [h.isoPullback_hom_fst]; exact pullback.lift_fst _ _ _
    · rw [h.isoPullback_hom_snd]; exact pullback.lift_snd _ _ _
  rw [e]
  exact Iso.isIso_hom h.isoPullback

omit [C.Quasicategory] [D.Quasicategory] in
private theorem sliceFiberMap_comp_fst :
    (rightFibrationSliceFiberMap (arrowsIntoProjection g p) (arrowsIntoVertex g s) z ≫
        arrowsIntoFiberToMap g z p) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ leftJoinExtensionsProjection _ ≫ pullback.fst _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)

omit [C.Quasicategory] [D.Quasicategory] in
private theorem sliceFiberToBase_comp_fst :
    (sliceFiberToBase g s z ≫ mapMap g z w) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ postcompTo (b := SSet.const (g.app (op ⦋0⦌) w))
        (arrowsIntoProjection g p ≫ g)
        (by rw [SSet.const_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
          arrowsIntoVertex_projection]) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (LeanFormalizations.Quasicategories.mappingProjection_postcomp g z w).symm).trans ?_)
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (postcompTo_comp _ _ _ (SSet.const_comp (X := Δ[0]) w g))

omit [C.Quasicategory] in
private theorem rlp_sliceFiberToBase :
    (monomorphisms SSet.{u}).rlp (sliceFiberToBase g s z) := by
  have h := rlp_rightFibrationSlicePostcompFiberMap (arrowsIntoProjection g p)
    (rightFibrations_arrowsIntoProjection g p) (arrowsIntoVertex g s) z
  have hw : (SSet.const (arrowsIntoVertex g s) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      arrowsIntoProjection g p = SSet.const w := by
    rw [SSet.const_comp, arrowsIntoVertex_projection]
  have key : ∀ {b : (Δ[0] : SSet.{u}) ⟶ C} (hb : (SSet.const (arrowsIntoVertex g s) :
      (Δ[0] : SSet.{u}) ⟶ _) ≫ arrowsIntoProjection g p = b),
      (monomorphisms SSet.{u}).rlp (pullback.lift
        (f := leftJoinExtensionsProjection b) (g := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C))
        (pullback.fst (leftJoinExtensionsProjection
          (SSet.const (arrowsIntoVertex g s) : (Δ[0] : SSet.{u}) ⟶ _) ≫ arrowsIntoProjection g p)
          (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ≫ postcompTo (arrowsIntoProjection g p) hb)
        (pullback.snd _ _) (by
          rw [Category.assoc, postcompTo_projection, pullback.condition])) := by
    intro b hb
    subst hb
    convert h using 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst, rightFibrationSlicePostcompFiberMap, vertexFiberMap,
        pullback.lift_fst, postcompTo, eqToHom_refl,
        Category.comp_id]
    · rw [pullback.lift_snd, rightFibrationSlicePostcompFiberMap, vertexFiberMap,
        pullback.lift_snd]
  exact key hw

private theorem toKan_source_comp_postcompose {a b : D _⦋0⦌} (x : D _⦋0⦌) (e : Edge a b) :
    toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource
        x e) ≫ toKanHomotopyCategory.map (edgePostcompose x e) =
      toKanHomotopyCategory.map
        (rightMappingSpaceOverEdgeToTarget x e) :=
  map_source_comp_postcompose x e

omit [C.Quasicategory] in
/-- In the homotopy category of spaces the comparison map of `s` is the inverse of the trivial
fibration `sliceFiberToBase` followed by the restriction to the fibre. -/
private theorem toKan_sliceFiberToBase_comp :
    toKanHomotopyCategory.map (sliceFiberToBase g s z) ≫
        toKanHomotopyCategory.map (universalArrowComparison g s z) =
      toKanHomotopyCategory.map
          (rightFibrationSliceFiberMap (arrowsIntoProjection g p) (arrowsIntoVertex g s) z) ≫
        toKanHomotopyCategory.map (arrowsIntoFiberToMap g z p) := by
  obtain ⟨Ψ, -, h₀, h₁⟩ := exists_sliceOverEdge s
  let F : arrowsInto g p ⟶ leftJoinExtensions (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D) :=
    pullback.fst _ _
  have hv : (SSet.const (arrowsIntoVertex g s) : (Δ[0] : SSet.{u}) ⟶ _) ≫ F =
      SSet.const (sharedOvercategoryVertex s) := by
    rw [SSet.const_comp, arrowsIntoVertex_fst]
  have hΨ : Ψ ≫ leftJoinExtensionsProjection (SSet.yonedaEquiv.symm s.edge) =
      leftJoinExtensionsProjection _ ≫ leftJoinExtensionsProjection _ := by
    rw [← h₀, Category.assoc,
      LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_projection]
  let γ : sliceFiber g s z ⟶ rightMappingSpaceOverEdge (g.app (op ⦋0⦌) z) s :=
    pullback.lift (pullback.fst _ _ ≫ postcompTo F hv ≫ Ψ) (pullback.snd _ _) (by
      simp only [Category.assoc]
      rw [hΨ, ← Category.assoc (postcompTo F hv), postcompTo_projection, Category.assoc,
        pullback.condition, ← Category.assoc (leftJoinExtensionsProjection _),
        ← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp])
  have hγ₀ : γ ≫ rightMappingSpaceOverEdgeToTarget _ s =
      rightFibrationSliceFiberMap (arrowsIntoProjection g p) (arrowsIntoVertex g s) z ≫
        arrowsIntoFiberToMap g z p := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    dsimp only [rightMappingSpaceOverEdge, LeanFormalizations.Quasicategories.rightMappingSpace]
    apply pullback.hom_ext
    · rw [Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst,
        ← Category.assoc, pullback.lift_fst]
      simp only [Category.assoc]
      rw [h₀, postcompTo_projection]
      exact (sliceFiberMap_comp_fst g s z).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hγ₁ : γ ≫ rightMappingSpaceOverEdgeToSource _ s =
      sliceFiberToBase g s z ≫ mapMap g z w := by
    rw [rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo]
    dsimp only [rightMappingSpaceOverEdge, LeanFormalizations.Quasicategories.rightMappingSpace]
    apply pullback.hom_ext
    · rw [Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst,
        ← Category.assoc, pullback.lift_fst]
      simp only [Category.assoc]
      rw [h₁, postcompTo_comp]
      refine Eq.trans ?_ (sliceFiberToBase_comp_fst g s z).symm
      have hc : F ≫ leftJoinExtensionsProjection _ = arrowsIntoProjection g p ≫ g :=
        pullback.condition
      simp only [hc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have e₀ := congrArg toKanHomotopyCategory.map hγ₀
  have e₁ := congrArg toKanHomotopyCategory.map hγ₁
  rw [Functor.map_comp, Functor.map_comp] at e₀ e₁
  rw [← e₀, ← toKan_source_comp_postcompose, ← Category.assoc, e₁, universalArrowComparison,
    Functor.map_comp, Category.assoc]

/-- **Universal arrows are final objects.** An arrow `s : g w ⟶ p` is universal if and only if the
pair `(w, s)` is a final object of the ∞-category of pairs `(z, g z ⟶ p)`. -/
theorem isUniversalArrowTo_iff_isFinal :
    IsUniversalArrowTo g s ↔ IsFinal (arrowsInto g p) (arrowsIntoVertex g s) := by
  have := quasicategory_arrowsInto g p
  have hq := rightFibrations_arrowsIntoProjection g p
  rw [isFinal_iff_rlp_rightFibrationSliceFiberMap (arrowsIntoProjection g p)]
  refine forall_congr' fun z ↦ ?_
  let r := rightFibrationSliceFiberMap (arrowsIntoProjection g p) (arrowsIntoVertex g s) z
  have : (Map z w).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z w
  have : (Map (g.app (op ⦋0⦌) z) p).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hK : (pullback (arrowsIntoProjection g p) (SSet.const z : Δ[0] ⟶ C)).KanComplex :=
    (rightFibrationFiberToKan _ hq z).isKan
  have i₁ : IsIso (toKanHomotopyCategory.map (sliceFiberToBase g s z)) :=
    isIso_map_of_rlp_monomorphisms _ (rlp_sliceFiberToBase g s z)
  have i₂ := isIso_arrowsIntoFiberToMap g z p
  have hr : LeanFormalizations.Quasicategories.rightFibrations r :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (isPullback_vertexFiberMap _ _ _ rfl (SSet.const z))
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  have hKs : (sliceFiber g s z).KanComplex := by
    have : Fibration r := fibration_of_isRightFibration_of_kanComplex _
      ((isRightFibration_iff_rightFibrations _).2 hr)
    exact isFibrant_of_fibration r
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
  have h₁ : IsIso (toKanHomotopyCategory.map (universalArrowComparison g s z)) ↔
      IsIso (toKanHomotopyCategory.map r) := by
    rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (sliceFiberToBase g s z)),
      toKan_sliceFiberToBase_comp, isIso_comp_right_iff]
  rw [h₁]
  constructor
  · intro h
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _ hr
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1 h)
  · exact isIso_map_of_rlp_monomorphisms _

end Criterion

/-! ### Morphisms of pairs -/

section Morphisms

variable (g : C ⟶ D) {p : D _⦋0⦌} {w z : C _⦋0⦌}

private theorem sharedVertex_eq {c d : D _⦋0⦌} (f : Edge c d) :
    (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).hom.app (op ⦋0⦌)
      (overcategoryVertex f) = sharedOvercategoryVertex f :=
  ConcreteCategory.congr_hom (congr_app
    (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).inv_hom_id (op ⦋0⦌)) _

private theorem sharedVertex_eq_inv {c d : D _⦋0⦌} (f : Edge c d) :
    (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).inv.app (op ⦋0⦌)
      (sharedOvercategoryVertex f) = overcategoryVertex f := rfl

private theorem exists_pullback_simplex {X Y Z : SSet.{u}} (a : X ⟶ Z) (b : Y ⟶ Z) {n : ℕ}
    (x : X _⦋n⦌) (y : Y _⦋n⦌) (h : a.app _ x = b.app _ y) :
    ∃ v : (pullback a b) _⦋n⦌,
      (pullback.fst a b).app _ v = x ∧ (pullback.snd a b).app _ v = y := by
  have hc : SSet.yonedaEquiv.symm x ≫ a = SSet.yonedaEquiv.symm y ≫ b := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hc), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

private theorem pullback_condition_app {X Y Z : SSet.{u}} (a : X ⟶ Z) (b : Y ⟶ Z) {n : ℕ}
    (v : (pullback a b) _⦋n⦌) :
    a.app _ ((pullback.fst a b).app _ v) = b.app _ ((pullback.snd a b).app _ v) :=
  ConcreteCategory.congr_hom (congr_app (pullback.condition (f := a) (g := b)) (op ⦋n⦌)) v

private theorem pullback_simplex_ext {X Y Z : SSet.{u}} (a : X ⟶ Z) (b : Y ⟶ Z) {n : ℕ}
    {v v' : (pullback a b) _⦋n⦌} (h₁ : (pullback.fst a b).app _ v = (pullback.fst a b).app _ v')
    (h₂ : (pullback.snd a b).app _ v = (pullback.snd a b).app _ v') : v = v' := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- Every object of `arrowsInto g p` is given by an object `w` of `C` and an arrow `g w ⟶ p`. -/
theorem exists_arrowsIntoVertex_eq (x : (arrowsInto g p) _⦋0⦌) :
    ∃ (w : C _⦋0⦌) (s : Edge (g.app (op ⦋0⦌) w) p), arrowsIntoVertex g s = x := by
  let i := simplicialOvercategoryIsoShared (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)
  let v := (pullback.fst (leftJoinExtensionsProjection (SSet.const p : Δ[0] ⟶ D)) g).app _ x
  let w := (arrowsIntoProjection g p).app _ x
  have hv : i.hom.app _ (i.inv.app _ v) = v :=
    ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋0⦌)) v
  have hw : (simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)).app _
      (i.inv.app _ v) = g.app _ w := by
    rw [← simplicialOvercategoryIsoShared_projection, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    exact (congrArg _ hv).trans (pullback_condition_app _ _ x)
  refine ⟨w, (overVertexEdgeStruct p (i.inv.app _ v)).ofEq hw rfl, ?_⟩
  apply pullback_simplex_ext
  · rw [arrowsIntoVertex_fst, ← sharedVertex_eq, overcategoryVertex_ofEq,
      overcategoryVertex_overVertexEdgeStruct]
    exact hv
  · exact arrowsIntoVertex_projection g _

variable [D.Quasicategory] {s : Edge (g.app (op ⦋0⦌) w) p} {t : Edge (g.app (op ⦋0⦌) z) p}

/-- An arrow `a : z ⟶ w` such that `t` is the composite of `g a` and `s` is a morphism of pairs
from `(z, t)` to `(w, s)`. -/
theorem exists_edge_arrowsIntoVertex (a : Edge z w) (h : homMk (a.map g) ≫ homMk s = homMk t) :
    ∃ e : Edge (arrowsIntoVertex g t) (arrowsIntoVertex g s),
      (e.map (arrowsIntoProjection g p)).edge = a.edge := by
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq h
  obtain ⟨b, hb⟩ := exists_edge_overcategoryVertex_of_compStruct c
  let i := simplicialOvercategoryIsoShared (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)
  let b' := (b.map i.hom).ofEq (sharedVertex_eq t) (sharedVertex_eq s)
  obtain ⟨v, h₁, h₂⟩ := exists_pullback_simplex
    (leftJoinExtensionsProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) g b'.edge a.edge (by
      change (leftJoinExtensionsProjection _).app _ (i.hom.app _ b.edge) = (a.map g).edge
      rw [← hb, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        simplicialOvercategoryIsoShared_projection]
      rfl)
  refine ⟨Edge.mk v ?_ ?_, h₂⟩
  · apply pullback_simplex_ext
    · rw [arrowsIntoVertex_fst, SSet.δ_naturality_apply, h₁, b'.src_eq]
    · rw [arrowsIntoVertex_projection, SSet.δ_naturality_apply, h₂, a.src_eq]
  · apply pullback_simplex_ext
    · rw [arrowsIntoVertex_fst, SSet.δ_naturality_apply, h₁, b'.tgt_eq]
    · rw [arrowsIntoVertex_projection, SSet.δ_naturality_apply, h₂, a.tgt_eq]

/-- Under a morphism of pairs from `(z, t)` to `(w, s)` lies an arrow `a : z ⟶ w` such that `t` is
the composite of `g a` and `s`. -/
theorem exists_edge_of_edge_arrowsIntoVertex
    (e : Edge (arrowsIntoVertex g t) (arrowsIntoVertex g s)) :
    ∃ a : Edge z w, (e.map (arrowsIntoProjection g p)).edge = a.edge ∧
      homMk (a.map g) ≫ homMk s = homMk t := by
  let i := simplicialOvercategoryIsoShared (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)
  let F := pullback.fst (leftJoinExtensionsProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) g
  let a : Edge z w := (e.map (arrowsIntoProjection g p)).ofEq (arrowsIntoVertex_projection g t)
    (arrowsIntoVertex_projection g s)
  let b : Edge (overcategoryVertex t) (overcategoryVertex s) :=
    ((e.map F).map i.inv).ofEq (by rw [arrowsIntoVertex_fst]; rfl)
      (by rw [arrowsIntoVertex_fst]; rfl)
  refine ⟨a, rfl, ?_⟩
  rw [← sliceSourceHom_comp_homMk (homMk b), sliceSourceHom_homMk (e' := a.map g)]
  change (simplicialOvercategoryProjection _).app _ (i.inv.app _ (F.app _ e.edge)) =
    g.app _ ((arrowsIntoProjection g p).app _ e.edge)
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  exact pullback_condition_app _ _ e.edge

end Morphisms

/-! ### Uniqueness of universal arrows -/

section Universal

variable [C.Quasicategory] [D.Quasicategory] {g : C ⟶ D} {p : D _⦋0⦌} {w z : C _⦋0⦌}
  {s : Edge (g.app (op ⦋0⦌) w) p}

private theorem nonempty_isTerminal_of_isFinal {X : SSet.{u}} [X.Quasicategory] {t : X _⦋0⦌}
    (h : IsFinal X t) : Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 h)).isTerminal_homotopyCategory

/-- For a universal arrow `s : g w ⟶ p` the comparison maps `Map_C(z, w) ⟶ Map_D(g z, p)` are
natural in `z`: the right fibration of arrows into `w` and the right fibration of pairs
`(z, g z ⟶ p)` are equivalent over `C`, by a span of trivial fibrations which induces the comparison
map of `s` on the fibre over every `z`. -/
theorem IsUniversalArrowTo.exists_trivialKanFibrations_span (hs : IsUniversalArrowTo g s) :
    ∃ (T : SSet.{u}) (a : T ⟶ leftJoinExtensions (SSet.const w : (Δ[0] : SSet.{u}) ⟶ C))
      (b : T ⟶ arrowsInto g p)
      (h : a ≫ leftJoinExtensionsProjection _ = b ≫ arrowsIntoProjection g p),
      trivialKanFibrations a ∧ trivialKanFibrations b ∧ ∀ z : C _⦋0⦌,
        toKanHomotopyCategory.map (vertexFiberMap _ _ a h (SSet.const z)) ≫
            toKanHomotopyCategory.map (universalArrowComparison g s z) =
          toKanHomotopyCategory.map (vertexFiberMap _ _ b rfl (SSet.const z)) ≫
            toKanHomotopyCategory.map (arrowsIntoFiberToMap g z p) := by
  have := quasicategory_arrowsInto g p
  have hw : (SSet.const (arrowsIntoVertex g s) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      arrowsIntoProjection g p = SSet.const w := by
    rw [SSet.const_comp, arrowsIntoVertex_projection]
  refine ⟨_, postcompTo (arrowsIntoProjection g p) hw, leftJoinExtensionsProjection _,
    postcompTo_projection _ _, ?_, ?_, toKan_sliceFiberToBase_comp g s⟩
  · rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
        (rightFibrations_arrowsIntoProjection g p) _) (rlp_of_isIso (monomorphisms _) _)
  · rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection _).1
      ((isUniversalArrowTo_iff_isFinal g s).1 hs)

private theorem exists_edge_comp {X : SSet.{u}} [X.Quasicategory] {x y v : X _⦋0⦌} (e : Edge x y)
    (f : Edge y v) : ∃ k : Edge x v, homMk k = homMk e ≫ homMk f ∧ ∀ {Y : SSet.{u}} (g : X ⟶ Y),
      homMk (k.map g) = homMk (e.map g) ≫ homMk (f.map g) := by
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk f)
  exact ⟨k, hk, fun g ↦ (congrArg (mapHomotopyCategory g).map hk).trans (Functor.map_comp _ _ _)⟩

private theorem homMk_id_map {X Y : SSet.{u}} (g : X ⟶ Y) (x : X _⦋0⦌) :
    homMk ((Edge.id x).map g) = 𝟙 (HomotopyCategory.mk _) := by
  rw [Edge.map_id, HomotopyCategory.homMk_id]

/-- Every arrow `t : g z ⟶ p` factors through a universal arrow `s : g w ⟶ p`. -/
theorem IsUniversalArrowTo.exists_edge (hs : IsUniversalArrowTo g s)
    (t : Edge (g.app (op ⦋0⦌) z) p) :
    ∃ a : Edge z w, homMk (a.map g) ≫ homMk s = homMk t := by
  obtain ⟨e, h₁, h₀⟩ := ((isUniversalArrowTo_iff_isFinal g s).1 hs).exists_hom
    (arrowsIntoVertex g t)
  obtain ⟨a, -, ha⟩ := exists_edge_of_edge_arrowsIntoVertex g (Edge.mk e h₁ h₀)
  exact ⟨a, ha⟩

/-- The factorization of an arrow through a universal arrow is unique up to homotopy. -/
theorem IsUniversalArrowTo.homMk_eq (hs : IsUniversalArrowTo g s) {a b : Edge z w}
    (h : homMk (a.map g) ≫ homMk s = homMk (b.map g) ≫ homMk s) : homMk a = homMk b := by
  have := quasicategory_arrowsInto g p
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom (homMk (b.map g) ≫ homMk s)
  obtain ⟨e, he⟩ := exists_edge_arrowsIntoVertex g a (h.trans ht.symm)
  obtain ⟨f, hf⟩ := exists_edge_arrowsIntoVertex g b ht.symm
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal ((isUniversalArrowTo_iff_isFinal g s).1 hs)
  have key : ∀ {x x' y y' : C _⦋0⦌} (hx : x = x') (hy : y = y') {e f : Edge x y} {a b : Edge x' y'},
      e.edge = a.edge → f.edge = b.edge → homMk e = homMk f → homMk a = homMk b := by
    rintro x _ y _ rfl rfl e f a b h₁ h₂ h
    rwa [← Edge.ext h₁, ← Edge.ext h₂]
  exact key (arrowsIntoVertex_projection g t) (arrowsIntoVertex_projection g s) he hf
    (congrArg (mapHomotopyCategory (arrowsIntoProjection g p)).map
      (T.hom_ext (homMk e) (homMk f)))

/-- **Characterization of universal arrows.** Let `s : g w ⟶ p` be a universal arrow, and let
`t : g z ⟶ p` be the composite of `g a` and `s`, for `a : z ⟶ w`. Then `t` is universal if and only
if `a` is an equivalence. -/
theorem IsUniversalArrowTo.iff_isIso (hs : IsUniversalArrowTo g s) {t : Edge (g.app (op ⦋0⦌) z) p}
    {a : Edge z w} (ha : homMk (a.map g) ≫ homMk s = homMk t) :
    IsUniversalArrowTo g t ↔ IsIso (homMk a) := by
  constructor
  · intro ht
    obtain ⟨b, hb⟩ := ht.exists_edge s
    obtain ⟨c, hc, hcg⟩ := exists_edge_comp a b
    obtain ⟨d, hd, hdg⟩ := exists_edge_comp b a
    refine ⟨homMk b, ?_, ?_⟩
    · rw [← hc, ← HomotopyCategory.homMk_id]
      apply ht.homMk_eq
      rw [hcg, Category.assoc, hb, ha, homMk_id_map, Category.id_comp]
    · rw [← hd, ← HomotopyCategory.homMk_id]
      apply hs.homMk_eq
      rw [hdg, Category.assoc, ha, hb, homMk_id_map, Category.id_comp]
  · intro hi
    have := quasicategory_arrowsInto g p
    obtain ⟨e, he⟩ := exists_edge_arrowsIntoVertex g a ha
    have hiso : IsIso (homMk (e.map (arrowsIntoProjection g p))) := by
      have key : ∀ {x x' y y' : C _⦋0⦌} (hx : x' = x) (hy : y' = y) {e : Edge x y} {a : Edge x' y'},
          e.edge = a.edge → IsIso (homMk a) → IsIso (homMk e) := by
        rintro x _ y _ rfl rfl e a h h'
        rwa [Edge.ext h]
      exact key (arrowsIntoVertex_projection g t).symm (arrowsIntoVertex_projection g s).symm he hi
    have := isIso_homMk_of_isRightFibration (arrowsIntoProjection g p)
      ((isRightFibration_iff_rightFibrations _).2 (rightFibrations_arrowsIntoProjection g p)) e hiso
    exact (isUniversalArrowTo_iff_isFinal g t).2 (isFinal_of_nonempty_iso
      ((isUniversalArrowTo_iff_isFinal g s).1 hs) ⟨(asIso (homMk e)).symm⟩)

/-- Two objects with universal arrows to `p` are equivalent, by an equivalence which is compatible
with the universal arrows. -/
theorem IsUniversalArrowTo.exists_isIso (hs : IsUniversalArrowTo g s)
    {t : Edge (g.app (op ⦋0⦌) z) p} (ht : IsUniversalArrowTo g t) :
    ∃ a : Edge z w, IsIso (homMk a) ∧ homMk (a.map g) ≫ homMk s = homMk t := by
  obtain ⟨a, ha⟩ := hs.exists_edge t
  exact ⟨a, (hs.iff_isIso ha).1 ht, ha⟩

/-- **Characterization of universal arrows.** If `s : g w ⟶ p` is a universal arrow, then the
universal arrows `t : g z ⟶ p` are the composites of `g a` and `s` for the equivalences
`a : z ⟶ w`. -/
theorem IsUniversalArrowTo.iff_exists_isIso (hs : IsUniversalArrowTo g s)
    (t : Edge (g.app (op ⦋0⦌) z) p) :
    IsUniversalArrowTo g t ↔ ∃ a : Edge z w,
      IsIso (homMk a) ∧ homMk (a.map g) ≫ homMk s = homMk t :=
  ⟨hs.exists_isIso, fun ⟨_, ha, h⟩ ↦ (hs.iff_isIso h).2 ha⟩

end Universal

/-! ### The counit of an adjunction is universal -/

section Adjunction

open SliceClassification (homEdge)

variable {g : C ⟶ D} {h : D ⟶ C}

/-- If `h` is right adjoint to `g`, then there is a natural transformation `ε : g h ⟶ id` whose
component `g (h p) ⟶ p` at every object `p` is a universal arrow. So composition with this component
is an equivalence `Map_C(z, h p) ⟶ Map_D(g z, p)`. -/
theorem IsQuasicategoryLeftAdjoint.exists_isUniversalArrowTo [C.Quasicategory] [D.Quasicategory]
    (hAdj : IsQuasicategoryLeftAdjoint g h) :
    ∃ ε : SSet.Homotopy (h ≫ g) (𝟙 D),
      ∀ p : D _⦋0⦌, IsUniversalArrowTo (w := h.app (op ⦋0⦌) p) g (homEdge ε p) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation g h).1 hAdj
  obtain ⟨ε, -, hε⟩ := SliceClassification.exists_counit η hη
  refine ⟨ε, fun p ↦ ?_⟩
  have hrep : IsRepresentableRightFibration
      (leftJoinExtensionsProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) :=
    ⟨(isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _),
      _, LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity p⟩
  obtain ⟨-, x, hx⟩ :=
    IntervalCorrespondence.preservesRepresentableRightFibrations_of_leftAdjoint hAdj
      (IsPullback.of_hasPullback _ g) hrep
  obtain ⟨w, s, rfl⟩ := exists_arrowsIntoVertex_eq g x
  have hs : IsUniversalArrowTo g s := (isUniversalArrowTo_iff_isFinal g s).2 hx
  let c : Edge (g.app (op ⦋0⦌) (h.app (op ⦋0⦌) p)) p := homEdge ε p
  obtain ⟨b, hb⟩ := hs.exists_edge c
  refine (hs.iff_isIso hb).2 ?_
  obtain ⟨f, hf⟩ := (hε w p).2 (homMk s)
  obtain ⟨a, rfl⟩ : ∃ a : Edge w (h.app (op ⦋0⦌) p), homMk a = f :=
    exists_edge_of_homotopyCategory_hom f
  have hf' : homMk (a.map g) ≫ homMk c = homMk s := hf
  refine ⟨homMk a, ?_, ?_⟩
  · obtain ⟨d, hd, hdg⟩ := exists_edge_comp b a
    have h₁ : homMk (d.map g) ≫ homMk c =
        homMk ((Edge.id (h.app (op ⦋0⦌) p)).map g) ≫ homMk c := by
      rw [hdg, Category.assoc, hf', hb, homMk_id_map, Category.id_comp]
    have h₂ : homMk d = homMk (Edge.id (h.app (op ⦋0⦌) p)) :=
      (hε (h.app (op ⦋0⦌) p) p).1 (a₁ := homMk d) (a₂ := homMk (Edge.id _)) h₁
    exact hd.symm.trans (h₂.trans (HomotopyCategory.homMk_id _))
  · obtain ⟨d, hd, hdg⟩ := exists_edge_comp a b
    rw [← HomotopyCategory.homMk_id]
    refine hd.symm.trans (hs.homMk_eq ?_)
    rw [hdg, Category.assoc, hb, hf', homMk_id_map, Category.id_comp]

end Adjunction

end

end HigherToposTheory
