module

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter6.RelativeCompactClassifierDescent

import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

/-!
# Examples for Cartesian colimit legs from classifying objects (reverse HTT 6.1.6.8)

Concrete moving positive witness and moving negative control in `setNerve := nerve (AsSmall.{1} (Type 0))`
for `HigherToposTheory.Chapter6.RelativeCompactClassifierDescent`
([HTT Proposition 6.1.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=588)):

1. **Ordinary Set monomorphism classifier (`isSubobjectClassifier_setNerve_bool`) and universal
   span pushouts (`hasUniversalColimitsOfShape_span_setNerve`)**:
   - We establish the simplicial isomorphism `arrowNerveIso D : nerve (Arrow D) ≅ Fun(Δ¹, nerve D)`
     for any small category `D`, and identify Cartesian edges for target evaluation in
     `Fun(Δ¹, nerve D)` with ordinary pullback squares in `D`
     (`isCartesianEdge_arrowNerveEdge_iff`).
   - In `setNerve`, monomorphism arrows are injective maps (`ordEdge_mem_monomorphismArrows_iff`),
     and `Bool` (via `true : PUnit → Bool`) classifies `monomorphismArrows setNerve`
     (`isSubobjectClassifier_setNerve_bool`). Note that `Set` classifies `(-1)`-truncated arrows
     (monomorphisms) without admitting higher object classifiers.
   - Using pullback universality of colimits in `Type 0`, `setNerve` satisfies
     `HasUniversalColimitsOfShape (nerve SpanPoset.{1}) setNerve`.

2. **Moving positive witness (`isCartesianTransformation_subsetSpanTransformation`,
   `subsetSpanOutgoingLegs_arePullbacks`)**:
   - Consider the subset-arrow span in `Type 0`:
     - central arrow `∅ ↪ {0}` (`{x : Fin 3 // False} ⟶ {x : Fin 3 // x = 0}`),
     - left arrow `{1} ↪ {0, 1}` (`{x : Fin 3 // x = 1} ⟶ {x : Fin 3 // x = 0 ∨ x = 1}`),
     - right arrow `{2} ↪ {0, 2}` (`{x : Fin 3 // x = 2} ⟶ {x : Fin 3 // x = 0 ∨ x = 2}`),
     with original inclusion squares and pushout arrow `{1, 2} ↪ {0, 1, 2}`.
   - Applying `exists_cartesianRightCone_of_classifyingObject` and
     `isCartesianTransformation_of_classifyingObject` directly to `isSubobjectClassifier_setNerve_bool`
     proves `IsCartesianTransformation subsetSpanTransformation` and recovers that all three
     outgoing colimit legs into `{1, 2} ↪ {0, 1, 2}` are genuine pullback squares.

3. **Moving negative control (`not_isCartesianTransformation_xorCoverTransformation`,
   `not_hasCartesianArrowPushouts_setNerve`, `no_classifyingObject_containing_xorCoverArrows`)**:
   - Dropping the classifier premise in `setNerve`, take the finite `2`-sheeted cover span with
     fiber `A = Bool`:
     - central arrow `Prod.fst : Bool × Bool ⟶ Bool`,
     - left and right arrows `Bool ⟶ PUnit`,
     - left top map `(b, a) ↦ a`, right top map `(b, a) ↦ xor b a`, bottom maps `Bool ⟶ PUnit`.
   - Both incoming span squares are genuine pullbacks (`isCartesianTransformation_xorCoverBase`),
     and the pushout arrow in `Fun(Δ¹, setNerve)` collapses both source and target to `𝟙 PUnit`
     (`b = false` identifies `(a, a)`, `b = true` identifies `(a, !a)`).
   - Both outgoing colimit legs are `(Bool ⟶ PUnit) ⟶ (PUnit ⟶ PUnit)` (`2 → 1` over `id`), which
     are **not** pullbacks: `¬ IsCartesianTransformation xorCoverTransformation` and
     `¬ HasCartesianArrowPushouts setNerve`. Although all sets in the diagram are finite, no
     pullback-stable arrow class containing these arrows can possess a classifying object in
     `setNerve`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial arrowEndpoint boundaryFirstVertex
  boundaryLastVertex)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.Examples.RelativeCompactClassifierDescent

open HigherToposTheory
open HigherToposTheory.CechShiftedSquares (edgeFunctor yonedaEquiv_symm_mk₁ squarePosetToProd
  tensorHom_isoNerve_comp_nerveProdComparison)

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. `nerve (Arrow D) ≅ Fun(Δ¹, nerve D)` and pullback squares in `nerve D` -/

section OrdinaryNerveArrows

variable {D : Type u} [SmallCategory D]

/-- The `1`-simplex `Δ[1] ⟶ nerve A` of an ordinary morphism `m : a ⟶ b`. -/
abbrev ordEdge {A : Type u} [SmallCategory A] {a b : A} (m : a ⟶ b) :
    (Δ[1] : SSet.{u}) ⟶ nerve A :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ m)

private theorem ulift_le {P : Type} [Preorder P] {x y : ULift.{u} P} (h : x ⟶ y) :
    x.down ≤ y.down :=
  (leOfHom h : x ≤ y)

private theorem fin2_le_false (h : (1 : Fin 2) ≤ 0) : False :=
  absurd h (by decide)

private def walkingArrowHom : (ULift.up 0 : ULift.{u} (Fin 2)) ⟶ ULift.up 1 :=
  homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)

/-- Functor `Arrow D ⥤ (ULift.{u} (Fin 2) ⥤ D)` sending an arrow to its walking-arrow diagram. -/
def arrowToDiagramFunctor (D : Type u) [SmallCategory D] : Arrow D ⥤ (ULift.{u} (Fin 2) ⥤ D) where
  obj f := edgeFunctor f.hom
  map {f g} s := CategoryTheory.Functor.whiskerLeft _
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ f.hom)
      (G := ComposableArrows.mk₁ g.hom) s.left s.right s.w.symm)
  map_id _ := by ext ⟨i⟩; fin_cases i <;> rfl
  map_comp _ _ := by ext ⟨i⟩; fin_cases i <;> rfl

/-- Strict inverse of `arrowToDiagramFunctor D : Arrow D ⥤ (ULift.{u} (Fin 2) ⥤ D)`. -/
def diagramToArrowFunctor (D : Type u) [SmallCategory D] :
    (ULift.{u} (Fin 2) ⥤ D) ⥤ Arrow D where
  obj G := Arrow.mk (G.map walkingArrowHom)
  map η := Arrow.homMk (η.app (ULift.up 0)) (η.app (ULift.up 1))
    (η.naturality walkingArrowHom).symm
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

private theorem eqToHom_of_defEq {C : Type*} [Category* C] {X : C} (h : X = X) :
    eqToHom h = 𝟙 X := by
  rw [Subsingleton.elim h rfl, eqToHom_refl]

private theorem arrow_eqToHom_left {a b : Arrow D} (h : a = b) :
    (eqToHom h).left = eqToHom (congrArg Arrow.left h) := by
  subst h; rfl

private theorem arrow_eqToHom_right {a b : Arrow D} (h : a = b) :
    (eqToHom h).right = eqToHom (congrArg Arrow.right h) := by
  subst h; rfl

private theorem arrowToDiagram_comp_inv (D : Type u) [SmallCategory D] :
    arrowToDiagramFunctor D ⋙ diagramToArrowFunctor D = 𝟭 (Arrow D) := by
  have hMap (f : Arrow D) : (edgeFunctor f.hom).map walkingArrowHom = f.hom := by
    change (ComposableArrows.mk₁ f.hom).map (homOfLE (Fin.zero_le 1)) = f.hom
    simp
  have hObj (f : Arrow D) : (arrowToDiagramFunctor D ⋙ diagramToArrowFunctor D).obj f = f := by
    cases f with | mk l r h => exact congrArg (@Arrow.mk D _ l r) (hMap ⟨l, r, h⟩)
  refine CategoryTheory.Functor.ext hObj fun f g s ↦ ?_
  ext
  · change s.left = (eqToHom (hObj f)).left ≫ s.left ≫ (eqToHom (hObj g).symm).left
    rw [arrow_eqToHom_left, arrow_eqToHom_left, eqToHom_of_defEq, eqToHom_of_defEq,
      Category.id_comp, Category.comp_id]
  · change s.right = (eqToHom (hObj f)).right ≫ s.right ≫ (eqToHom (hObj g).symm).right
    rw [arrow_eqToHom_right, arrow_eqToHom_right, eqToHom_of_defEq, eqToHom_of_defEq,
      Category.id_comp, Category.comp_id]

private theorem inv_comp_arrowToDiagram (D : Type u) [SmallCategory D] :
    diagramToArrowFunctor D ⋙ arrowToDiagramFunctor D = 𝟭 (ULift.{u} (Fin 2) ⥤ D) := by
  have hObj (G : ULift.{u} (Fin 2) ⥤ D) :
      (diagramToArrowFunctor D ⋙ arrowToDiagramFunctor D).obj G = G := by
    refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
    rintro ⟨i⟩ ⟨j⟩ m
    fin_cases i <;> fin_cases j
    · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
      change (ComposableArrows.mk₁ (G.map walkingArrowHom)).map (homOfLE (Fin.zero_le 1)) =
        𝟙 _ ≫ G.map walkingArrowHom ≫ 𝟙 _
      simp
    · exact absurd (ulift_le m) (by decide)
    · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
  refine CategoryTheory.Functor.ext hObj fun G₁ G₂ η ↦ ?_
  apply NatTrans.ext
  funext x
  rcases x with ⟨i⟩
  fin_cases i
  · change η.app (ULift.up 0) =
      (eqToHom (hObj G₁)).app (ULift.up 0) ≫ η.app (ULift.up 0) ≫
        (eqToHom (hObj G₂).symm).app (ULift.up 0)
    rw [eqToHom_app, eqToHom_app, eqToHom_of_defEq, eqToHom_of_defEq,
      Category.id_comp, Category.comp_id]
  · change η.app (ULift.up 1) =
      (eqToHom (hObj G₁)).app (ULift.up 1) ≫ η.app (ULift.up 1) ≫
        (eqToHom (hObj G₂).symm).app (ULift.up 1)
    rw [eqToHom_app, eqToHom_app, eqToHom_of_defEq, eqToHom_of_defEq,
      Category.id_comp, Category.comp_id]

/-- For every small category `D`, `nerve (Arrow D)` is simplicially isomorphic to
`Fun(Δ¹, nerve D)`. -/
def arrowNerveIso (D : Type u) [SmallCategory D] :
    nerve (Arrow D) ≅ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  { hom := nerveMap (arrowToDiagramFunctor D)
    inv := nerveMap (diagramToArrowFunctor D)
    hom_inv_id := by
      change (nerveFunctor.map (arrowToDiagramFunctor D).toCatHom) ≫
        (nerveFunctor.map (diagramToArrowFunctor D).toCatHom) = _
      rw [← nerveFunctor.map_comp]
      change nerveMap (arrowToDiagramFunctor D ⋙ diagramToArrowFunctor D) = _
      rw [arrowToDiagram_comp_inv]
      exact nerveFunctor.map_id (Cat.of (Arrow D))
    inv_hom_id := by
      change (nerveFunctor.map (diagramToArrowFunctor D).toCatHom) ≫
        (nerveFunctor.map (arrowToDiagramFunctor D).toCatHom) = _
      rw [← nerveFunctor.map_comp]
      change nerveMap (diagramToArrowFunctor D ⋙ arrowToDiagramFunctor D) = _
      rw [inv_comp_arrowToDiagram]
      exact nerveFunctor.map_id (Cat.of (ULift.{u} (Fin 2) ⥤ D)) } ≪≫
  nerveFunctorCategoryIso (ULift.{u} (Fin 2)) D ≪≫
  { hom := (pre (stdSimplex.isoNerve.{u} 1).hom).app (nerve D)
    inv := (pre (stdSimplex.isoNerve.{u} 1).inv).app (nerve D)
    hom_inv_id := by
      rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
    inv_hom_id := by
      rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app] }

/-- The `1`-simplex of `Fun(Δ¹, nerve D)` attached to a morphism `s : f ⟶ g` in `Arrow D`. -/
def arrowNerveEdge {f g : Arrow D} (s : f ⟶ g) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  ordEdge s ≫ (arrowNerveIso D).hom

/-- The ordinary square `SquarePoset.{u} ⥤ D` evaluating `s : f ⟶ g` in interval coordinates. -/
def arrowSquareFunctor {f g : Arrow D} (s : f ⟶ g) : SquarePoset.{u} ⥤ D :=
  squarePosetToProd ⋙
    (𝟭 (ULift.{u} (Fin 2))).prod (edgeFunctor s ⋙ arrowToDiagramFunctor D) ⋙
    ordinaryDiagramEvaluation (ULift.{u} (Fin 2)) D

private theorem nerveMap_comp_eq {A B E : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory E] (F : A ⥤ B) (G : B ⥤ E) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

private theorem nerveMap_id_eq (A : Type u) [SmallCategory A] :
    nerveMap (𝟭 A) = 𝟙 (nerve A) :=
  nerveFunctor.map_id (Cat.of A)

private theorem nerveProdComparison_natural' {A₁ B₁ A₂ B₂ : Type u}
    [SmallCategory A₁] [SmallCategory B₁] [SmallCategory A₂] [SmallCategory B₂]
    (F : A₁ ⥤ B₁) (G : A₂ ⥤ B₂) :
    (nerveMap F ⊗ₘ nerveMap G) ≫ nerveProdComparison B₁ B₂ =
      nerveProdComparison A₁ A₂ ≫ nerveMap (F.prod G) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  rfl

/-- Uncurrying `arrowNerveEdge s` recovers `squareIsoNerve.hom ≫ nerveMap (arrowSquareFunctor s)`. -/
theorem uncurry_arrowNerveEdge {f g : Arrow D} (s : f ⟶ g) :
    uncurry (arrowNerveEdge s) = squareIsoNerve.hom ≫ nerveMap (arrowSquareFunctor s) := by
  let e := (stdSimplex.isoNerve.{u} 1).hom
  let F := edgeFunctor s ⋙ arrowToDiagramFunctor D
  change uncurry (ordEdge s ≫ nerveMap (arrowToDiagramFunctor D) ≫
    nerveFunctorCategoryComparison (ULift.{u} (Fin 2)) D ≫ (pre e).app (nerve D)) = _
  rw [← Category.assoc (nerveMap _) _ ((pre e).app (nerve D)),
    ← Category.assoc (ordEdge s) _ ((pre e).app (nerve D)), uncurry_pre_app,
    ← Category.assoc (ordEdge s) (nerveMap _) _, uncurry_natural_left,
    uncurry_nerveFunctorCategoryComparison]
  have hEdge : ordEdge s ≫ nerveMap (arrowToDiagramFunctor D) = e ≫ nerveMap F := by
    rw [show ordEdge s = e ≫ nerveMap (edgeFunctor s) from yonedaEquiv_symm_mk₁ s,
      Category.assoc, nerveMap_comp_eq]
  rw [hEdge]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← tensorHom_def_assoc, ← id_tensorHom, ← nerveMap_id_eq (ULift.{u} (Fin 2)),
    ← Category.assoc (nerveMap _ ⊗ₘ nerveMap _), nerveProdComparison_natural',
    ← Category.assoc (e ⊗ₘ e), ← Category.assoc (e ⊗ₘ e),
    tensorHom_isoNerve_comp_nerveProdComparison]
  simp only [Category.assoc, nerveMap_comp_eq]
  rfl

/-- On a vertex `nerveVertex a` (`a : Arrow D`), `(arrowNerveIso D).hom` represents `ordEdge a.hom`. -/
theorem arrowVertexEquiv_arrowNerveIso_vertex (a : Arrow D) :
    arrowVertexEquiv (nerve D) ((arrowNerveIso D).hom.app (op ⦋0⦌) (nerveVertex a)) =
      ordEdge a.hom := by
  have h1 : SSet.yonedaEquiv.symm ((arrowNerveIso D).hom.app (op ⦋0⦌) (nerveVertex a)) =
      SSet.yonedaEquiv.symm (nerveVertex a) ≫ (arrowNerveIso D).hom :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have h2 : SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm (nerveVertex a) ≫
      (arrowNerveIso D).hom))) = (arrowNerveIso D).hom.app (op ⦋0⦌) (nerveVertex a) := by
    rw [curry_uncurry, ← h1, Equiv.apply_symm_apply]
  rw [← h2, arrowVertexEquiv_yonedaEquiv_curry]
  change lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (((SSet.yonedaEquiv.symm (nerveVertex a) ≫ nerveMap (arrowToDiagramFunctor D)) ≫
      nerveFunctorCategoryComparison (ULift.{u} (Fin 2)) D) ≫
      (pre (stdSimplex.isoNerve.{u} 1).hom).app (nerve D)) = _
  rw [uncurry_pre_app, uncurry_natural_left, uncurry_nerveFunctorCategoryComparison]
  have hMap0 : SSet.yonedaEquiv.symm (nerveVertex a) ≫ nerveMap (arrowToDiagramFunctor D) =
      SSet.yonedaEquiv.symm (nerveVertex (edgeFunctor a.hom)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  unfold ordEdge
  rw [hMap0, yonedaEquiv_symm_mk₁]
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j hij
  let φ := stdSimplex.objEquiv
    (((lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])).app (op ⦋m⦌)) x).2
  have hId : (((nerve (ULift.{u} (Fin 2) ⥤ D)).map φ.op
      (nerveVertex (edgeFunctor a.hom))).map hij) = 𝟙 (edgeFunctor a.hom) := by
    change (nerveVertex (edgeFunctor a.hom)).map ((SimplexCategory.toCat.map φ).toFunctor.map hij) = _
    have hGen : ∀ (G : Fin 1 ⥤ (ULift.{u} (Fin 2) ⥤ D)) (Y : ULift.{u} (Fin 2) ⥤ D)
        {u v : Fin 1} (μ : u ⟶ v) (h0 : G.obj u = Y) (h1 : G.obj v = Y),
        G.map μ = eqToHom h0 ≫ 𝟙 Y ≫ eqToHom h1.symm := by
      intro G Y u v μ h0 _
      fin_cases u; fin_cases v
      obtain rfl : μ = 𝟙 _ := Subsingleton.elim _ _
      subst h0
      rw [eqToHom_of_defEq, Category.comp_id, Category.comp_id]
      exact G.map_id _
    have h1 := hGen (nerveVertex (edgeFunctor a.hom)) (edgeFunctor a.hom)
      ((SimplexCategory.toCat.map φ).toFunctor.map hij) rfl rfl
    simp only [eqToHom_of_defEq, Category.comp_id] at h1
    exact h1
  dsimp [ordinaryDiagramEvaluation]
  refine (congrArg (fun η ↦ (Functor.curryingFlipEquiv (𝟭 (ULift.{u} (Fin 2) ⥤ D))).map
    ((((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋m⦌))
      (((lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])).app (op ⦋m⦌)) x).1).map
        hij ×ₘ η)) hId).trans ?_
  simp
  exact Category.id_comp _

private theorem nerve_poset_hom_ext' {X : SSet.{u}} {P : Type u} [PartialOrder P]
    {f g : X ⟶ nerve P} (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext d x k
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  have h0' := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0) (h0 (X.map ι.op x))
  exact hf.symm.trans (h0'.trans hg)

private theorem join_vertex_cases {K L : SSet.{u}} (z : (simplicialJoin K L) _⦋0⦌) :
    (∃ x : K _⦋0⦌, (simplicialJoinInl K L).app (op ⦋0⦌) x = z) ∨
      (∃ y : L _⦋0⦌, (simplicialJoinInr K L).app (op ⦋0⦌) y = z) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  rcases CartesianEdgeColimits.join_edge_cases (SSet.const z : (Δ[1] : SSet.{u}) ⟶ simplicialJoin K L) with
    ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨a.app (op ⦋0⦌) v₀, by simpa using congrArg (fun k ↦ k.app (op ⦋0⦌) v₀) ha⟩
  · exact Or.inr ⟨b.app (op ⦋0⦌) v₀, by simpa using congrArg (fun k ↦ k.app (op ⦋0⦌) v₀) hb⟩
  · have hSrc := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ simplicialJoin K L ↦
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      ((CartesianEdgeColimits.mixedEdge_source x y).symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) hxy))
    exact Or.inl ⟨x, by simpa using hSrc⟩

private theorem nerve_poset_join_hom_ext' {K L : SSet.{u}} {P : Type u} [PartialOrder P]
    {f g : simplicialJoin K L ⟶ nerve P}
    (hL : ∀ x : K _⦋0⦌, (simplicialJoinInl K L ≫ f).app (op ⦋0⦌) x =
      (simplicialJoinInl K L ≫ g).app (op ⦋0⦌) x)
    (hR : ∀ y : L _⦋0⦌, (simplicialJoinInr K L ≫ f).app (op ⦋0⦌) y =
      (simplicialJoinInr K L ≫ g).app (op ⦋0⦌) y) : f = g := by
  apply nerve_poset_hom_ext'
  intro z
  rcases join_vertex_cases z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hL x
  · exact hR y

private theorem nerve_hom_ext_of_edges {A B : Type u} [SmallCategory A] [SmallCategory B]
    {φ ψ : nerve A ⟶ nerve B}
    (h0 : ∀ a : A, φ.app (op ⦋0⦌) (nerveVertex a) = ψ.app (op ⦋0⦌) (nerveVertex a))
    (h1 : ∀ {a b : A} (m : a ⟶ b), ordEdge m ≫ φ = ordEdge m ≫ ψ) : φ = ψ := by
  rw [← nerveMap_nerveFunctorPreimage φ, ← nerveMap_nerveFunctorPreimage ψ]
  congr 1
  let F := nerveFunctorPreimage φ
  let G := nerveFunctorPreimage ψ
  have hObj (a : A) : F.obj a = G.obj a := by
    have ha := h0 a
    rw [← nerveMap_nerveFunctorPreimage φ, ← nerveMap_nerveFunctorPreimage ψ] at ha
    exact nerveEquiv.symm.injective
      ((nerveMap_app_mk₀ F a).symm.trans (ha.trans (nerveMap_app_mk₀ G a)))
  refine CategoryTheory.Functor.ext hObj fun a b m ↦ ?_
  have hm := congrArg SSet.yonedaEquiv (h1 m)
  rw [← nerveMap_nerveFunctorPreimage φ, ← nerveMap_nerveFunctorPreimage ψ,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    nerveMap_app_mk₁, nerveMap_app_mk₁] at hm
  have hArr : Arrow.mk (F.map m) = Arrow.mk (G.map m) :=
    congrArg ComposableArrows.arrowEquiv hm
  have hGen : ∀ {x₁ x₂ y₁ y₂ : B} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂)
      (hx : x₁ = x₂) (hy : y₁ = y₂),
      Arrow.mk f₁ = Arrow.mk f₂ →
      f₁ = eqToHom hx ≫ f₂ ≫ eqToHom hy.symm := by
    rintro x _ y _ f₁ f₂ rfl rfl h
    simpa using (Arrow.mk_inj _ _).1 h
  exact hGen (F.map m) (G.map m) (hObj a) (hObj b) hArr

/-- Source evaluation on `Fun(Δ¹, nerve D)` corresponds under `arrowNerveIso D` to
`nerveMap Arrow.leftFunc`. -/
theorem arrowNerveIso_arrowEndpoint_zero (D : Type u) [SmallCategory D] :
    (arrowNerveIso D).hom ≫ arrowEndpoint (nerve D) 0 = nerveMap Arrow.leftFunc := by
  have hEdge {f g : Arrow D} (s : f ⟶ g) :
      ordEdge s ≫ (arrowNerveIso D).hom ≫ arrowEndpoint (nerve D) 0 = ordEdge s.left := by
    change arrowNerveEdge s ≫ arrowEndpoint (nerve D) 0 = _
    have h1 : arrowNerveEdge s ≫ arrowEndpoint (nerve D) 0 =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫
          uncurry (arrowNerveEdge s) := by
      conv_lhs => rw [← curry_uncurry (arrowNerveEdge s)]
      exact LeanFormalizations.Quasicategories.curry_arrowEndpoint 0 _
    rw [h1, uncurry_arrowNerveEdge, ← Category.assoc]
    let row0 : ULift.{u} (Fin 2) ⥤ SquarePoset.{u} :=
      { obj := fun k ↦ ⟨(0, k.down)⟩
        map := fun h ↦ homOfLE (show ((0, _) : Fin 2 × Fin 2) ≤ (0, _) from ⟨le_rfl, ulift_le h⟩) }
    have hRow : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫
        squareIsoNerve.hom = (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap row0 := by
      apply nerve_poset_hom_ext'
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    rw [hRow, Category.assoc, nerveMap_comp_eq]
    have hFun : row0 ⋙ arrowSquareFunctor s = edgeFunctor s.left := by
      refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
      rintro ⟨i⟩ ⟨j⟩ m
      fin_cases i <;> fin_cases j
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
        change 𝟙 f.left ≫ s.left =
          𝟙 _ ≫ (ComposableArrows.mk₁ s.left).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
        simp
      · exact absurd (ulift_le m) (by decide)
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hFun, ← yonedaEquiv_symm_mk₁]
  apply nerve_hom_ext_of_edges
  · intro f
    exact congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ nerve D ↦
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (hEdge (𝟙 f))
  · intro f g s
    rw [hEdge s]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, nerveMap_app_mk₁]
    rfl

/-- Target evaluation on `Fun(Δ¹, nerve D)` corresponds under `arrowNerveIso D` to
`nerveMap Arrow.rightFunc`. -/
theorem arrowNerveIso_arrowEndpoint_one (D : Type u) [SmallCategory D] :
    (arrowNerveIso D).hom ≫ arrowEndpoint (nerve D) 1 = nerveMap Arrow.rightFunc := by
  have hEdge {f g : Arrow D} (s : f ⟶ g) :
      ordEdge s ≫ (arrowNerveIso D).hom ≫ arrowEndpoint (nerve D) 1 = ordEdge s.right := by
    change arrowNerveEdge s ≫ arrowEndpoint (nerve D) 1 = _
    have h1 : arrowNerveEdge s ≫ arrowEndpoint (nerve D) 1 =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫
          uncurry (arrowNerveEdge s) := by
      conv_lhs => rw [← curry_uncurry (arrowNerveEdge s)]
      exact LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 _
    rw [h1, uncurry_arrowNerveEdge, ← Category.assoc]
    let row1 : ULift.{u} (Fin 2) ⥤ SquarePoset.{u} :=
      { obj := fun k ↦ ⟨(1, k.down)⟩
        map := fun h ↦ homOfLE (show ((1, _) : Fin 2 × Fin 2) ≤ (1, _) from ⟨le_rfl, ulift_le h⟩) }
    have hRow : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫
        squareIsoNerve.hom = (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap row1 := by
      apply nerve_poset_hom_ext'
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    rw [hRow, Category.assoc, nerveMap_comp_eq]
    have hFun : row1 ⋙ arrowSquareFunctor s = edgeFunctor s.right := by
      refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
      rintro ⟨i⟩ ⟨j⟩ m
      fin_cases i <;> fin_cases j
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
        change 𝟙 f.right ≫ s.right =
          𝟙 _ ≫ (ComposableArrows.mk₁ s.right).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
        simp
      · exact absurd (ulift_le m) (by decide)
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hFun, ← yonedaEquiv_symm_mk₁]
  apply nerve_hom_ext_of_edges
  · intro f
    exact congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ nerve D ↦
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (hEdge (𝟙 f))
  · intro f g s
    rw [hEdge s]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, nerveMap_app_mk₁]
    rfl

private theorem exists_cocone_nerveCoconeDiagram_eq' {I A : Type u} [SmallCategory I]
    [SmallCategory A] (F : I ⥤ A)
    (q : simplicialJoin (nerve I) (Δ[0] : SSet.{u}) ⟶ nerve A)
    (hq : simplicialJoinInl _ _ ≫ q = nerveMap F) : ∃ c : Cocone F, nerveCoconeDiagram c = q := by
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hq⟩
  obtain ⟨c, hc⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso F).hom.app (op ⦋0⦌))))).surjective x
  refine ⟨c, ?_⟩
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  have hc' : ((nerveCoconeIso F).hom.app (op ⦋0⦌)) (nerveEquiv.symm c) = x := hc
  rw [hc', Equiv.apply_symm_apply]

private theorem nerveCoconeDiagram_nerveMap' {I A B : Type u} [SmallCategory I]
    [SmallCategory A] [SmallCategory B] {F : I ⥤ A} (c : Cocone F) (G : A ⥤ B) :
    nerveCoconeDiagram c ≫ nerveMap G = nerveCoconeDiagram (G.mapCocone c) := by
  have h : simplicialJoinInl _ _ ≫ nerveCoconeDiagram c ≫ nerveMap G = nerveMap (F ⋙ G) := by
    rw [nerveCoconeDiagram_inl_assoc, nerveMap_comp_eq]
  obtain ⟨d, hd⟩ := exists_cocone_nerveCoconeDiagram_eq' (F ⋙ G) _ h
  have hpt : d.pt = G.obj c.pt := by
    have h₁ := nerveCoconeDiagram_inr d
    rw [hd, nerveCoconeDiagram_inr_assoc] at h₁
    have h₂ := h₁.symm.trans (SSet.yonedaEquiv_symm_comp (X := nerve A) (n := ⦋0⦌)
      (nerveEquiv.symm c.pt) (nerveMap G))
    exact nerveEquiv.symm.injective
      ((SSet.yonedaEquiv.symm.injective h₂).trans (nerveMap_app_mk₀ G c.pt))
  have hleg (i : I) : ComposableArrows.mk₁ (d.ι.app i) =
      ComposableArrows.mk₁ ((G.mapCocone c).ι.app i) := by
    rw [← nerveCoconeDiagram_leg, hd, ← Category.assoc, SSet.yonedaEquiv_comp,
      nerveCoconeDiagram_leg]
    exact nerveMap_app_mk₁ _ _
  rw [← hd]
  congr 1
  obtain ⟨x, η⟩ := d
  change x = G.obj c.pt at hpt
  subst hpt
  refine congrArg (Cocone.mk (G.obj c.pt)) ?_
  ext i
  exact (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv (hleg i))

private theorem joinInl_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    simplicialJoinInl A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) = f ≫ simplicialJoinInl A' B' :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_naturality f g

private theorem joinInr_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    simplicialJoinInr A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) = g ≫ simplicialJoinInr A' B' :=
  LeanFormalizations.Quasicategories.simplicialJoinInr_naturality f g

private theorem isColimitDiagram_iff_of_iso' {K K' C : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f) := by
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f
  let g := simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f
  have hcomp : simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫ g = e.hom ≫ p := by
    dsimp only [g, p]
    rw [← Category.assoc, joinInl_naturality, Category.assoc]
  let eUnder : simplicialUndercategory p ≅ simplicialUndercategory (e.hom ≫ p) :=
    { hom := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by simp)
      inv := simplicialUndercategoryChange (r := p) (e.hom ≫ p) e.inv (𝟙 C) (by
        rw [Category.comp_id, ← Category.assoc, e.inv_hom_id, Category.id_comp])
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        simp only [simplicialUndercategoryHomEquiv_change, Category.comp_id, ← Category.assoc,
          ← Functor.map_comp, prod_comp, Iso.inv_hom_id]
        rw [show (𝟙 K ×ₘ 𝟙 T.unop) = 𝟙 (K, T.unop) from rfl,
          simplicialJoinBifunctor.map_id, Category.id_comp]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T x
        change (x ≫ _) ≫ _ = x
        apply (simplicialUndercategoryHomEquiv (e.hom ≫ p) T.unop).injective; apply Subtype.ext
        simp only [simplicialUndercategoryHomEquiv_change, Category.comp_id, ← Category.assoc,
          ← Functor.map_comp, prod_comp, Iso.hom_inv_id]
        rw [show (𝟙 K' ×ₘ 𝟙 T.unop) = 𝟙 (K', T.unop) from rfl,
          simplicialJoinBifunctor.map_id, Category.id_comp] }
  have hc : eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialUndercategoryVertexEquiv (e.hom ≫ p)).symm ⟨g, hcomp⟩ := by
    apply (simplicialUndercategoryVertexEquiv (e.hom ≫ p)).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv.symm
        (eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ eUnder.hom :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [simplicialUndercategoryVertexEquiv_apply_val, h1, simplicialUndercategoryHomEquiv_change,
      Category.comp_id]
    have hf : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
        (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨f, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, simplicialUndercategoryVertexEquiv_symm_apply]
    rw [hf, Equiv.apply_symm_apply]
  have hiso : IsInitial (simplicialUndercategory p)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩) ↔
      IsInitial (simplicialUndercategory (e.hom ≫ p))
        (eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩)) := by
    refine ⟨fun h ↦ IsFinal.map_iso h (SSet.opFunctor.mapIso eUnder), fun h ↦ ?_⟩
    have h' := IsFinal.map_iso h (SSet.opFunctor.mapIso eUnder.symm)
    change IsInitial _ ((eUnder.hom ≫ eUnder.inv).app (op ⦋0⦌) _) at h'
    rwa [Iso.hom_inv_id] at h'
  have hEq : ∀ (q : K' ⟶ C) (hq : simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫ g = q),
      IsInitial (simplicialUndercategory q) ((simplicialUndercategoryVertexEquiv q).symm ⟨g, hq⟩) ↔
        IsColimitDiagram g := by
    rintro _ rfl; rfl
  exact hiso.trans (hc ▸ hEq (e.hom ≫ p) hcomp)

def spanInSquare : SpanPoset.{u} ⥤ SquarePoset.{u} where
  obj p := ⟨p.down.1⟩
  map h := homOfLE (show (_ : Fin 2 × Fin 2) ≤ _ from ulift_le h)

def spanZero : SpanPoset.{u} := ⟨⟨(0, 0), by decide⟩⟩
def spanHorizontal : SpanPoset.{u} := ⟨⟨(1, 0), by decide⟩⟩
def spanVertical : SpanPoset.{u} := ⟨⟨(0, 1), by decide⟩⟩

def spanToHorizontal : spanZero.{u} ⟶ spanHorizontal.{u} :=
  homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)

def spanToVertical : spanZero.{u} ⟶ spanVertical.{u} :=
  homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)

def univSquareCocone : Cocone spanInSquare.{u} where
  pt := ⟨(1, 1)⟩
  ι.app p := homOfLE (show p.down.1 ≤ ((1, 1) : Fin 2 × Fin 2) from ⟨Fin.le_last _, Fin.le_last _⟩)
  ι.naturality _ _ _ := Subsingleton.elim _ _

private theorem horn20RightConeIsoSquare_comp_nerveMap {E : Type u} [SmallCategory E]
    (H : SquarePoset.{u} ⥤ E) :
    horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom ≫ nerveMap H =
      simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram (H.mapCocone univSquareCocone) := by
  have hUniv : horn20RightConeIsoSquare.{u}.hom ≫ squareIsoNerve.hom =
      simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram univSquareCocone.{u} := by
    apply nerve_poset_join_hom_ext'
    · intro x
      have hL := congrArg (fun k ↦ k.app (op ⦋0⦌) x) horn20RightConeIsoSquare_hom_inl.{u}
      have hR : (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          nerveCoconeDiagram univSquareCocone.{u}) =
          horn20IsoNerveSpan.hom ≫ nerveMap spanInSquare.{u} := by
        rw [← Category.assoc, joinInl_naturality, Category.assoc, nerveCoconeDiagram_inl]
      exact hL.trans (congrArg (fun k ↦ k.app (op ⦋0⦌) x) hR).symm
    · intro y
      obtain rfl : y = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      have hL := congrArg (fun k ↦ k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        horn20RightConeIsoSquare_hom_inr.{u}
      have hR : (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          nerveCoconeDiagram univSquareCocone.{u}) =
          SSet.yonedaEquiv.symm (nerveEquiv.symm (⟨(1, 1)⟩ : SquarePoset.{u})) := by
        rw [← Category.assoc, joinInr_naturality, Category.id_comp, nerveCoconeDiagram_inr]
        rfl
      have hR0 := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hR
      refine hL.trans (Eq.trans ?_ hR0.symm)
      exact ComposableArrows.ext₀ rfl
  rw [← Category.assoc, hUniv, Category.assoc, nerveCoconeDiagram_nerveMap']

/-- A square `squareIsoNerve.hom ≫ nerveMap H` in `nerve E` is a pushout square if and only if
the underlying ordinary square of `H` is a pushout in `E`. -/
theorem isPushoutSquare_nerveMap_iff {E : Type u} [SmallCategory E] (H : SquarePoset.{u} ⥤ E) :
    IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap H) ↔
      IsPushout (H.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)))
        (H.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)))
        (H.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)))
        (H.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))) := by
  rw [IsPushoutSquare, horn20RightConeIsoSquare_comp_nerveMap,
    ← isColimitDiagram_iff_of_iso' horn20IsoNerveSpan, isColimitDiagram_nerveCoconeDiagram_iff]
  let c := H.mapCocone univSquareCocone
  let f : H.obj ⟨(0, 0)⟩ ⟶ H.obj ⟨(0, 1)⟩ :=
    H.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))
  let g : H.obj ⟨(0, 0)⟩ ⟶ H.obj ⟨(1, 0)⟩ :=
    H.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))
  let inl : H.obj ⟨(0, 1)⟩ ⟶ H.obj ⟨(1, 1)⟩ :=
    H.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))
  let inr : H.obj ⟨(1, 0)⟩ ⟶ H.obj ⟨(1, 1)⟩ :=
    H.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))
  have hw : f ≫ inl = g ≫ inr := by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  refine ⟨fun ⟨hc⟩ ↦ ?_, fun hp ↦ ?_⟩
  · let mkSpanCocone (s : PushoutCocone f g) : Cocone (spanInSquare.{u} ⋙ H) :=
      { pt := s.pt
        ι :=
          { app := fun p ↦
              match p with
              | ⟨⟨(0, 0), _⟩⟩ => f ≫ s.inl
              | ⟨⟨(0, 1), _⟩⟩ => s.inl
              | ⟨⟨(1, 0), _⟩⟩ => s.inr
              | ⟨⟨(1, 1), hne⟩⟩ => absurd rfl hne
            naturality := by
              rintro ⟨⟨⟨a₁, b₁⟩, h₁⟩⟩ ⟨⟨⟨a₂, b₂⟩, h₂⟩⟩ m
              have hle : (a₁, b₁) ≤ (a₂, b₂) := ulift_le m
              fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
              all_goals dsimp at h₁ h₂ m hle ⊢
              all_goals try exact absurd rfl h₁
              all_goals try exact absurd rfl h₂
              all_goals try exact (fin2_le_false (Prod.le_def.1 hle).1).elim
              all_goals try exact (fin2_le_false (Prod.le_def.1 hle).2).elim
              · obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
                obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
              · change f ≫ s.inl = (f ≫ s.inl) ≫ 𝟙 s.pt; exact (Category.comp_id _).symm
              · change g ≫ s.inr = (f ≫ s.inl) ≫ 𝟙 s.pt; rw [Category.comp_id, s.condition]
              · obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
                obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
              · obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
                obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp } }
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
      (fun s ↦ hc.desc (mkSpanCocone s))
      (fun s ↦ hc.fac (mkSpanCocone s) spanVertical)
      (fun s ↦ hc.fac (mkSpanCocone s) spanHorizontal)
      (fun s m hm₁ hm₂ ↦ hc.uniq (mkSpanCocone s) m fun p ↦ by
        rcases p with ⟨⟨⟨a, b⟩, hne⟩⟩
        fin_cases a <;> fin_cases b
        · let m01 : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ :=
            homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)
          let m11 : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ :=
            homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
          let m0011 : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ :=
            homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
          change H.map m0011 ≫ m = f ≫ s.inl
          rw [show m0011 = m01 ≫ m11 from Subsingleton.elim _ _, H.map_comp, Category.assoc]
          exact congrArg (f ≫ ·) hm₁
        · exact hm₁
        · exact hm₂
        · exact absurd rfl hne))
  · refine ⟨{
      desc := fun s ↦ hp.desc (s.ι.app spanVertical) (s.ι.app spanHorizontal)
        ((s.w spanToVertical).trans (s.w spanToHorizontal).symm)
      fac := fun s p ↦ by
        have hv := hp.inl_desc (s.ι.app spanVertical) (s.ι.app spanHorizontal)
          ((s.w spanToVertical).trans (s.w spanToHorizontal).symm)
        have hh := hp.inr_desc (s.ι.app spanVertical) (s.ι.app spanHorizontal)
          ((s.w spanToVertical).trans (s.w spanToHorizontal).symm)
        rcases p with ⟨⟨⟨a, b⟩, hne⟩⟩
        fin_cases a <;> fin_cases b
        · change c.ι.app spanZero ≫ _ = s.ι.app spanZero
          rw [← c.w spanToVertical, Category.assoc]
          have hv' : c.ι.app spanVertical ≫ hp.desc (s.ι.app spanVertical) (s.ι.app spanHorizontal)
              ((s.w spanToVertical).trans (s.w spanToHorizontal).symm) =
              s.ι.app spanVertical := hv
          rw [hv']
          exact s.w spanToVertical
        · exact hv
        · exact hh
        · exact absurd rfl hne
      uniq := fun s m hm ↦ hp.hom_ext
        ((hm spanVertical).trans (hp.inl_desc _ _ _).symm)
        ((hm spanHorizontal).trans (hp.inr_desc _ _ _).symm) }⟩

private def revSquareFunctor : SquarePoset.{u} ⥤ (SquarePoset.{u})ᵒᵖ where
  obj p := op ⟨(p.down.1.rev, p.down.2.rev)⟩
  map {p q} h :=
    have hpq : p.down ≤ q.down := ulift_le h
    (homOfLE (show (⟨(q.down.1.rev, q.down.2.rev)⟩ : SquarePoset.{u}) ≤
      (⟨(p.down.1.rev, p.down.2.rev)⟩ : SquarePoset.{u}) from
      ⟨Fin.rev_le_rev.2 hpq.1, Fin.rev_le_rev.2 hpq.2⟩)).op

private def opSquareToRevPoset : (SquarePoset.{u})ᵒᵖ ⥤ SquarePoset.{u} where
  obj p := ⟨(p.unop.down.1.rev, p.unop.down.2.rev)⟩
  map {p q} h :=
    have hqp : q.unop.down ≤ p.unop.down := ulift_le h.unop
    homOfLE (show (⟨(p.unop.down.1.rev, p.unop.down.2.rev)⟩ : SquarePoset.{u}) ≤
      (⟨(q.unop.down.1.rev, q.unop.down.2.rev)⟩ : SquarePoset.{u}) from
      ⟨Fin.rev_le_rev.2 hqp.1, Fin.rev_le_rev.2 hqp.2⟩)

private theorem opSquareToRevPoset_comp_rev :
    opSquareToRevPoset.{u} ⋙ revSquareFunctor.{u} = 𝟭 (SquarePoset.{u})ᵒᵖ := by
  refine CategoryTheory.Functor.ext
    (fun p ↦ by
      rcases p with ⟨⟨⟨a, b⟩⟩⟩
      fin_cases a <;> fin_cases b <;> rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- An edge `arrowNerveEdge s` (`s : f ⟶ g` in `Arrow D`) of `Fun(Δ¹, nerve D)` is
Cartesian for target evaluation if and only if the underlying commutative square is an ordinary
pullback in `D`. -/
theorem isCartesianEdge_arrowNerveEdge_iff {f g : Arrow D} (s : f ⟶ g) :
    IsCartesianEdge (arrowEndpoint (nerve D) 1) (arrowNerveEdge s) ↔
      IsPullback f.hom s.left s.right g.hom := by
  let G := arrowSquareFunctor s
  let : (nerve D).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_arrowNerveEdge,
    isPullbackSquare_iff_isPushoutSquare_op]
  have hOp : squareOpIso.inv ≫ opFunctor.map (squareIsoNerve.hom ≫ nerveMap G) =
      (squareIsoNerve.hom ≫ nerveMap (revSquareFunctor ⋙ G.op)) ≫ (nerveOpIso D).hom := by
    have hn := nerveMap_op_comp_nerveOpIso_hom G
    have hn' : opFunctor.map (nerveMap G) =
        (nerveOpIso SquarePoset.{u}).inv ≫ nerveMap G.op ≫ (nerveOpIso D).hom := by
      rw [hn, Iso.inv_hom_id_assoc]
    have hPoset : (squareOpIso.{u}.inv ≫ opFunctor.map squareIsoNerve.hom) ≫
        (nerveOpIso SquarePoset.{u}).inv = squareIsoNerve.hom ≫ nerveMap revSquareFunctor := by
      have hMono : Mono (nerveMap opSquareToRevPoset.{u}) := by
        refine ⟨fun u v huv ↦ ?_⟩
        have h1 := congrArg (· ≫ nerveMap revSquareFunctor.{u}) huv
        rw [Category.assoc, Category.assoc, nerveMap_comp_eq, opSquareToRevPoset_comp_rev,
          nerveMap_id_eq, Category.comp_id, Category.comp_id] at h1
        exact h1
      apply (cancel_mono (nerveMap opSquareToRevPoset.{u})).1
      apply nerve_poset_hom_ext'
      intro z
      rcases z with ⟨z₁, z₂⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z₁
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z₂
      apply ComposableArrows.ext₀
      let w := (squareOpIso.{u}.inv ≫ opFunctor.map squareIsoNerve.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
      let x := (nerveOpIso SquarePoset.{u}).inv.app (op ⦋0⦌) w
      have hx : (x.obj 0).unop = (SSet.opObjEquiv w).obj 0 := by
        have h0 : (0 : Fin 1) = (0 : Fin 1).rev := rfl
        rw [h0, ← nerveOpIso_hom_app_obj SquarePoset.{u} x 0]
        dsimp [x]
        rw [Iso.inv_hom_id_app_apply]
      change opSquareToRevPoset.obj (x.obj 0) = _
      have hL : opSquareToRevPoset.obj (x.obj 0) =
          ⟨(((SSet.opObjEquiv w).obj 0).down.1.rev, ((SSet.opObjEquiv w).obj 0).down.2.rev)⟩ := by
        dsimp [opSquareToRevPoset]
        rw [hx]
      rw [hL]
      fin_cases i <;> fin_cases j <;> rfl
    calc
      squareOpIso.inv ≫ opFunctor.map (squareIsoNerve.hom ≫ nerveMap G)
        = (squareOpIso.inv ≫ opFunctor.map squareIsoNerve.hom) ≫ opFunctor.map (nerveMap G) := by
            rw [opFunctor.map_comp, Category.assoc]
      _ = ((squareOpIso.inv ≫ opFunctor.map squareIsoNerve.hom) ≫
            (nerveOpIso SquarePoset.{u}).inv) ≫ nerveMap G.op ≫ (nerveOpIso D).hom := by
            simp only [hn', Category.assoc]
      _ = (squareIsoNerve.hom ≫ nerveMap (revSquareFunctor ⋙ G.op)) ≫ (nerveOpIso D).hom := by
            rw [hPoset, Category.assoc, ← Category.assoc (nerveMap revSquareFunctor),
              nerveMap_comp_eq, Category.assoc]
  rw [hOp, IsPushoutSquare, ← Category.assoc,
    isColimitDiagram_comp_iff_of_isCategoricalEquivalence (.of_isIso (nerveOpIso D).hom)]
  change IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap (revSquareFunctor ⋙ G.op)) ↔ _
  rw [isPushoutSquare_nerveMap_iff]
  let H := revSquareFunctor ⋙ G.op
  have h₁ : H.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)) = s.right.op := by
    change (G.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).op = _
    apply Quiver.Hom.unop_inj
    exact Category.id_comp s.right
  have h₂ : H.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)) = g.hom.op := by
    change (G.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).op = _
    apply Quiver.Hom.unop_inj
    exact Category.comp_id g.hom
  have h₃ : H.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)) = f.hom.op := by
    change (G.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))).op = _
    apply Quiver.Hom.unop_inj
    exact Category.comp_id f.hom
  have h₄ : H.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)) = s.left.op := by
    change (G.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).op = _
    apply Quiver.Hom.unop_inj
    exact Category.id_comp s.left
  rw [h₁, h₂, h₃, h₄, IsPushout.op_iff]
  exact ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- Every `1`-simplex `Δ[1] ⟶ nerve J` is `ordEdge m` for an ordinary morphism `m` in `J`. -/
private theorem exists_ordEdge_eq {J : Type u} [SmallCategory J]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve J) :
    ∃ (a b : J) (m : a ⟶ b), e = ordEdge m := by
  obtain ⟨a, b, m, hm⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  exact ⟨a, b, m, SSet.yonedaEquiv.injective (hm.trans (Equiv.apply_symm_apply _ _).symm)⟩

/-- For an ordinary diagram `Φ : J ⥤ Arrow D`, `nerveMap Φ ≫ (arrowNerveIso D).hom` is a Cartesian
transformation if and only if `Φ` sends every morphism of `J` to a pullback square in `D`. -/
theorem isCartesianTransformation_nerveMap_iff {J : Type u} [SmallCategory J]
    (Φ : J ⥤ Arrow D) :
    IsCartesianTransformation (nerveMap Φ ≫ (arrowNerveIso D).hom) ↔
      ∀ {i j : J} (m : i ⟶ j),
        IsPullback (Φ.obj i).hom (Φ.map m).left (Φ.map m).right (Φ.obj j).hom := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  have hMapEdge {i j : J} (m : i ⟶ j) :
      ordEdge m ≫ nerveMap Φ ≫ (arrowNerveIso D).hom = arrowNerveEdge (Φ.map m) := by
    rw [← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, nerveMap_app_mk₁]
  constructor
  · intro h i j m
    exact (isCartesianEdge_arrowNerveEdge_iff (Φ.map m)).1 (hMapEdge m ▸ h (ordEdge m))
  · intro h e
    obtain ⟨i, j, m, rfl⟩ := exists_ordEdge_eq e
    rw [hMapEdge m, isCartesianEdge_arrowNerveEdge_iff]
    exact h m

private def isJoinLeft {A B : Type u} [SmallCategory A] [SmallCategory B] (x : Join A B) : Bool :=
  match x with
  | Join.left _ => true
  | Join.right _ => false

/-- `ordinaryNerveCoconeLeg j` coincides with `CartesianEdgeColimits.coneLeg (nerveVertex j)`. -/
theorem ordinaryNerveCoconeLeg_eq_coneLeg {J : Type u} [SmallCategory J] (j : J) :
    ordinaryNerveCoconeLeg j = CartesianEdgeColimits.coneLeg (nerveVertex j) := by
  let ptCat := ULift.{u} (Fin 1)
  let cUniv : Cocone (Join.inclLeft J ptCat) :=
    { pt := Join.right (ULift.up 0)
      ι :=
        { app := fun i ↦ Join.edge i (ULift.up 0)
          naturality := fun _ _ f ↦ by
            change (Join.inclLeft J ptCat).map f ≫ Join.edge _ _ = Join.edge _ _ ≫ 𝟙 _
            rw [Category.comp_id]
            rfl } }
  have hLeg := nerveCoconeDiagram_leg cUniv j
  rcases CartesianEdgeColimits.join_edge_cases (ordinaryNerveCoconeLeg j) with
    ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨x, y, hxy⟩
  · exfalso
    have h1 := congrArg SSet.yonedaEquiv (congrArg (· ≫ nerveCoconeDiagram cUniv) ha.symm)
    rw [hLeg, Category.assoc, nerveCoconeDiagram_inl] at h1
    have hTgt := congrArg (fun z : ComposableArrows (Join J ptCat) 1 ↦ isJoinLeft (z.obj 1)) h1
    exact Bool.false_ne_true hTgt
  · exfalso
    have h1 := congrArg SSet.yonedaEquiv (congrArg (· ≫ nerveCoconeDiagram cUniv) hb.symm)
    rw [hLeg, Category.assoc, nerveCoconeDiagram_inr] at h1
    have hSrc := congrArg (fun z : ComposableArrows (Join J ptCat) 1 ↦ isJoinLeft (z.obj 0)) h1
    exact Bool.false_ne_true hSrc.symm
  · obtain rfl : y = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hSrc : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ordinaryNerveCoconeLeg j ≫ nerveCoconeDiagram cUniv =
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ nerve J) ≫ nerveMap (Join.inclLeft J ptCat) := by
      rw [← hxy, ← Category.assoc, CartesianEdgeColimits.mixedEdge_source, Category.assoc,
        nerveCoconeDiagram_inl]
    have hSrc0 := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ nerve (Join J ptCat) ↦
      (SSet.yonedaEquiv k).obj 0) hSrc
    have hL : (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ordinaryNerveCoconeLeg j ≫ nerveCoconeDiagram cUniv)).obj 0 = Join.left j := by
      rw [stdSimplex.yonedaEquiv_δ_comp, hLeg]
      rfl
    have hR : (SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ nerve J) ≫
        nerveMap (Join.inclLeft J ptCat))).obj 0 =
        Join.left (nerveEquiv x) := rfl
    rw [hL, hR] at hSrc0
    have hxj : nerveEquiv x = j := Join.left.inj hSrc0.symm
    obtain rfl : x = nerveVertex j := nerveEquiv.injective hxj
    exact hxy.symm

/-- For an ordinary cocone `C₀ : Cocone Φ` (`Φ : J ⥤ Arrow D`), the right cone
`nerveCoconeDiagram C₀ ≫ (arrowNerveIso D).hom` in `Fun(Δ¹, nerve D)` is a Cartesian transformation
if and only if every arrow of `J` and every cocone leg `C₀.ι.app j` is a pullback square in `D`. -/
theorem isCartesianTransformation_nerveCoconeDiagram_iff {J : Type u} [SmallCategory J]
    {Φ : J ⥤ Arrow D} (C₀ : Cocone Φ) :
    IsCartesianTransformation (nerveCoconeDiagram C₀ ≫ (arrowNerveIso D).hom) ↔
      (∀ {i j : J} (m : i ⟶ j),
        IsPullback (Φ.obj i).hom (Φ.map m).left (Φ.map m).right (Φ.obj j).hom) ∧
      (∀ j : J, IsPullback (Φ.obj j).hom (C₀.ι.app j).left (C₀.ι.app j).right C₀.pt.hom) := by
  let α := nerveCoconeDiagram C₀ ≫ (arrowNerveIso D).hom
  have hBase : simplicialJoinInl (nerve J) Δ[0] ≫ α = nerveMap Φ ≫ (arrowNerveIso D).hom := by
    dsimp only [α]
    rw [← Category.assoc, nerveCoconeDiagram_inl]
  have hLegEq (j : J) : CartesianEdgeColimits.coneLeg (nerveVertex j) ≫ α =
      arrowNerveEdge (C₀.ι.app j) := by
    dsimp only [α]
    rw [← ordinaryNerveCoconeLeg_eq_coneLeg, ← Category.assoc]
    have hl : ordinaryNerveCoconeLeg j ≫ nerveCoconeDiagram C₀ = ordEdge (C₀.ι.app j) :=
      SSet.yonedaEquiv.injective ((nerveCoconeDiagram_leg C₀ j).trans
        (Equiv.apply_symm_apply _ _).symm)
    rw [hl]; rfl
  constructor
  · intro hα
    have hEdges := (isCartesianTransformation_iff_cartesianEdges α).1 hα
    have hBaseCart : IsCartesianTransformation (nerveMap Φ ≫ (arrowNerveIso D).hom) := by
      rw [← hBase]
      exact (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ by
        rw [← Category.assoc]; exact hEdges _
    refine ⟨(isCartesianTransformation_nerveMap_iff Φ).1 hBaseCart, fun j ↦ ?_⟩
    exact (isCartesianEdge_arrowNerveEdge_iff (C₀.ι.app j)).1
      (hLegEq j ▸ hEdges (CartesianEdgeColimits.coneLeg (nerveVertex j)))
  · rintro ⟨hMap, hLegs⟩
    have hBaseCart : IsCartesianTransformation (simplicialJoinInl (nerve J) Δ[0] ≫ α) := by
      rw [hBase]
      exact (isCartesianTransformation_nerveMap_iff Φ).2 hMap
    let : InnerFibration (arrowEndpoint (nerve D) 1) := arrowTarget_innerFibration
    refine (isCartesianTransformation_iff_cartesianEdges α).2
      (CartesianEdgeColimits.edgesCartesian_cone
        ((isCartesianTransformation_iff_cartesianEdges _).1 hBaseCart) fun x ↦ ?_)
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    change IsCartesianEdge _ (CartesianEdgeColimits.coneLeg (nerveVertex j) ≫ α)
    rw [hLegEq j, isCartesianEdge_arrowNerveEdge_iff]
    exact hLegs j

/-- When `nerve D` admits pullbacks, `ordEdge g` belongs to `monomorphismArrows (nerve D)`
if and only if `g` is a monomorphism in `D`. -/
theorem ordEdge_mem_monomorphismArrows_iff
    (hp : IsCartesianFibration (arrowEndpoint (nerve D) 1)) {A B : D} (g : A ⟶ B) :
    ordEdge g ∈ monomorphismArrows (nerve D) ↔ Mono g := by
  change IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (ordEdge g))) ↔ Mono g
  rw [isMonomorphism_iff_isCartesianEdge_minSquare hp, Edge.mk'_edge, Equiv.symm_apply_apply]
  let s : Arrow.mk (𝟙 A) ⟶ Arrow.mk g := Arrow.homMk (𝟙 A) g rfl
  have hMin : minSquare (ordEdge g) = arrowNerveEdge s := by
    apply uncurry_injective
    rw [minSquare, uncurry_curry, uncurry_arrowNerveEdge]
    let minFun : SquarePoset.{u} ⥤ ULift.{u} (Fin 2) :=
      { obj := fun p ↦ ULift.up (min p.down.1 p.down.2)
        map := fun {p q} h ↦
          have hpq : p.down ≤ q.down := ulift_le h
          homOfLE (show min p.down.1 p.down.2 ≤ min q.down.1 q.down.2 from
            min_le_min hpq.1 hpq.2) }
    have hSq : MonomorphismCriteria.squareMin.{u} ≫ (stdSimplex.isoNerve.{u} 1).hom =
        squareIsoNerve.hom ≫ nerveMap minFun := by
      apply nerve_poset_hom_ext'
      intro z
      rcases z with ⟨z₁, z₂⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z₁
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z₂
      fin_cases i <;> fin_cases j <;> exact ComposableArrows.ext₀ rfl
    have hg : ordEdge g = (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap (edgeFunctor g) :=
      yonedaEquiv_symm_mk₁ g
    rw [hg, ← Category.assoc, hSq, Category.assoc, nerveMap_comp_eq]
    congr 2
    refine CategoryTheory.Functor.ext
      (fun p ↦ by rcases p with ⟨⟨i, j⟩⟩; fin_cases i <;> fin_cases j <;> rfl) ?_
    rintro ⟨⟨i₁, j₁⟩⟩ ⟨⟨i₂, j₂⟩⟩ m
    have hle : (i₁, j₁) ≤ (i₂, j₂) := ulift_le m
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
    all_goals first
      | (dsimp at hle; exact absurd hle (by decide))
      | (obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp)
      | (change 𝟙 A = 𝟙 A ≫ (𝟙 A ≫ 𝟙 A) ≫ 𝟙 A; simp)
      | (change (ComposableArrows.mk₁ g).map (homOfLE (Fin.zero_le 1)) = 𝟙 A ≫ (𝟙 A ≫ g) ≫ 𝟙 B; simp)
      | (change (ComposableArrows.mk₁ g).map (homOfLE (Fin.zero_le 1)) = 𝟙 A ≫ (g ≫ 𝟙 B) ≫ 𝟙 B; simp)
  rw [hMin, isCartesianEdge_arrowNerveEdge_iff]
  constructor
  · intro h
    refine ⟨fun {Z} u v huv ↦ ?_⟩
    have hu : h.lift u v huv = u := (Category.comp_id _).symm.trans (h.lift_fst u v huv)
    have hv : h.lift u v huv = v := (Category.comp_id _).symm.trans (h.lift_snd u v huv)
    exact hu.symm.trans hv
  · intro _
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (f := g) (g := g) rfl
      (fun c ↦ c.fst)
      (fun c ↦ Category.comp_id c.fst)
      (fun c ↦ (Category.comp_id c.fst).trans ((cancel_mono g).1 c.condition))
      (fun c m hm _ ↦ (Category.comp_id m).symm.trans hm))

end OrdinaryNerveArrows

/-! ### 2. `setNerve`: pullbacks, universal span colimits, and the Set subobject classifier -/

/-- The `Type 1`-small copy of `Type 0`, together with its simplicial nerve `setNerve : SSet.{1}`. -/
abbrev SetCat : Type 1 := AsSmall.{1} (Type 0)

/-- The equivalence functors `Type 0 ⥤ SetCat` and `SetCat ⥤ Type 0` with pinned universes. -/
abbrev setUp : Type 0 ⥤ SetCat := (AsSmall.equiv : Type 0 ≌ SetCat).functor
abbrev setDown : SetCat ⥤ Type 0 := (AsSmall.equiv : Type 0 ≌ SetCat).inverse

/-- The simplicial nerve of `Set` in `SSet.{1}`. -/
abbrev setNerve : SSet.{1} := nerve SetCat

private theorem isPullback_setUp_iff {P X Y Z : Type 0}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (setUp.map fst) (setUp.map snd) (setUp.map f) (setUp.map g) ↔
      IsPullback fst snd f g :=
  ⟨fun h ↦ h.map setDown, fun h ↦ h.map setUp⟩

private theorem mono_setUp_iff {A B : Type 0} (m : A ⟶ B) :
    Mono (setUp.map m) ↔ Function.Injective m := by
  rw [← mono_iff_injective]
  constructor
  · intro _
    refine ⟨fun {Z} u v huv ↦ ?_⟩
    have h' : setUp.map u ≫ setUp.map m = setUp.map v ≫ setUp.map m := by
      rw [← setUp.map_comp, ← setUp.map_comp, huv]
    exact congrArg ULift.down ((cancel_mono (setUp.map m)).1 h')
  · intro _
    refine ⟨fun {Z} u v huv ↦ ?_⟩
    apply ULift.ext
    exact (cancel_mono m).1 (congrArg ULift.down huv)

/-- `setNerve` admits all cospan limits (pullbacks), so target evaluation on `Fun(Δ¹, setNerve)`
is a Cartesian fibration. -/
theorem isCartesianFibration_arrowTarget_setNerve :
    IsCartesianFibration (arrowEndpoint setNerve 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  obtain ⟨X₁, Z, f₁, hf₁⟩ := exists_ordEdge_eq (SSet.horn₂₂.ι₀₂ ≫ p)
  obtain ⟨X₂, Z', g₁, hg₁⟩ := exists_ordEdge_eq (SSet.horn₂₂.ι₁₂ ≫ p)
  have hZZ' : Z = Z' := by
    have hw : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫ SSet.horn₂₂.ι₀₂ =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext
      intro i; fin_cases i; rfl
    have hw' := congrArg (fun k : (Δ[0] : SSet.{1}) ⟶ setNerve ↦ SSet.yonedaEquiv k)
      (congrArg (· ≫ p) hw)
    rw [Category.assoc, Category.assoc, hf₁, hg₁,
      stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hw'
    have hZ0 : setNerve.δ 0 (ComposableArrows.mk₁ f₁) = nerveVertex Z := ComposableArrows.ext₀ rfl
    have hZ1 : setNerve.δ 0 (ComposableArrows.mk₁ g₁) = nerveVertex Z' := ComposableArrows.ext₀ rfl
    exact nerveEquiv.symm.injective (hZ0.symm.trans (hw'.trans hZ1))
  subst hZZ'
  let f : setDown.obj X₁ ⟶ setDown.obj Z := setDown.map f₁
  let g : setDown.obj X₂ ⟶ setDown.obj Z := setDown.map g₁
  have hPb₀ : IsPullback (pullback.fst f g) (pullback.snd f g) f g :=
    IsPullback.of_hasPullback f g
  have hPb : IsPullback (setUp.map (pullback.fst f g)) (setUp.map (pullback.snd f g)) f₁ g₁ :=
    (isPullback_setUp_iff _ _ f g).2 hPb₀
  let sq : Arrow.mk (setUp.map (pullback.fst f g)) ⟶ Arrow.mk g₁ :=
    Arrow.homMk (setUp.map (pullback.snd f g)) f₁ hPb.w.symm
  let q : simplicialJoin (Δ[0] : SSet.{1}) Λ[2, 2] ⟶ setNerve :=
    horn22LeftConeIsoSquare.hom ≫ uncurry (arrowNerveEdge sq)
  have hLim : IsLimitDiagram q := by
    change IsPullbackSquare (uncurry (arrowNerveEdge sq))
    exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1
      ((isCartesianEdge_arrowNerveEdge_iff sq).2 hPb)
  have hInrEq : simplicialJoinInr (Δ[0] : SSet.{1}) Λ[2, 2] ≫ q =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{1}) Δ[1]).hom ≫
        squareIsoNerve.hom ≫ nerveMap (arrowSquareFunctor sq) := by
    dsimp only [q, simplicialJoinInr]
    rw [uncurry_arrowNerveEdge, horn22LeftConeIsoSquare_hom_eq]
    simp only [← Category.assoc]
    rw [productSquareCospan_eq]
  have hBase : simplicialJoinInr (Δ[0] : SSet.{1}) Λ[2, 2] ≫ q = p := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [hInrEq, hf₁, ← Category.assoc SSet.horn₂₂.ι₀₂ productSquareCospan,
        productSquareCospan_first]
      let e₁ : ULift.{1} (Fin 2) ⥤ SquarePoset.{1} :=
        { obj := fun k ↦ ⟨(1, k.down)⟩
          map := fun h ↦ homOfLE (show ((1, _) : Fin 2 × Fin 2) ≤ (1, _) from
            ⟨le_rfl, ulift_le h⟩) }
      have hSq : ((SSet.ι₁ : (Δ[1] : SSet.{1}) ⟶ Δ[1] ⊗ Δ[1]) ≫
          (β_ (Δ[1] : SSet.{1}) Δ[1]).hom) ≫ squareIsoNerve.hom =
          (stdSimplex.isoNerve.{1} 1).hom ≫ nerveMap e₁ := by
        apply nerve_poset_hom_ext'
        intro v
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases i <;> exact ComposableArrows.ext₀ rfl
      simp only [← Category.assoc]
      rw [hSq, Category.assoc, nerveMap_comp_eq]
      have hFun : e₁ ⋙ arrowSquareFunctor sq = edgeFunctor f₁ := by
        refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
        rintro ⟨i⟩ ⟨j⟩ m
        fin_cases i <;> fin_cases j
        · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
        · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
          change 𝟙 X₁ ≫ f₁ = 𝟙 _ ≫ (ComposableArrows.mk₁ f₁).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
          simp
        · exact absurd (ulift_le m) (by decide)
        · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      rw [hFun, ← yonedaEquiv_symm_mk₁]
    · rw [hInrEq, hg₁, ← Category.assoc SSet.horn₂₂.ι₁₂ productSquareCospan,
        productSquareCospan_second]
      let e₂ : ULift.{1} (Fin 2) ⥤ SquarePoset.{1} :=
        { obj := fun k ↦ ⟨(k.down, 1)⟩
          map := fun h ↦ homOfLE (show ((_, 1) : Fin 2 × Fin 2) ≤ (_, 1) from
            ⟨ulift_le h, le_rfl⟩) }
      have hSq : (CartesianMonoidalCategory.lift
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{1})) ≫
          (β_ (Δ[1] : SSet.{1}) Δ[1]).hom) ≫ squareIsoNerve.hom =
          (stdSimplex.isoNerve.{1} 1).hom ≫ nerveMap e₂ := by
        apply nerve_poset_hom_ext'
        intro v
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases i <;> exact ComposableArrows.ext₀ rfl
      simp only [← Category.assoc]
      rw [hSq, Category.assoc, nerveMap_comp_eq]
      have hFun : e₂ ⋙ arrowSquareFunctor sq = edgeFunctor g₁ := by
        refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
        rintro ⟨i⟩ ⟨j⟩ m
        fin_cases i <;> fin_cases j
        · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
        · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
          change g₁ ≫ 𝟙 Z = 𝟙 _ ≫ (ComposableArrows.mk₁ g₁).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
          simp
        · exact absurd (ulift_le m) (by decide)
        · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      rw [hFun, ← yonedaEquiv_symm_mk₁]
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hBase⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- Every diagram `b : nerve J ⟶ setNerve` indexed by a `0`-small category `J` admits a colimit
diagram in `setNerve`. -/
theorem exists_colimitDiagram_setNerve_of_small {J : Type 1} [SmallCategory J] [Small.{0} J]
    (b : nerve J ⟶ setNerve) :
    ∃ c : simplicialRightCone (nerve J) ⟶ setNerve,
      simplicialRightConeDiagram.app (nerve J) ≫ c = b ∧ IsColimitDiagram c := by
  let F : J ⥤ SetCat := nerveFunctorPreimage b
  have hF : nerveMap F = b := nerveMap_nerveFunctorPreimage b
  let F₀ : J ⥤ Type 0 := F ⋙ setDown
  let c₀ : Cocone F₀ := colimit.cocone F₀
  let hc₀ : IsColimit c₀ := colimit.isColimit F₀
  let c : Cocone F := setUp.mapCocone c₀
  have hc : IsColimit c := isColimitOfPreserves setUp hc₀
  refine ⟨nerveCoconeDiagram c, ?_, (isColimitDiagram_nerveCoconeDiagram_iff c).2 ⟨hc⟩⟩
  change simplicialJoinInl (nerve J) Δ[0] ≫ nerveCoconeDiagram c = b
  rw [nerveCoconeDiagram_inl, hF]

/-- Pullback universality of small colimits in `Type 0`: if `C₀ : Cocone Φ` (`Φ : J ⥤ Arrow (Type 0)`)
has a colimiting target cocone and every leg square `C₀.ι.app j` is a pullback square, then its
source cocone is also colimiting in `Type 0`. -/
private theorem isColimit_leftCocone_of_pullbackLegs_types {J : Type 1} [SmallCategory J]
    {Φ : J ⥤ Arrow (Type 0)} (C₀ : Cocone Φ)
    (hB : IsColimit (Arrow.rightFunc.mapCocone C₀))
    (hLegs : ∀ j : J, IsPullback (Φ.obj j).hom (C₀.ι.app j).left (C₀.ι.app j).right C₀.pt.hom) :
    Nonempty (IsColimit (Arrow.leftFunc.mapCocone C₀)) := by
  let FA := Φ ⋙ Arrow.leftFunc
  let FB := Φ ⋙ Arrow.rightFunc
  let cA : Cocone FA := Arrow.leftFunc.mapCocone C₀
  let cB : Cocone FB := Arrow.rightFunc.mapCocone C₀
  have hcB := (Types.isColimit_iff_coconeTypesIsColimit cB).1 ⟨hB⟩
  have hBij : Function.Bijective (FB.descColimitType (FB.coconeTypesEquiv.symm cB)) := hcB.bijective
  have hPb (j : J) := (Types.isPullback_iff _ _ _ _).1 (hLegs j)
  have hSurjA (a : C₀.pt.left) : ∃ (j : J) (x : FA.obj j), cA.ι.app j x = a := by
    obtain ⟨q, hq⟩ := hBij.2 (C₀.pt.hom a)
    obtain ⟨j, b, rfl⟩ := FB.ιColimitType_jointly_surjective q
    change cB.ι.app j b = C₀.pt.hom a at hq
    rcases (hPb j).2.2 b a hq with ⟨x, ⟨-, hxa⟩⟩
    exact ⟨j, x, hxa⟩
  have hUniqueElem (j : J) (b : FB.obj j) (a : C₀.pt.left)
      (hba : cB.ι.app j b = C₀.pt.hom a) :
      ∃! x : FA.obj j, (Φ.obj j).hom x = b ∧ cA.ι.app j x = a := by
    rcases (hPb j).2.2 b a hba with ⟨x, ⟨hxb, hxa⟩⟩
    exact ⟨x, ⟨hxb, hxa⟩, fun y ⟨hyb, hya⟩ ↦
      (hPb j).2.1 y x ⟨hyb.trans hxb.symm, hya.trans hxa.symm⟩⟩
  have hCoh (s : Cocone FA) {i j : J} (xi : FA.obj i) (xj : FA.obj j)
      (hEq : cA.ι.app i xi = cA.ι.app j xj) :
      s.ι.app i xi = s.ι.app j xj := by
    let a : C₀.pt.left := cA.ι.app i xi
    have hbi : cB.ι.app i ((Φ.obj i).hom xi) = C₀.pt.hom a :=
      ConcreteCategory.congr_hom (hPb i).1 xi
    have hbj : cB.ι.app j ((Φ.obj j).hom xj) = C₀.pt.hom a := by
      have hwj := ConcreteCategory.congr_hom (hPb j).1 xj
      change cB.ι.app j ((Φ.obj j).hom xj) = C₀.pt.hom (cA.ι.app j xj) at hwj
      rwa [← hEq] at hwj
    have hColimEq : FB.ιColimitType i ((Φ.obj i).hom xi) = FB.ιColimitType j ((Φ.obj j).hom xj) :=
      hBij.1 (hbi.trans hbj.symm)
    have hRel := (FB.ιColimitType_eq_iff _ _).1 hColimEq
    let liftAt (p : Σ k : J, FB.obj k) (hp : cB.ι.app p.1 p.2 = C₀.pt.hom a) : FA.obj p.1 :=
      (hUniqueElem p.1 p.2 a hp).choose
    have hLiftSpec (p : Σ k : J, FB.obj k) (hp : cB.ι.app p.1 p.2 = C₀.pt.hom a) :
        (Φ.obj p.1).hom (liftAt p hp) = p.2 ∧ cA.ι.app p.1 (liftAt p hp) = a :=
      (hUniqueElem p.1 p.2 a hp).choose_spec.1
    have hValEq : ∀ {p q : Σ k : J, FB.obj k},
        Relation.EqvGen FB.ColimitTypeRel p q →
        (hp : cB.ι.app p.1 p.2 = C₀.pt.hom a) →
        (hq : cB.ι.app q.1 q.2 = C₀.pt.hom a) →
        s.ι.app p.1 (liftAt p hp) = s.ι.app q.1 (liftAt q hq) := by
      intro p q hgen
      induction hgen with
      | rel p q hstep =>
        intro hp hq
        obtain ⟨f, hf⟩ := hstep
        have hMapImg : FA.map f (liftAt p hp) = liftAt q hq := by
          apply (hUniqueElem q.1 q.2 a hq).choose_spec.2
          refine ⟨?_, ?_⟩
          · have hwf := ConcreteCategory.congr_hom (Φ.map f).w (liftAt p hp)
            change (Φ.obj q.1).hom (FA.map f (liftAt p hp)) =
              FB.map f ((Φ.obj p.1).hom (liftAt p hp)) at hwf
            rw [hwf, (hLiftSpec p hp).1, ← hf]
          · have hcw := ConcreteCategory.congr_hom (cA.w f) (liftAt p hp)
            exact hcw.trans (hLiftSpec p hp).2
        have hNat : s.ι.app p.1 (liftAt p hp) = s.ι.app q.1 (FA.map f (liftAt p hp)) :=
          (ConcreteCategory.congr_hom (s.w f) (liftAt p hp)).symm
        exact hNat.trans (congrArg (s.ι.app q.1) hMapImg)
      | refl _ => intros; rfl
      | symm _ _ _ ih => intro hp hq; exact (ih hq hp).symm
      | trans p m q h₁ _ ih₁ ih₂ =>
        intro hp hq
        have hm : cB.ι.app m.1 m.2 = C₀.pt.hom a := by
          have hDesc : ∀ {u v : Σ k : J, FB.obj k}, Relation.EqvGen FB.ColimitTypeRel u v →
              cB.ι.app u.1 u.2 = cB.ι.app v.1 v.2 := by
            intro u v huv
            have hqEq : FB.ιColimitType u.1 u.2 = FB.ιColimitType v.1 v.2 :=
              (FB.ιColimitType_eq_iff _ _).2 huv
            exact congrArg (FB.descColimitType (FB.coconeTypesEquiv.symm cB)) hqEq
          exact (hDesc h₁).symm.trans hp
        exact (ih₁ hp hm).trans (ih₂ hm hq)
    have hxi : xi = liftAt ⟨i, (Φ.obj i).hom xi⟩ hbi :=
      (hUniqueElem i ((Φ.obj i).hom xi) a hbi).choose_spec.2 xi ⟨rfl, rfl⟩
    have hxj : xj = liftAt ⟨j, (Φ.obj j).hom xj⟩ hbj :=
      (hUniqueElem j ((Φ.obj j).hom xj) a hbj).choose_spec.2 xj ⟨rfl, hEq.symm⟩
    rw [hxi, hxj]
    exact hValEq hRel hbi hbj
  refine ⟨{
    desc := fun s ↦ TypeCat.ofHom fun a ↦
      s.ι.app (hSurjA a).choose (hSurjA a).choose_spec.choose
    fac := fun s j ↦ by
      ext x
      exact hCoh s _ x (hSurjA (cA.ι.app j x)).choose_spec.choose_spec
    uniq := fun s m hm ↦ by
      ext a
      let j := (hSurjA a).choose
      let x := (hSurjA a).choose_spec.choose
      have hx : cA.ι.app j x = a := (hSurjA a).choose_spec.choose_spec
      have hmx : m (cA.ι.app j x) = s.ι.app j x := ConcreteCategory.congr_hom (hm j) x
      exact (congrArg (fun z ↦ m z) hx.symm).trans hmx }⟩

/-- For every `0`-small category `J`, `setNerve` has universal colimits of shape `nerve J`. -/
theorem hasUniversalColimitsOfShape_setNerve_of_small (J : Type 1) [SmallCategory J]
    [Small.{0} J] : HasUniversalColimitsOfShape (nerve J) setNerve := by
  have hp := isCartesianFibration_arrowTarget_setNerve
  have hExColim : ∀ d : nerve J ⟶ setNerve, ∃ c, IsInfinityColimit d c := by
    intro d
    obtain ⟨c, hd, hc⟩ := exists_colimitDiagram_setNerve_of_small d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hd⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hExColim).2
    fun α hαCart hq ↦ ?_
  let αNerve : simplicialJoin (nerve J) Δ[0] ⟶ nerve (Arrow SetCat) :=
    α ≫ (arrowNerveIso SetCat).inv
  let Φ : J ⥤ Arrow SetCat := nerveFunctorPreimage (simplicialJoinInl (nerve J) Δ[0] ≫ αNerve)
  have hΦ : simplicialJoinInl (nerve J) Δ[0] ≫ αNerve = nerveMap Φ :=
    (nerveMap_nerveFunctorPreimage _).symm
  obtain ⟨C₀, hC₀⟩ := exists_cocone_nerveCoconeDiagram_eq' Φ αNerve hΦ
  have hαEq : (α : simplicialJoin (nerve J) Δ[0] ⟶ (ihom Δ[1]).obj setNerve) =
      nerveCoconeDiagram C₀ ≫ (arrowNerveIso SetCat).hom := by
    rw [hC₀]; dsimp [αNerve]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hCart' := (isCartesianTransformation_nerveCoconeDiagram_iff C₀).1 (hαEq ▸ hαCart)
  have hqEq : (α ≫ arrowEndpoint setNerve 1 : simplicialJoin (nerve J) Δ[0] ⟶ setNerve) =
      nerveCoconeDiagram (Arrow.rightFunc.mapCocone C₀) := by
    rw [hαEq, Category.assoc, arrowNerveIso_arrowEndpoint_one, nerveCoconeDiagram_nerveMap']
  have hpEq : (α ≫ arrowEndpoint setNerve 0 : simplicialJoin (nerve J) Δ[0] ⟶ setNerve) =
      nerveCoconeDiagram (Arrow.leftFunc.mapCocone C₀) := by
    rw [hαEq, Category.assoc, arrowNerveIso_arrowEndpoint_zero, nerveCoconeDiagram_nerveMap']
  have hq' : IsColimitDiagram (nerveCoconeDiagram (Arrow.rightFunc.mapCocone C₀)) := hqEq ▸ hq
  obtain ⟨hRightColim⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1 hq'
  let downArrow : Arrow SetCat ⥤ Arrow (Type 0) := setDown.mapArrow
  let C₀' : Cocone (Φ ⋙ downArrow) := downArrow.mapCocone C₀
  have hRightColim' : IsColimit (Arrow.rightFunc.mapCocone C₀') :=
    isColimitOfPreserves setDown hRightColim
  have hLegs' (j : J) : IsPullback ((Φ ⋙ downArrow).obj j).hom (C₀'.ι.app j).left
      (C₀'.ι.app j).right C₀'.pt.hom :=
    (hCart'.2 j).map setDown
  obtain ⟨hLeftColim'⟩ := isColimit_leftCocone_of_pullbackLegs_types C₀' hRightColim' hLegs'
  have hLeft : IsColimitDiagram (nerveCoconeDiagram (Arrow.leftFunc.mapCocone C₀)) :=
    (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨isColimitOfReflects setDown hLeftColim'⟩
  exact hpEq.symm ▸ hLeft

/-- `setNerve` has universal colimits of shape `nerve SpanPoset.{1}`. -/
theorem hasUniversalColimitsOfShape_span_setNerve :
    HasUniversalColimitsOfShape (nerve SpanPoset.{1}) setNerve := by
  let : Small.{0} SpanPoset.{1} := small_of_injective ULift.down_injective
  exact hasUniversalColimitsOfShape_setNerve_of_small SpanPoset.{1}

/-- Every diagram `nerve SpanPoset.{1} ⟶ setNerve` admits a colimit diagram in `setNerve`. -/
theorem exists_colimitDiagram_span_setNerve (b : nerve SpanPoset.{1} ⟶ setNerve) :
    ∃ c : simplicialRightCone (nerve SpanPoset.{1}) ⟶ setNerve,
      simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ c = b ∧ IsColimitDiagram c := by
  let : Small.{0} SpanPoset.{1} := small_of_injective ULift.down_injective
  exact exists_colimitDiagram_setNerve_of_small b

/-! #### The subobject classifier `true : PUnit ⟶ Bool` of `setNerve` -/

/-- The ordinary Set monomorphism classifier arrow `true : PUnit ⟶ Bool` in `Type 0`. -/
def setTrueHom : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ true

/-- `setTrueHom` lifted to `Arrow SetCat`. -/
def setTrueArrowObj : Arrow SetCat := Arrow.mk (setUp.map setTrueHom)

/-- `setTrueHom` as an edge of `setNerve`. -/
def setTrueEdge : (Δ[1] : SSet.{1}) ⟶ setNerve :=
  ordEdge (setUp.map setTrueHom)

theorem setTrueEdge_mem_monomorphismArrows :
    setTrueEdge ∈ monomorphismArrows setNerve := by
  rw [setTrueEdge, ordEdge_mem_monomorphismArrows_iff isCartesianFibration_arrowTarget_setNerve,
    mono_setUp_iff]
  intro x y _
  exact Subsingleton.elim x y

private theorem existsUnique_pullbackSquare_to_setTrueArrowObj (a : Arrow SetCat)
    (ha : Mono a.hom) :
    ∃! s : a ⟶ setTrueArrowObj, IsPullback a.hom s.left s.right setTrueArrowObj.hom := by
  classical
  let m : setDown.obj a.left ⟶ setDown.obj a.right := setDown.map a.hom
  have hmInj : Function.Injective m := by
    have ha' : Mono (setUp.map m) := ha
    exact (mono_setUp_iff m).1 ha'
  let top₀ : setDown.obj a.left ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit
  let χ₀ : setDown.obj a.right ⟶ Bool := TypeCat.ofHom fun b ↦ decide (∃ x, m x = b)
  have hw₀ : m ≫ χ₀ = top₀ ≫ setTrueHom := by
    ext x
    change decide (∃ x', m x' = m x) = true
    exact decide_eq_true ⟨x, rfl⟩
  have hPb₀ : IsPullback m top₀ χ₀ setTrueHom := by
    rw [Types.isPullback_iff]
    refine ⟨hw₀, fun x y h ↦ hmInj h.1, fun b u hbu ↦ ?_⟩
    obtain ⟨x, rfl⟩ := of_decide_eq_true hbu
    exact ⟨x, rfl, Subsingleton.elim _ _⟩
  let s₀ : a ⟶ setTrueArrowObj :=
    Arrow.homMk (setUp.map top₀) (setUp.map χ₀) (by
      change setUp.map top₀ ≫ setUp.map setTrueHom = setUp.map m ≫ setUp.map χ₀
      rw [← setUp.map_comp, ← setUp.map_comp, hw₀])
  have hs₀Pb : IsPullback a.hom s₀.left s₀.right setTrueArrowObj.hom :=
    (isPullback_setUp_iff m top₀ χ₀ setTrueHom).2 hPb₀
  refine ⟨s₀, hs₀Pb, fun s hs ↦ ?_⟩
  have hs₀ : IsPullback m (setDown.map s.left) (setDown.map s.right) setTrueHom :=
    hs.map setDown
  have hsp := (Types.isPullback_iff _ _ _ _).1 hs₀
  have hLeft : s.left = s₀.left := by
    apply ULift.ext
    ext x
    exact @Subsingleton.elim PUnit _ _ _
  have hRight : s.right = s₀.right := by
    apply ULift.ext
    ext b
    change (setDown.map s.right) b = decide (∃ x, m x = b)
    by_cases hex : ∃ x, m x = b
    · obtain ⟨x, rfl⟩ := hex
      rw [decide_eq_true ⟨x, rfl⟩]
      exact ConcreteCategory.congr_hom hsp.1 x
    · rw [decide_eq_false hex]
      by_contra hne
      have htrue : (setDown.map s.right) b = true := Bool.eq_true_of_not_eq_false hne
      rcases hsp.2.2 b PUnit.unit htrue with ⟨x, ⟨hxm, -⟩⟩
      exact hex ⟨x, hxm⟩
  ext
  · exact hLeft
  · exact hRight

/-- **`Bool` is a subobject classifier in `setNerve` (`IsSubobjectClassifier`).**
Every monomorphism (injective map) in `setNerve` sits in a unique pullback square over
`true : PUnit ⟶ Bool`, making `arrowClassPullbackVertex setTrueEdge_mem_monomorphismArrows`
final in `arrowClassPullbackSubcategory (monomorphismArrows setNerve)`. -/
theorem isSubobjectClassifier_setNerve_bool :
    IsSubobjectClassifier (nerveVertex (setUp.obj Bool) : setNerve _⦋0⦌) := by
  let S := monomorphismArrows setNerve
  let vTrue := arrowClassPullbackVertex setTrueEdge_mem_monomorphismArrows
  have hS : IsPullbackStableArrowClass S := isPullbackStableArrowClass_monomorphismArrows setNerve
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1
    isCartesianFibration_arrowTarget_setNerve
  refine ⟨setTrueEdge, ComposableArrows.ext₀ rfl, ?_⟩
  rw [classifiesArrowClass_iff setTrueEdge_mem_monomorphismArrows]
  apply SimplicialMap.isHFinal_of_isFinal
  intro n f hf
  let ιFull := (arrowClassFullSubcategory S).ι
  let ιPb := (arrowClassPullbackSubcategory S).ι
  let ιNerve : (arrowClassPullbackSubcategory S : SSet.{1}) ⟶ nerve (Arrow SetCat) :=
    ιPb ≫ ιFull ≫ (arrowNerveIso SetCat).inv
  let f₀ : (∂Δ[n + 1] : SSet.{1}) ⟶ nerve (Arrow SetCat) := f ≫ ιNerve
  have hvTrueNerve : ιNerve.app (op ⦋0⦌) vTrue = nerveVertex setTrueArrowObj := by
    apply (ConcreteCategory.bijective_of_isIso ((arrowNerveIso SetCat).hom.app (op ⦋0⦌))).1
    have h1 : (arrowNerveIso SetCat).hom.app (op ⦋0⦌) (ιNerve.app (op ⦋0⦌) vTrue) = vTrue.1.1 := by
      change ((arrowNerveIso SetCat).inv ≫ (arrowNerveIso SetCat).hom).app (op ⦋0⦌) vTrue.1.1 = vTrue.1.1
      rw [Iso.inv_hom_id]; rfl
    rw [h1]
    apply (arrowVertexEquiv setNerve).injective
    exact (arrowVertexEquiv_arrowClassPullbackVertex setTrueEdge_mem_monomorphismArrows).trans
      (arrowVertexEquiv_arrowNerveIso_vertex setTrueArrowObj).symm
  have hf₀Last : f₀.app (op ⦋0⦌) (boundaryLastVertex n) = nerveVertex setTrueArrowObj := by
    change ιNerve.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex n)) = _
    rw [hf, hvTrueNerve]
  have hVertexMono (w : (∂Δ[n + 1] : SSet.{1}) _⦋0⦌) :
      Mono (nerveEquiv (f₀.app (op ⦋0⦌) w)).hom := by
    let u := f.app (op ⦋0⦌) w
    have huMem : arrowVertexEquiv setNerve u.1.1 ∈ S := arrowVertexEquiv_mem_of_arrowClassPullback u
    let aObj := nerveEquiv (f₀.app (op ⦋0⦌) w)
    have haEq : (arrowNerveIso SetCat).hom.app (op ⦋0⦌) (nerveVertex aObj) = u.1.1 := by
      have hw : nerveVertex aObj = f₀.app (op ⦋0⦌) w := Equiv.symm_apply_apply _ _
      rw [hw]
      change ((arrowNerveIso SetCat).inv ≫ (arrowNerveIso SetCat).hom).app (op ⦋0⦌) u.1.1 = u.1.1
      rw [Iso.inv_hom_id]; rfl
    have hEdgeEq : ordEdge aObj.hom = arrowVertexEquiv setNerve u.1.1 := by
      rw [← haEq]; exact (arrowVertexEquiv_arrowNerveIso_vertex aObj).symm
    exact (ordEdge_mem_monomorphismArrows_iff isCartesianFibration_arrowTarget_setNerve
      aObj.hom).1 (hEdgeEq.symm ▸ huMem)
  have hEdgePb (e : (Δ[1] : SSet.{1}) ⟶ ∂Δ[n + 1]) :
      ∀ {a b : Arrow SetCat} (s : a ⟶ b),
        SSet.yonedaEquiv (e ≫ f₀) = ComposableArrows.mk₁ s →
        IsPullback a.hom s.left s.right b.hom := by
    intro a b s hs
    have hCart : IsLimitDiagram (arrowCoherentSquare (e ≫ f ≫ ιPb ≫ ιFull)) := by
      have hm := (mem_arrowClassPullbackSubcategory_iff hS hPull
        (SSet.yonedaEquiv (e ≫ f)).1).1 (SSet.yonedaEquiv (e ≫ f)).2 (𝟙 _)
      have hSub : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ f)).1 = (e ≫ f) ≫ ιPb := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rw [Category.id_comp, hSub] at hm
      simpa only [Category.assoc] using hm
    have heEq : e ≫ f ≫ ιPb ≫ ιFull = arrowNerveEdge s := by
      have hs' : e ≫ f₀ = ordEdge s :=
        SSet.yonedaEquiv.injective (hs.trans (Equiv.apply_symm_apply _ _).symm)
      calc
        e ≫ f ≫ ιPb ≫ ιFull
          = (e ≫ f₀) ≫ (arrowNerveIso SetCat).hom := by
              dsimp [f₀, ιNerve]
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = arrowNerveEdge s := by rw [hs']; rfl
    rw [heEq, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      isCartesianEdge_arrowNerveEdge_iff] at hCart
    exact hCart
  have hδ0 {a b : Arrow SetCat} (p : a ⟶ b) :
      (nerve (Arrow SetCat)).δ 0 (ComposableArrows.mk₁ p) = nerveVertex b :=
    ComposableArrows.ext₀ rfl
  have hδ1 {a b : Arrow SetCat} (p : a ⟶ b) :
      (nerve (Arrow SetCat)).δ 1 (ComposableArrows.mk₁ p) = nerveVertex a :=
    ComposableArrows.ext₀ rfl
  -- Step 1: Extend `f₀ : ∂Δ[n + 1] ⟶ nerve (Arrow SetCat)` to `g₀ : Δ[n + 1] ⟶ nerve (Arrow SetCat)`.
  have hExtNerve : ∃ g₀ : (Δ[n + 1] : SSet.{1}) ⟶ nerve (Arrow SetCat),
      ∂Δ[n + 1].ι ≫ g₀ = f₀ ∧
      ∀ a : (Δ[1] : SSet.{1}) ⟶ Δ[n + 1],
        IsLimitDiagram (arrowCoherentSquare (a ≫ g₀ ≫ (arrowNerveIso SetCat).hom)) := by
    rcases n with _ | (_ | m)
    · -- `n = 0`: unique classifying pullback square into `setTrueArrowObj`
      let aObj := nerveEquiv (f₀.app (op ⦋0⦌) (boundaryFirstVertex 0))
      have haMono : Mono aObj.hom := hVertexMono (boundaryFirstVertex 0)
      obtain ⟨s, hsPb, -⟩ := existsUnique_pullbackSquare_to_setTrueArrowObj aObj haMono
      let g₀ : (Δ[1] : SSet.{1}) ⟶ nerve (Arrow SetCat) :=
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ s)
      have hg₀ : ∂Δ[1].ι ≫ g₀ = f₀ := by
        apply boundary.hom_ext
        intro (i : Fin 2)
        rw [← Category.assoc, boundary.ι_ι]
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
        change (nerve (Arrow SetCat)).δ i (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ s))) = _
        rw [Equiv.apply_symm_apply]
        fin_cases i
        · change _ = f₀.app (op ⦋0⦌) (SSet.yonedaEquiv (boundary.ι (0 : Fin 2)))
          have hLast : SSet.yonedaEquiv (boundary.ι (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ ∂Δ[1]) =
              boundaryLastVertex 0 := Subtype.ext (by decide)
          rw [hLast, hf₀Last]
          exact ComposableArrows.ext₀ rfl
        · change _ = f₀.app (op ⦋0⦌) (SSet.yonedaEquiv (boundary.ι (1 : Fin 2)))
          have hFirst : SSet.yonedaEquiv (boundary.ι (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ ∂Δ[1]) =
              boundaryFirstVertex 0 := Subtype.ext (by decide)
          rw [hFirst]
          exact (hδ1 s).trans (Equiv.symm_apply_apply nerveEquiv _)
      refine ⟨g₀, hg₀, fun a ↦ ?_⟩
      let : InnerFibration (arrowEndpoint setNerve 1) := arrowTarget_innerFibration
      obtain ⟨φ, rfl⟩ : ∃ φ : ⦋1⦌ ⟶ ⦋1⦌, a = stdSimplex.map φ :=
        ⟨stdSimplex.objEquiv (SSet.yonedaEquiv a), by
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          rw [SSet.yonedaEquiv_map, Equiv.apply_symm_apply]⟩
      by_cases h0 : φ.toOrderHom 0 = 0
      · by_cases h1 : φ.toOrderHom 1 = 0
        · have hConst : stdSimplex.map φ =
              stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ stdSimplex.δ (1 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
            fin_cases j
            · exact h0
            · exact h1
          rw [hConst, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          have hv : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ stdSimplex.δ (1 : Fin 2)) ≫
              g₀ ≫ (arrowNerveIso SetCat).hom =
              SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g₀ ≫ (arrowNerveIso SetCat).hom)) := by
            apply SSet.hom_ext
            rintro ⟨⟨k⟩⟩
            apply ConcreteCategory.hom_ext
            intro x
            have hu : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})).app (op ⦋k⦌) x =
                (Δ[0] : SSet.{1}).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
                  (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1}))) :=
              stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
            have hNat := ConcreteCategory.congr_hom
              ((stdSimplex.δ (1 : Fin 2) ≫ g₀ ≫ (arrowNerveIso SetCat).hom).naturality
                (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op)
              (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hNat ⊢
            rw [hu]
            exact hNat
          rw [hv]
          exact isPCartesianEdge_const _ _
        · have h1' : φ.toOrderHom 1 = 1 := Fin.eq_one_of_ne_zero _ h1
          have hId : stdSimplex.map (φ : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 (Δ[1] : SSet.{1}) := by
            have hφ : φ = 𝟙 ⦋1⦌ := by
              apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
              fin_cases j
              · exact h0
              · exact h1'
            rw [hφ]; exact stdSimplex.map_id ⦋1⦌
          rw [hId, Category.id_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          exact (isCartesianEdge_arrowNerveEdge_iff s).2 hsPb
      · have h0' : φ.toOrderHom 0 = 1 := Fin.eq_one_of_ne_zero _ h0
        have h1' : φ.toOrderHom 1 = 1 := by
          have hle : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (Fin.zero_le 1)
          rw [h0'] at hle
          exact le_antisymm (Fin.le_last _) hle
        have hConst : stdSimplex.map φ =
            stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ stdSimplex.δ (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
          fin_cases j
          · exact h0'
          · exact h1'
        rw [hConst, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
        have hv : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ stdSimplex.δ (0 : Fin 2)) ≫
            g₀ ≫ (arrowNerveIso SetCat).hom =
            SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g₀ ≫ (arrowNerveIso SetCat).hom)) := by
          apply SSet.hom_ext
          rintro ⟨⟨k⟩⟩
          apply ConcreteCategory.hom_ext
          intro x
          have hu : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})).app (op ⦋k⦌) x =
              (Δ[0] : SSet.{1}).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
                (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1}))) :=
            stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
          have hNat := ConcreteCategory.congr_hom
            ((stdSimplex.δ (0 : Fin 2) ≫ g₀ ≫ (arrowNerveIso SetCat).hom).naturality
              (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hNat ⊢
          rw [hu]
          exact hNat
        rw [hv]
        exact isPCartesianEdge_const _ _
    · -- `n = 1`: uniqueness of the pullback square into `setTrueArrowObj` makes the triangle commute
      have v (i : Fin 3) (j : Fin 2) : (nerve (Arrow SetCat)).δ j
          (SSet.yonedaEquiv (boundary.ι i ≫ f₀)) =
          f₀.app _ (SSet.yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i)) :=
        (stdSimplex.yonedaEquiv_δ_comp _ j).symm.trans (by rw [← Category.assoc, SSet.yonedaEquiv_comp])
      obtain ⟨a, b, p, hp⟩ :=
        ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ f₀))
      obtain ⟨b', c, q, hq⟩ :=
        ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ f₀))
      obtain ⟨a', c', r, hr⟩ :=
        ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ f₀))
      have hb : b = b' := by
        have e₁ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι.{1} (2 : Fin 3)) =
            SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (0 : Fin 3)) :=
          Subtype.ext (by decide)
        have h := (v 2 0).trans ((congrArg (f₀.app _) e₁).trans (v 0 1).symm)
        rw [hp, hq, hδ0, hδ1] at h
        exact nerveEquiv.symm.injective h
      have ha : a = a' := by
        have e₀ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι.{1} (2 : Fin 3)) =
            SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (1 : Fin 3)) :=
          Subtype.ext (by decide)
        have h := (v 2 1).trans ((congrArg (f₀.app _) e₀).trans (v 1 1).symm)
        rw [hp, hr, hδ1, hδ1] at h
        exact nerveEquiv.symm.injective h
      have hc : c = c' := by
        have e₂ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι.{1} (0 : Fin 3)) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (1 : Fin 3)) :=
          Subtype.ext (by decide)
        have h := (v 0 0).trans ((congrArg (f₀.app _) e₂).trans (v 1 0).symm)
        rw [hq, hr, hδ0, hδ0] at h
        exact nerveEquiv.symm.injective h
      subst hb ha hc
      have hcTrue : c = setTrueArrowObj := by
        have last : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι.{1} (0 : Fin 3)) =
            boundaryLastVertex 1 := Subtype.ext (by decide)
        have h := (v 0 0).trans (congrArg (f₀.app _) last)
        rw [hq, hδ0, hf₀Last] at h
        exact nerveEquiv.symm.injective h
      subst hcTrue
      have haMono : Mono a.hom := by
        have first : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι.{1} (2 : Fin 3)) =
            boundaryFirstVertex 1 := Subtype.ext (by decide)
        have h := (v 2 1).trans (congrArg (f₀.app _) first)
        rw [hp, hδ1] at h
        have hm := hVertexMono (boundaryFirstVertex 1)
        rw [← h] at hm
        have haEq : nerveEquiv (nerveVertex a) = a := Equiv.apply_symm_apply nerveEquiv a
        exact haEq ▸ hm
      have hpPb : IsPullback a.hom p.left p.right b.hom := hEdgePb (boundary.ι 2) p hp
      have hqPb : IsPullback b.hom q.left q.right setTrueArrowObj.hom :=
        hEdgePb (boundary.ι 0) q hq
      have hrPb : IsPullback a.hom r.left r.right setTrueArrowObj.hom :=
        hEdgePb (boundary.ι 1) r hr
      have hpqPb : IsPullback a.hom (p ≫ q).left (p ≫ q).right setTrueArrowObj.hom :=
        IsPullback.paste_vert hpPb hqPb
      obtain ⟨_, -, hUniq⟩ := existsUnique_pullbackSquare_to_setTrueArrowObj a haMono
      have hpqEq : p ≫ q = r := (hUniq (p ≫ q) hpqPb).trans (hUniq r hrPb).symm
      let g₀ : (Δ[2] : SSet.{1}) ⟶ nerve (Arrow SetCat) :=
        SSet.yonedaEquiv.symm (ComposableArrows.mk₂ p q)
      have hg₀ : ∂Δ[2].ι ≫ g₀ = f₀ := by
        apply boundary.hom_ext
        intro (i : Fin 3)
        rw [← Category.assoc, boundary.ι_ι]
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp]
        change (nerve (Arrow SetCat)).δ i (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₂ p q))) = _
        rw [Equiv.apply_symm_apply]
        fin_cases i
        · exact (nerve.δ₀_mk₂_eq p q).trans hq.symm
        · exact (nerve.δ₁_mk₂_eq p q).trans ((congrArg ComposableArrows.mk₁ hpqEq).trans hr.symm)
        · exact (nerve.δ₂_mk₂_eq p q).trans hp.symm
      refine ⟨g₀, hg₀, fun a' ↦ ?_⟩
      have hMem : SSet.yonedaEquiv a' ∈ (boundary.{1} 2).obj (op ⦋1⦌) := by
        rw [boundary_obj_eq_univ 1 2 (by omega)]; trivial
      let aBnd : (Δ[1] : SSet.{1}) ⟶ ∂Δ[2] :=
        SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv a', hMem⟩
      have haBnd : aBnd ≫ ∂Δ[2].ι = a' := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [← haBnd, Category.assoc, ← Category.assoc ∂Δ[2].ι, hg₀]
      have hm := (mem_arrowClassPullbackSubcategory_iff hS hPull
        (SSet.yonedaEquiv (aBnd ≫ f)).1).1 (SSet.yonedaEquiv (aBnd ≫ f)).2 (𝟙 _)
      have hSub : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (aBnd ≫ f)).1 = (aBnd ≫ f) ≫ ιPb := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rw [Category.id_comp, hSub] at hm
      have hAssoc : aBnd ≫ f₀ ≫ (arrowNerveIso SetCat).hom =
          ((aBnd ≫ f) ≫ ιPb) ≫ ιFull := by
        dsimp [f₀, ιNerve]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rwa [hAssoc]
    · -- `n = m + 2`: `nerve (Arrow SetCat)` is `2`-coskeletal and all `1`-simplices lie in `∂Δ[m + 3]`
      obtain ⟨g₀, hg₀⟩ := exists_extension_boundary_nerve (m + 2) (by omega) f₀
      refine ⟨g₀, hg₀, fun a' ↦ ?_⟩
      have hMem : SSet.yonedaEquiv a' ∈ (boundary.{1} (m + 3)).obj (op ⦋1⦌) := by
        rw [boundary_obj_eq_univ 1 (m + 3) (by omega)]; trivial
      let aBnd : (Δ[1] : SSet.{1}) ⟶ ∂Δ[m + 3] :=
        SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv a', hMem⟩
      have haBnd : aBnd ≫ ∂Δ[m + 3].ι = a' := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [← haBnd, Category.assoc, ← Category.assoc ∂Δ[m + 3].ι, hg₀]
      have hm := (mem_arrowClassPullbackSubcategory_iff hS hPull
        (SSet.yonedaEquiv (aBnd ≫ f)).1).1 (SSet.yonedaEquiv (aBnd ≫ f)).2 (𝟙 _)
      have hSub : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (aBnd ≫ f)).1 = (aBnd ≫ f) ≫ ιPb := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rw [Category.id_comp, hSub] at hm
      have hAssoc : aBnd ≫ f₀ ≫ (arrowNerveIso SetCat).hom =
          ((aBnd ≫ f) ≫ ιPb) ≫ ιFull := by
        dsimp [f₀, ιNerve]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rwa [hAssoc]
  obtain ⟨g₀, hg₀, hg₀Cart⟩ := hExtNerve
  let gO : (Δ[n + 1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj setNerve :=
    g₀ ≫ (arrowNerveIso SetCat).hom
  -- Step 2: Every vertex of `Δ[n + 1]` lies in `∂Δ[n + 1]`, so `gO` lifts to `arrowClassPullbackSubcategory S`.
  have hRangeFull : Subcomplex.range gO ≤ arrowClassFullSubcategory S := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hMem0 : x ∈ (boundary.{1} (n + 1)).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial
    have hxEq : gO.app (op ⦋0⦌) x = (f.app (op ⦋0⦌) ⟨x, hMem0⟩).1.1 := by
      change (∂Δ[n + 1].ι ≫ g₀ ≫ (arrowNerveIso SetCat).hom).app (op ⦋0⦌) ⟨x, hMem0⟩ = _
      rw [← Category.assoc, hg₀]
      change (f ≫ ιPb ≫ ιFull ≫ (arrowNerveIso SetCat).inv ≫ (arrowNerveIso SetCat).hom).app
        (op ⦋0⦌) ⟨x, hMem0⟩ = _
      rw [Iso.inv_hom_id, Category.comp_id]; rfl
    rw [hxEq]
    exact arrowVertexEquiv_mem_of_arrowClassPullback (f.app (op ⦋0⦌) ⟨x, hMem0⟩)
  let gFull : (Δ[n + 1] : SSet.{1}) ⟶ arrowClassFullSubcategory S :=
    Subcomplex.lift gO hRangeFull
  have hgFull : gFull ≫ ιFull = gO := Subcomplex.lift_ι gO hRangeFull
  have hRangePb : Subcomplex.range gFull ≤ arrowClassPullbackSubcategory S := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    refine (mem_arrowClassPullbackSubcategory_iff hS hPull (SSet.yonedaEquiv gFull)).2 fun a ↦ ?_
    have hEqFull : SSet.yonedaEquiv.symm (SSet.yonedaEquiv gFull) ≫ ιFull = gO := by
      rw [Equiv.symm_apply_apply]; exact hgFull
    rw [hEqFull]
    exact hg₀Cart a
  let g : (Δ[n + 1] : SSet.{1}) ⟶ arrowClassPullbackSubcategory S :=
    Subcomplex.lift gFull hRangePb
  have hg : g ≫ ιPb = gFull := Subcomplex.lift_ι gFull hRangePb
  refine ⟨g, ?_⟩
  apply (cancel_mono ιPb).1
  apply (cancel_mono ιFull).1
  apply (cancel_mono (arrowNerveIso SetCat).inv).1
  change ∂Δ[n + 1].ι ≫ ((g ≫ ιPb) ≫ ιFull) ≫ (arrowNerveIso SetCat).inv = f₀
  rw [hg, hgFull]
  dsimp [gO]
  rw [Category.assoc g₀, Iso.hom_inv_id, Category.comp_id]
  exact hg₀

/-! ### 3. Moving positive witness: pushout of the subset-arrow span in `setNerve` -/

/-- Central base `{0}` in `Fin 3`, with empty subset `∅`. -/
abbrev SubsetBaseZero : Type 0 := { x : Fin 3 // x = 0 }
abbrev SubsetSubZero : Type 0 := { _x : Fin 3 // False }

/-- Left base `{0, 1}` in `Fin 3`, with subset `{1}`. -/
abbrev SubsetBaseLeft : Type 0 := { x : Fin 3 // x = 0 ∨ x = 1 }
abbrev SubsetSubLeft : Type 0 := { x : Fin 3 // x = 1 }

/-- Right base `{0, 2}` in `Fin 3`, with subset `{2}`. -/
abbrev SubsetBaseRight : Type 0 := { x : Fin 3 // x = 0 ∨ x = 2 }
abbrev SubsetSubRight : Type 0 := { x : Fin 3 // x = 2 }

/-- Pushout base `{0, 1, 2}` (`Fin 3`), with pushout subset `{1, 2}`. -/
abbrev SubsetBasePush : Type 0 := Fin 3
abbrev SubsetSubPush : Type 0 := { x : Fin 3 // x = 1 ∨ x = 2 }

/-- The four inclusion arrows `∅ ↪ {0}`, `{1} ↪ {0, 1}`, `{2} ↪ {0, 2}`, `{1, 2} ↪ {0, 1, 2}`. -/
def subsetIncZero : SubsetSubZero ⟶ SubsetBaseZero := TypeCat.ofHom fun x ↦ x.2.elim
def subsetIncLeft : SubsetSubLeft ⟶ SubsetBaseLeft := TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, Or.inr hx⟩
def subsetIncRight : SubsetSubRight ⟶ SubsetBaseRight := TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, Or.inr hx⟩
def subsetIncPush : SubsetSubPush ⟶ SubsetBasePush := TypeCat.ofHom Subtype.val

private def subsetSpanObj (p : Fin 2 × Fin 2) : Arrow (Type 0) :=
  match p with
  | (0, 0) => Arrow.mk subsetIncZero
  | (1, 0) => Arrow.mk subsetIncLeft
  | (0, 1) => Arrow.mk subsetIncRight
  | (1, 1) => Arrow.mk subsetIncPush

private def subsetZeroToLeft : Arrow.mk subsetIncZero ⟶ Arrow.mk subsetIncLeft :=
  Arrow.homMk (TypeCat.ofHom fun x ↦ x.2.elim)
    (TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, Or.inl hx⟩) (by ext x; exact x.2.elim)

private def subsetZeroToRight : Arrow.mk subsetIncZero ⟶ Arrow.mk subsetIncRight :=
  Arrow.homMk (TypeCat.ofHom fun x ↦ x.2.elim)
    (TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, Or.inl hx⟩) (by ext x; exact x.2.elim)

private def subsetZeroToPush : Arrow.mk subsetIncZero ⟶ Arrow.mk subsetIncPush :=
  Arrow.homMk (TypeCat.ofHom fun x ↦ x.2.elim)
    (TypeCat.ofHom Subtype.val) (by ext x; exact x.2.elim)

private def subsetLeftToPush : Arrow.mk subsetIncLeft ⟶ Arrow.mk subsetIncPush :=
  Arrow.homMk (TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, Or.inl hx⟩)
    (TypeCat.ofHom Subtype.val) rfl

private def subsetRightToPush : Arrow.mk subsetIncRight ⟶ Arrow.mk subsetIncPush :=
  Arrow.homMk (TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, Or.inr hx⟩)
    (TypeCat.ofHom Subtype.val) rfl

/-- The subset-arrow square functor `SquarePoset.{1} ⥤ Arrow (Type 0)` whose restriction to
`SpanPoset.{1}` is the subset-arrow span and whose `(1, 1)` apex is `{1, 2} ↪ {0, 1, 2}`. -/
def subsetSquareDiagramTypes : SquarePoset.{1} ⥤ Arrow (Type 0) where
  obj p := subsetSpanObj p.down
  map {p q} h :=
    match p, q, ulift_le h with
    | ⟨(0, 0)⟩, ⟨(0, 0)⟩, _ => 𝟙 _
    | ⟨(0, 0)⟩, ⟨(1, 0)⟩, _ => subsetZeroToLeft
    | ⟨(0, 0)⟩, ⟨(0, 1)⟩, _ => subsetZeroToRight
    | ⟨(0, 0)⟩, ⟨(1, 1)⟩, _ => subsetZeroToPush
    | ⟨(1, 0)⟩, ⟨(1, 0)⟩, _ => 𝟙 _
    | ⟨(1, 0)⟩, ⟨(1, 1)⟩, _ => subsetLeftToPush
    | ⟨(0, 1)⟩, ⟨(0, 1)⟩, _ => 𝟙 _
    | ⟨(0, 1)⟩, ⟨(1, 1)⟩, _ => subsetRightToPush
    | ⟨(1, 1)⟩, ⟨(1, 1)⟩, _ => 𝟙 _
    | ⟨(1, 0)⟩, ⟨(0, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 0)⟩, ⟨(0, 1)⟩, hle => absurd hle (by decide)
    | ⟨(0, 1)⟩, ⟨(0, 0)⟩, hle => absurd hle (by decide)
    | ⟨(0, 1)⟩, ⟨(1, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 1)⟩, ⟨(0, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 1)⟩, ⟨(1, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 1)⟩, ⟨(0, 1)⟩, hle => absurd hle (by decide)
  map_id p := by
    rcases p with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_comp {p q r} h₁ h₂ := by
    rcases p with ⟨⟨a₁, b₁⟩⟩
    rcases q with ⟨⟨a₂, b₂⟩⟩
    rcases r with ⟨⟨a₃, b₃⟩⟩
    have hle₁ : (a₁, b₁) ≤ (a₂, b₂) := ulift_le h₁
    have hle₂ : (a₂, b₂) ≤ (a₃, b₃) := ulift_le h₂
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      fin_cases a₃ <;> fin_cases b₃
    all_goals dsimp at h₁ h₂ hle₁ hle₂ ⊢
    all_goals try exact (fin2_le_false (Prod.le_def.1 hle₁).1).elim
    all_goals try exact (fin2_le_false (Prod.le_def.1 hle₁).2).elim
    all_goals try exact (fin2_le_false (Prod.le_def.1 hle₂).1).elim
    all_goals try exact (fin2_le_false (Prod.le_def.1 hle₂).2).elim
    all_goals
      apply Arrow.hom_ext <;>
        (ext x; first | rfl | (rcases x with ⟨_, hv⟩; exact False.elim hv))

/-- The subset-arrow span diagram `SpanPoset.{1} ⥤ Arrow (Type 0)`. -/
def subsetSpanDiagramTypes : SpanPoset.{1} ⥤ Arrow (Type 0) :=
  spanInSquare.{1} ⋙ subsetSquareDiagramTypes

/-- The pushout cocone of `subsetSpanDiagramTypes` with apex `{1, 2} ↪ {0, 1, 2}`. -/
def subsetSpanCoconeTypes : Cocone subsetSpanDiagramTypes :=
  subsetSquareDiagramTypes.mapCocone univSquareCocone.{1}

/-- The subset-arrow span cocone lifted to `Arrow SetCat`. -/
def subsetSpanCocone : Cocone (subsetSpanDiagramTypes ⋙ setUp.mapArrow) :=
  setUp.mapArrow.mapCocone subsetSpanCoconeTypes

/-- The simplicial cone `simplicialRightCone (nerve SpanPoset.{1}) ⟶ Fun(Δ¹, setNerve)` for the
subset-arrow span pushout. -/
def subsetSpanTransformation :
    simplicialRightCone (nerve SpanPoset.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj setNerve :=
  nerveCoconeDiagram subsetSpanCocone ≫ (arrowNerveIso SetCat).hom

/-- `subsetSpanTransformation` is a colimit diagram in `Fun(Δ¹, setNerve)`. -/
theorem isColimitDiagram_subsetSpanTransformation :
    IsColimitDiagram subsetSpanTransformation := by
  refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{1}))
    subsetSpanTransformation fun _ ↦ exists_colimitDiagram_span_setNerve _).2 fun s ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · change IsColimitDiagram (subsetSpanTransformation ≫ arrowEndpoint setNerve 0)
    unfold subsetSpanTransformation
    rw [Category.assoc, arrowNerveIso_arrowEndpoint_zero, nerveCoconeDiagram_nerveMap',
      isColimitDiagram_nerveCoconeDiagram_iff]
    let c₀ := Arrow.leftFunc.mapCocone subsetSpanCoconeTypes
    have hc₀ : IsColimit c₀ :=
      { desc := fun s ↦ TypeCat.ofHom fun z : SubsetSubPush ↦
          match z with
          | ⟨1, _⟩ => s.ι.app spanHorizontal ⟨1, rfl⟩
          | ⟨2, _⟩ => s.ι.app spanVertical ⟨2, rfl⟩
        fac := fun s p ↦ by
          rcases p with ⟨⟨⟨a, b⟩, hp⟩⟩
          fin_cases a <;> fin_cases b
          · ext (x : SubsetSubZero); exact x.2.elim
          · ext (z : SubsetSubRight)
            obtain ⟨x, hx⟩ := z; subst hx; rfl
          · ext (z : SubsetSubLeft)
            obtain ⟨x, hx⟩ := z; subst hx; rfl
          · exact absurd rfl hp
        uniq := fun s m hm ↦ by
          ext (z : SubsetSubPush)
          obtain ⟨x, hx⟩ := z
          rcases hx with rfl | rfl
          · exact ConcreteCategory.congr_hom (hm spanHorizontal) ⟨1, rfl⟩
          · exact ConcreteCategory.congr_hom (hm spanVertical) ⟨2, rfl⟩ }
    exact ⟨isColimitOfPreserves setUp hc₀⟩
  · change IsColimitDiagram (subsetSpanTransformation ≫ arrowEndpoint setNerve 1)
    unfold subsetSpanTransformation
    rw [Category.assoc, arrowNerveIso_arrowEndpoint_one, nerveCoconeDiagram_nerveMap',
      isColimitDiagram_nerveCoconeDiagram_iff]
    let c₁ := Arrow.rightFunc.mapCocone subsetSpanCoconeTypes
    have hc₁ : IsColimit c₁ :=
      { desc := fun s ↦ TypeCat.ofHom fun (x : Fin 3) ↦
          match x with
          | 0 => s.ι.app spanZero (⟨0, rfl⟩ : SubsetBaseZero)
          | 1 => s.ι.app spanHorizontal (⟨1, Or.inr rfl⟩ : SubsetBaseLeft)
          | 2 => s.ι.app spanVertical (⟨2, Or.inr rfl⟩ : SubsetBaseRight)
        fac := fun s p ↦ by
          rcases p with ⟨⟨⟨a, b⟩, hp⟩⟩
          fin_cases a <;> fin_cases b
          · ext (z : SubsetBaseZero)
            obtain ⟨x, hx⟩ := z; subst hx; rfl
          · ext (z : SubsetBaseRight)
            obtain ⟨x, hx⟩ := z
            rcases hx with rfl | rfl
            · exact (ConcreteCategory.congr_hom (s.w spanToVertical) (⟨0, rfl⟩ : SubsetBaseZero)).symm
            · rfl
          · ext (z : SubsetBaseLeft)
            obtain ⟨x, hx⟩ := z
            rcases hx with rfl | rfl
            · exact (ConcreteCategory.congr_hom (s.w spanToHorizontal) (⟨0, rfl⟩ : SubsetBaseZero)).symm
            · rfl
          · exact absurd rfl hp
        uniq := fun s m hm ↦ by
          ext (x : Fin 3)
          fin_cases x
          · exact ConcreteCategory.congr_hom (hm spanZero) (⟨0, rfl⟩ : SubsetBaseZero)
          · exact ConcreteCategory.congr_hom (hm spanHorizontal) (⟨1, Or.inr rfl⟩ : SubsetBaseLeft)
          · exact ConcreteCategory.congr_hom (hm spanVertical) (⟨2, Or.inr rfl⟩ : SubsetBaseRight) }
    exact ⟨isColimitOfPreserves setUp hc₁⟩

/-- All three vertex arrows of the subset-arrow span lie in `monomorphismArrows setNerve`. -/
theorem subsetSpan_vertices_mem_monomorphismArrows :
    ∀ k : (nerve SpanPoset.{1}) _⦋0⦌,
      arrowVertexEquiv setNerve
        ((simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫
          subsetSpanTransformation).app (op ⦋0⦌) k) ∈
        monomorphismArrows setNerve := by
  intro k
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective k
  have hBase : (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ subsetSpanTransformation :
      nerve SpanPoset.{1} ⟶ (ihom Δ[1]).obj setNerve) =
      nerveMap (subsetSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom := by
    unfold subsetSpanTransformation
    change simplicialJoinInl _ _ ≫ nerveCoconeDiagram subsetSpanCocone ≫ _ = _
    rw [nerveCoconeDiagram_inl_assoc]
  let fObj := (subsetSpanDiagramTypes ⋙ setUp.mapArrow).obj p
  have hv : arrowVertexEquiv setNerve
      ((simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫
        subsetSpanTransformation).app (op ⦋0⦌) (nerveEquiv.symm p)) =
      ordEdge fObj.hom := by
    have h1 : ((simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫
        subsetSpanTransformation).app (op ⦋0⦌) (nerveEquiv.symm p)) =
        (arrowNerveIso SetCat).hom.app (op ⦋0⦌) (nerveVertex fObj) := by
      have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hBase (op ⦋0⦌)) (nerveEquiv.symm p)
      have hm0 : (nerveMap (subsetSpanDiagramTypes ⋙ setUp.mapArrow)).app (op ⦋0⦌)
          (nerveEquiv.symm p) = nerveVertex fObj := ComposableArrows.ext₀ rfl
      exact hApp.trans (congrArg ((arrowNerveIso SetCat).hom.app (op ⦋0⦌)) hm0)
    exact (congrArg (arrowVertexEquiv setNerve) h1).trans
      (arrowVertexEquiv_arrowNerveIso_vertex fObj)
  rw [hv, ordEdge_mem_monomorphismArrows_iff isCartesianFibration_arrowTarget_setNerve]
  rcases p with ⟨⟨⟨a, b⟩, hp⟩⟩
  fin_cases a <;> fin_cases b
  · exact (mono_setUp_iff subsetIncZero).2 fun x ↦ x.2.elim
  · exact (mono_setUp_iff subsetIncRight).2 fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (Subtype.val : SubsetBaseRight → Fin 3) h)
  · exact (mono_setUp_iff subsetIncLeft).2 fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (Subtype.val : SubsetBaseLeft → Fin 3) h)
  · exact absurd rfl hp

/-- Both incoming span squares `(∅ ↪ {0}) ⟶ ({1} ↪ {0, 1})` and `(∅ ↪ {0}) ⟶ ({2} ↪ {0, 2})` are
pullback squares, so the base diagram of `subsetSpanTransformation` is Cartesian. -/
theorem isCartesianTransformation_subsetSpanBase :
    IsCartesianTransformation
      (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ subsetSpanTransformation) := by
  have hBase : (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ subsetSpanTransformation :
      nerve SpanPoset.{1} ⟶ (ihom Δ[1]).obj setNerve) =
      nerveMap (subsetSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom := by
    unfold subsetSpanTransformation
    change simplicialJoinInl _ _ ≫ nerveCoconeDiagram subsetSpanCocone ≫ _ = _
    rw [nerveCoconeDiagram_inl_assoc]
  rw [show IsCartesianTransformation
      (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ subsetSpanTransformation) ↔
    IsCartesianTransformation
      (nerveMap (subsetSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom) from
    congrArg IsCartesianTransformation hBase ▸ Iff.rfl]
  rw [isCartesianTransformation_nerveMap_iff]
  intro p q m
  apply (isPullback_setUp_iff _ _ _ _).2
  rcases p with ⟨⟨⟨a₁, b₁⟩, hp⟩⟩
  rcases q with ⟨⟨⟨a₂, b₂⟩, hq⟩⟩
  have hle : (a₁, b₁) ≤ (a₂, b₂) := ulift_le m
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
  all_goals dsimp at hp hq m hle ⊢
  all_goals try exact absurd rfl hp
  all_goals try exact absurd rfl hq
  all_goals try exact (fin2_le_false (Prod.le_def.1 hle).1).elim
  all_goals try exact (fin2_le_false (Prod.le_def.1 hle).2).elim
  · obtain rfl : hp = hq := Subsingleton.elim _ _
    obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
    rw [subsetSpanDiagramTypes.map_id]; exact IsPullback.of_vert_isIso ⟨rfl⟩
  · -- `(∅ ↪ {0}) ⟶ ({2} ↪ {0, 2})`
    rw [Types.isPullback_iff]
    refine ⟨by ext x; exact x.2.elim, fun x ↦ x.2.elim, ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hEq
    have hVal : x = y := congrArg (Subtype.val : SubsetBaseRight → Fin 3) hEq
    subst hx hy
    exact absurd hVal (by decide)
  · -- `(∅ ↪ {0}) ⟶ ({1} ↪ {0, 1})`
    rw [Types.isPullback_iff]
    refine ⟨by ext x; exact x.2.elim, fun x ↦ x.2.elim, ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hEq
    have hVal : x = y := congrArg (Subtype.val : SubsetBaseLeft → Fin 3) hEq
    subst hx hy
    exact absurd hVal (by decide)
  · obtain rfl : hp = hq := Subsingleton.elim _ _
    obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
    rw [subsetSpanDiagramTypes.map_id]; exact IsPullback.of_vert_isIso ⟨rfl⟩
  · obtain rfl : hp = hq := Subsingleton.elim _ _
    obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
    rw [subsetSpanDiagramTypes.map_id]; exact IsPullback.of_vert_isIso ⟨rfl⟩

/-- **Direct test of `exists_cartesianRightCone_of_classifyingObject`**: the subset-arrow span in
`setNerve` extends to an actual right cone in `arrowClassPullbackSubcategory (monomorphismArrows setNerve)`
whose apex classifies monomorphisms over `Bool` and whose projection to `Fun(Δ¹, setNerve)` is Cartesian. -/
theorem exists_cartesianRightCone_subsetSpan :
    ∃ (v : (arrowClassPullbackSubcategory (monomorphismArrows setNerve) : SSet.{1}) _⦋0⦌)
      (c : simplicialRightCone (nerve SpanPoset.{1}) ⟶
        arrowClassPullbackSubcategory (monomorphismArrows setNerve)),
      SimplicialMap.IsHFinal v ∧
      simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ c ≫
        (arrowClassPullbackSubcategory (monomorphismArrows setNerve)).ι ≫
        (arrowClassFullSubcategory (monomorphismArrows setNerve)).ι =
        simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ subsetSpanTransformation ∧
      simplicialRightConePoint.app (nerve SpanPoset.{1}) ≫ c = SSet.const v ∧
      IsCartesianTransformation
        (c ≫ (arrowClassPullbackSubcategory (monomorphismArrows setNerve)).ι ≫
          (arrowClassFullSubcategory (monomorphismArrows setNerve)).ι) :=
  exists_cartesianRightCone_of_classifyingObject
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 isCartesianFibration_arrowTarget_setNerve)
    (isPullbackStableArrowClass_monomorphismArrows setNerve)
    isSubobjectClassifier_setNerve_bool
    (show nerve SpanPoset.{1} ⟶ (ihom Δ[1]).obj setNerve from
      simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ subsetSpanTransformation)
    subsetSpan_vertices_mem_monomorphismArrows
    isCartesianTransformation_subsetSpanBase

/-- **Moving positive test of `isCartesianTransformation_of_classifyingObject`**: from the ordinary
Set monomorphism classifier `Bool` and universal span colimits in `setNerve`, the pushout cone
`subsetSpanTransformation` into `{1, 2} ↪ {0, 1, 2}` is a Cartesian transformation. -/
theorem isCartesianTransformation_subsetSpanTransformation :
    IsCartesianTransformation subsetSpanTransformation :=
  isCartesianTransformation_of_classifyingObject
    hasUniversalColimitsOfShape_span_setNerve
    exists_colimitDiagram_span_setNerve
    (isPullbackStableArrowClass_monomorphismArrows setNerve)
    isSubobjectClassifier_setNerve_bool
    isColimitDiagram_subsetSpanTransformation
    subsetSpan_vertices_mem_monomorphismArrows
    isCartesianTransformation_subsetSpanBase

/-- Reading off the three cocone legs from `isCartesianTransformation_subsetSpanTransformation`
confirms that `(∅ ↪ {0}) ⟶ ({1, 2} ↪ {0, 1, 2})`, `({1} ↪ {0, 1}) ⟶ ({1, 2} ↪ {0, 1, 2})`, and
`({2} ↪ {0, 2}) ⟶ ({1, 2} ↪ {0, 1, 2})` are all genuine pullback squares in `Type 0`. -/
theorem subsetSpanOutgoingLegs_arePullbacks :
    ∀ p : SpanPoset.{1},
      IsPullback (subsetSpanDiagramTypes.obj p).hom
        (subsetSpanCoconeTypes.ι.app p).left
        (subsetSpanCoconeTypes.ι.app p).right
        subsetSpanCoconeTypes.pt.hom := by
  have hLegs := ((isCartesianTransformation_nerveCoconeDiagram_iff subsetSpanCocone).1
    isCartesianTransformation_subsetSpanTransformation).2
  intro p
  exact (hLegs p).map setDown

/-! ### 4. Moving negative control: the finite XOR `2`-sheeted cover span in `setNerve` -/

/-- Central `2`-sheeted cover `Prod.fst : Bool × Bool ⟶ Bool` in `Type 0`. -/
def xorCentralHom : Bool × Bool ⟶ Bool := TypeCat.ofHom Prod.fst

/-- Side `2`-sheeted cover `Bool ⟶ PUnit` over the singleton in `Type 0`. -/
def xorSideHom : Bool ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit

private def xorSquareObj (p : Fin 2 × Fin 2) : Arrow (Type 0) :=
  match p with
  | (0, 0) => Arrow.mk xorCentralHom
  | (1, 0) => Arrow.mk xorSideHom
  | (0, 1) => Arrow.mk xorSideHom
  | (1, 1) => Arrow.mk (𝟙 PUnit)

private def xorZeroToLeft : Arrow.mk xorCentralHom ⟶ Arrow.mk xorSideHom :=
  Arrow.homMk (TypeCat.ofHom Prod.snd) (TypeCat.ofHom fun _ ↦ PUnit.unit) rfl

private def xorZeroToRight : Arrow.mk xorCentralHom ⟶ Arrow.mk xorSideHom :=
  Arrow.homMk (TypeCat.ofHom fun x : Bool × Bool ↦ xor x.1 x.2)
    (TypeCat.ofHom fun _ ↦ PUnit.unit) rfl

private def xorZeroToApex : Arrow.mk xorCentralHom ⟶ Arrow.mk (𝟙 PUnit) :=
  Arrow.homMk (TypeCat.ofHom fun _ ↦ PUnit.unit) (TypeCat.ofHom fun _ ↦ PUnit.unit) rfl

private def xorSideToApex : Arrow.mk xorSideHom ⟶ Arrow.mk (𝟙 PUnit) :=
  Arrow.homMk (TypeCat.ofHom fun _ ↦ PUnit.unit) (𝟙 PUnit) rfl

/-- The finite XOR cover pushout square `SquarePoset.{1} ⥤ Arrow (Type 0)`:
left top map `(b, a) ↦ a`, right top map `(b, a) ↦ xor b a`, pushout apex `𝟙 PUnit`. -/
def xorCoverSquareFunctorTypes : SquarePoset.{1} ⥤ Arrow (Type 0) where
  obj p := xorSquareObj p.down
  map {p q} h :=
    match p, q, ulift_le h with
    | ⟨(0, 0)⟩, ⟨(0, 0)⟩, _ => 𝟙 _
    | ⟨(0, 0)⟩, ⟨(1, 0)⟩, _ => xorZeroToLeft
    | ⟨(0, 0)⟩, ⟨(0, 1)⟩, _ => xorZeroToRight
    | ⟨(0, 0)⟩, ⟨(1, 1)⟩, _ => xorZeroToApex
    | ⟨(1, 0)⟩, ⟨(1, 0)⟩, _ => 𝟙 _
    | ⟨(1, 0)⟩, ⟨(1, 1)⟩, _ => xorSideToApex
    | ⟨(0, 1)⟩, ⟨(0, 1)⟩, _ => 𝟙 _
    | ⟨(0, 1)⟩, ⟨(1, 1)⟩, _ => xorSideToApex
    | ⟨(1, 1)⟩, ⟨(1, 1)⟩, _ => 𝟙 _
    | ⟨(1, 0)⟩, ⟨(0, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 0)⟩, ⟨(0, 1)⟩, hle => absurd hle (by decide)
    | ⟨(0, 1)⟩, ⟨(0, 0)⟩, hle => absurd hle (by decide)
    | ⟨(0, 1)⟩, ⟨(1, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 1)⟩, ⟨(0, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 1)⟩, ⟨(1, 0)⟩, hle => absurd hle (by decide)
    | ⟨(1, 1)⟩, ⟨(0, 1)⟩, hle => absurd hle (by decide)
  map_id p := by
    rcases p with ⟨⟨a, b⟩⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_comp {p q r} h₁ h₂ := by
    rcases p with ⟨⟨a₁, b₁⟩⟩
    rcases q with ⟨⟨a₂, b₂⟩⟩
    rcases r with ⟨⟨a₃, b₃⟩⟩
    have hle₁ : (a₁, b₁) ≤ (a₂, b₂) := ulift_le h₁
    have hle₂ : (a₂, b₂) ≤ (a₃, b₃) := ulift_le h₂
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      fin_cases a₃ <;> fin_cases b₃
    all_goals first
      | (dsimp at hle₁; exact absurd hle₁ (by decide))
      | (dsimp at hle₂; exact absurd hle₂ (by decide))
      | (ext <;> rfl)

/-- The finite XOR cover span diagram `SpanPoset.{1} ⥤ Arrow (Type 0)`. -/
def xorCoverSpanDiagramTypes : SpanPoset.{1} ⥤ Arrow (Type 0) :=
  spanInSquare.{1} ⋙ xorCoverSquareFunctorTypes

/-- The pushout cocone of `xorCoverSpanDiagramTypes` in `Arrow (Type 0)`, collapsing both source
and target to `PUnit` (`b = false` identifies `(a, a)`, `b = true` identifies `(a, !a)`). -/
def xorCoverCoconeTypes : Cocone xorCoverSpanDiagramTypes :=
  xorCoverSquareFunctorTypes.mapCocone univSquareCocone.{1}

/-- `xorCoverCoconeTypes` lifted to `Arrow SetCat`. -/
def xorCoverCocone : Cocone (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow) :=
  setUp.mapArrow.mapCocone xorCoverCoconeTypes

/-- The simplicial cone `simplicialRightCone (nerve SpanPoset.{1}) ⟶ Fun(Δ¹, setNerve)` for the
finite XOR cover pushout. -/
def xorCoverTransformation :
    simplicialRightCone (nerve SpanPoset.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj setNerve :=
  nerveCoconeDiagram xorCoverCocone ≫ (arrowNerveIso SetCat).hom

/-- Both incoming squares of the XOR cover span are actual pullbacks (each fiber map is a
bijection), so the base diagram on `nerve SpanPoset.{1}` is a Cartesian transformation. -/
theorem isCartesianTransformation_xorCoverBase :
    IsCartesianTransformation
      (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ xorCoverTransformation) := by
  have hBase : (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ xorCoverTransformation :
      nerve SpanPoset.{1} ⟶ (ihom Δ[1]).obj setNerve) =
      nerveMap (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom := by
    unfold xorCoverTransformation
    change simplicialJoinInl _ _ ≫ nerveCoconeDiagram xorCoverCocone ≫ _ = _
    rw [nerveCoconeDiagram_inl_assoc]
  rw [show IsCartesianTransformation
      (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ xorCoverTransformation) ↔
    IsCartesianTransformation
      (nerveMap (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom) from
    congrArg IsCartesianTransformation hBase ▸ Iff.rfl]
  rw [isCartesianTransformation_nerveMap_iff]
  intro p q m
  apply (isPullback_setUp_iff _ _ _ _).2
  rcases p with ⟨⟨⟨a₁, b₁⟩, hp⟩⟩
  rcases q with ⟨⟨⟨a₂, b₂⟩, hq⟩⟩
  have hle : (a₁, b₁) ≤ (a₂, b₂) := ulift_le m
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
  all_goals dsimp at hp hq m hle ⊢
  all_goals try exact absurd rfl hp
  all_goals try exact absurd rfl hq
  all_goals try exact (fin2_le_false (Prod.le_def.1 hle).1).elim
  all_goals try exact (fin2_le_false (Prod.le_def.1 hle).2).elim
  · obtain rfl : hp = hq := Subsingleton.elim _ _
    obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
    rw [xorCoverSpanDiagramTypes.map_id]; exact IsPullback.of_vert_isIso ⟨rfl⟩
  · -- Right span square `(b, a) ↦ xor b a`
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, fun b c _ ↦ ⟨(b, xor b c), rfl, by cases b <;> cases c <;> rfl⟩⟩
    rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ ⟨hb, hxor⟩
    change b₁ = b₂ at hb
    change xor b₁ c₁ = xor b₂ c₂ at hxor
    subst hb
    cases b₁ <;> cases c₁ <;> cases c₂ <;> first | rfl | exact absurd hxor (by decide)
  · -- Left span square `(b, a) ↦ a`
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, fun b c _ ↦ ⟨(b, c), rfl, rfl⟩⟩
    rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ ⟨hb, hc⟩
    exact Prod.ext hb hc
  · obtain rfl : hp = hq := Subsingleton.elim _ _
    obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
    rw [xorCoverSpanDiagramTypes.map_id]; exact IsPullback.of_vert_isIso ⟨rfl⟩
  · obtain rfl : hp = hq := Subsingleton.elim _ _
    obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
    rw [xorCoverSpanDiagramTypes.map_id]; exact IsPullback.of_vert_isIso ⟨rfl⟩

/-- `xorCoverTransformation` is a genuine colimit diagram in `Fun(Δ¹, setNerve)` (both its source
cocone and target cocone are colimit diagrams in `setNerve`). -/
theorem isColimitDiagram_xorCoverTransformation :
    IsColimitDiagram xorCoverTransformation := by
  refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{1}))
    xorCoverTransformation fun _ ↦ exists_colimitDiagram_span_setNerve _).2 fun s ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · change IsColimitDiagram (xorCoverTransformation ≫ arrowEndpoint setNerve 0)
    unfold xorCoverTransformation
    rw [Category.assoc, arrowNerveIso_arrowEndpoint_zero, nerveCoconeDiagram_nerveMap',
      isColimitDiagram_nerveCoconeDiagram_iff]
    let c₀ := Arrow.leftFunc.mapCocone xorCoverCoconeTypes
    have hc₀ : IsColimit c₀ :=
      { desc := fun s ↦ TypeCat.ofHom fun (_ : PUnit) ↦ s.ι.app spanHorizontal false
        fac := fun s p ↦ by
          have hPair (b a : Bool) :
              s.ι.app spanHorizontal a = s.ι.app spanVertical (xor b a) := by
            have hL := ConcreteCategory.congr_hom (s.w spanToHorizontal) ((b, a) : Bool × Bool)
            have hR := ConcreteCategory.congr_hom (s.w spanToVertical) ((b, a) : Bool × Bool)
            exact hL.trans hR.symm
          have hSame (a : Bool) : s.ι.app spanHorizontal a = s.ι.app spanVertical a := by
            cases a <;> exact hPair false _
          have hFlip : s.ι.app spanHorizontal false = s.ι.app spanVertical true :=
            hPair true false
          have hConstH (a : Bool) : s.ι.app spanHorizontal a = s.ι.app spanHorizontal false := by
            cases a
            · rfl
            · exact (hSame true).trans hFlip.symm
          have hConstV (a : Bool) : s.ι.app spanVertical a = s.ι.app spanHorizontal false := by
            rw [← hSame a, hConstH a]
          rcases p with ⟨⟨⟨x, y⟩, hp⟩⟩
          fin_cases x <;> fin_cases y
          · ext (z : Bool × Bool)
            have h0 := ConcreteCategory.congr_hom (s.w spanToHorizontal) (z : Bool × Bool)
            exact (hConstH z.2).symm.trans h0
          · ext (a : Bool); exact (hConstV a).symm
          · ext (a : Bool); exact (hConstH a).symm
          · exact absurd rfl hp
        uniq := fun s m hm ↦ by
          ext (u : PUnit)
          cases u
          exact ConcreteCategory.congr_hom (hm spanHorizontal) false }
    exact Nonempty.intro (isColimitOfPreserves setUp hc₀)
  · change IsColimitDiagram (xorCoverTransformation ≫ arrowEndpoint setNerve 1)
    unfold xorCoverTransformation
    rw [Category.assoc, arrowNerveIso_arrowEndpoint_one, nerveCoconeDiagram_nerveMap',
      isColimitDiagram_nerveCoconeDiagram_iff]
    let c₁ := Arrow.rightFunc.mapCocone xorCoverCoconeTypes
    have hc₁ : IsColimit c₁ :=
      { desc := fun s ↦ TypeCat.ofHom fun (_ : PUnit) ↦ s.ι.app spanHorizontal PUnit.unit
        fac := fun s p ↦ by
          have hLR : s.ι.app spanHorizontal PUnit.unit = s.ι.app spanVertical PUnit.unit := by
            have hL := ConcreteCategory.congr_hom (s.w spanToHorizontal) false
            have hR := ConcreteCategory.congr_hom (s.w spanToVertical) false
            exact hL.trans hR.symm
          rcases p with ⟨⟨⟨x, y⟩, hp⟩⟩
          fin_cases x <;> fin_cases y
          · ext (b : Bool)
            exact ConcreteCategory.congr_hom (s.w spanToHorizontal) b
          · ext (u : PUnit); cases u; exact hLR
          · ext (u : PUnit); cases u; rfl
          · exact absurd rfl hp
        uniq := fun s m hm ↦ by
          ext (u : PUnit); cases u
          exact ConcreteCategory.congr_hom (hm spanHorizontal) PUnit.unit }
    exact ⟨isColimitOfPreserves setUp hc₁⟩

/-- The central `2`-sheeted cover `Prod.fst : Bool × Bool ⟶ Bool` is not a monomorphism in
`setNerve` (`(false, false) ≠ (false, true)` share image `false`). -/
theorem xorCentralEdge_notMem_monomorphismArrows :
    ordEdge (setUp.map xorCentralHom) ∉ monomorphismArrows setNerve := by
  rw [ordEdge_mem_monomorphismArrows_iff isCartesianFibration_arrowTarget_setNerve,
    mono_setUp_iff]
  intro hInj
  have hEq : ((false, false) : Bool × Bool) = (false, true) := hInj rfl
  exact Bool.noConfusion (congrArg Prod.snd hEq)

/-- Neither outgoing leg `(Bool ⟶ PUnit) ⟶ (PUnit ⟶ PUnit)` of `xorCoverTransformation` is a
Cartesian edge (`2 → 1` over `id` is not a pullback). -/
theorem not_isCartesianEdge_xorCoverOutgoingLegs :
    ¬ IsCartesianEdge (arrowEndpoint setNerve 1)
        (CartesianEdgeColimits.coneLeg (nerveVertex spanHorizontal) ≫ xorCoverTransformation) ∧
      ¬ IsCartesianEdge (arrowEndpoint setNerve 1)
        (CartesianEdgeColimits.coneLeg (nerveVertex spanVertical) ≫ xorCoverTransformation) := by
  have hNotPb : ¬ IsPullback xorSideHom (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit)
      (𝟙 PUnit) (𝟙 PUnit) := by
    rw [Types.isPullback_iff]
    rintro ⟨-, hInj, -⟩
    exact Bool.false_ne_true (hInj false true ⟨rfl, rfl⟩)
  have hLeg (p : SpanPoset.{1}) :
      CartesianEdgeColimits.coneLeg (nerveVertex p) ≫ xorCoverTransformation =
        arrowNerveEdge (xorCoverCocone.ι.app p) := by
    unfold xorCoverTransformation
    rw [← ordinaryNerveCoconeLeg_eq_coneLeg, ← Category.assoc]
    have hl : ordinaryNerveCoconeLeg p ≫ nerveCoconeDiagram xorCoverCocone =
        ordEdge (xorCoverCocone.ι.app p) :=
      SSet.yonedaEquiv.injective ((nerveCoconeDiagram_leg xorCoverCocone p).trans
        (Equiv.apply_symm_apply _ _).symm)
    rw [hl]; rfl
  constructor
  · rw [hLeg spanHorizontal, isCartesianEdge_arrowNerveEdge_iff]
    intro h
    exact hNotPb (h.map setDown)
  · rw [hLeg spanVertical, isCartesianEdge_arrowNerveEdge_iff]
    intro h
    exact hNotPb (h.map setDown)

/-- **Moving negative control**: although `setNerve` has universal colimits of shape
`nerve SpanPoset.{1}` and `xorCoverTransformation` is a colimit cone whose base diagram is
Cartesian, `xorCoverTransformation` is **not** a Cartesian transformation. -/
theorem not_isCartesianTransformation_xorCoverTransformation :
    ¬ IsCartesianTransformation xorCoverTransformation := by
  intro hCart
  exact not_isCartesianEdge_xorCoverOutgoingLegs.1
    ((isCartesianTransformation_iff_cartesianEdges xorCoverTransformation).1 hCart _)

/-- **`setNerve` fails `HasCartesianArrowPushouts`**: the pushout square of the finite XOR cover
span in `Fun(Δ¹, setNerve)` has pullback incoming legs and non-pullback outgoing legs. -/
theorem not_hasCartesianArrowPushouts_setNerve :
    ¬ HasCartesianArrowPushouts setNerve := by
  intro hPush
  let F : SquarePoset.{1} ⥤ Arrow SetCat := xorCoverSquareFunctorTypes ⋙ setUp.mapArrow
  let s : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{1})).obj setNerve :=
    squareIsoNerve.hom ≫ nerveMap F ≫ (arrowNerveIso SetCat).hom
  have hsPush : IsPushoutSquare s := by
    rw [IsPushoutSquare]
    have hEq : horn20RightConeIsoSquare.hom ≫ s =
        simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫
          xorCoverTransformation := by
      dsimp only [s, xorCoverTransformation]
      simp only [← Category.assoc]
      rw [Category.assoc horn20RightConeIsoSquare.hom squareIsoNerve.hom (nerveMap F),
        horn20RightConeIsoSquare_comp_nerveMap]
      simp only [Category.assoc]
      rfl
    rw [hEq, ← isColimitDiagram_iff_of_iso' horn20IsoNerveSpan]
    exact isColimitDiagram_xorCoverTransformation
  let m010 : (⟨(0, 0)⟩ : SquarePoset.{1}) ⟶ ⟨(1, 0)⟩ :=
    homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)
  let m001 : (⟨(0, 0)⟩ : SquarePoset.{1}) ⟶ ⟨(0, 1)⟩ :=
    homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)
  have hHoriz0 : arrowSquareHorizontal 0 ≫ s = arrowNerveEdge (F.map m010) := by
    let eH : ULift.{1} (Fin 2) ⥤ SquarePoset.{1} :=
      { obj := fun k ↦ ⟨(k.down, 0)⟩
        map := fun h ↦ homOfLE (show ((_, 0) : Fin 2 × Fin 2) ≤ (_, 0) from ⟨ulift_le h, le_rfl⟩) }
    have hSq : arrowSquareHorizontal 0 ≫ squareIsoNerve.{1}.hom =
        (stdSimplex.isoNerve.{1} 1).hom ≫ nerveMap eH := by
      apply nerve_poset_hom_ext'
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    dsimp only [s]
    rw [← Category.assoc, hSq, Category.assoc, ← Category.assoc (nerveMap eH),
      nerveMap_comp_eq]
    have hFun : eH ⋙ F = edgeFunctor (F.map m010) := by
      refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
      rintro ⟨i⟩ ⟨j⟩ m
      fin_cases i <;> fin_cases j
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
        change F.map m010 = 𝟙 _ ≫ (ComposableArrows.mk₁ (F.map m010)).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
        simp
      · exact absurd (ulift_le m) (by decide)
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hFun, ← Category.assoc, ← yonedaEquiv_symm_mk₁]
    rfl
  have hVert0 : arrowSquareVertical 0 ≫ s = arrowNerveEdge (F.map m001) := by
    let eV : ULift.{1} (Fin 2) ⥤ SquarePoset.{1} :=
      { obj := fun k ↦ ⟨(0, k.down)⟩
        map := fun h ↦ homOfLE (show ((0, _) : Fin 2 × Fin 2) ≤ (0, _) from ⟨le_rfl, ulift_le h⟩) }
    have hSq : arrowSquareVertical 0 ≫ squareIsoNerve.{1}.hom =
        (stdSimplex.isoNerve.{1} 1).hom ≫ nerveMap eV := by
      apply nerve_poset_hom_ext'
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    dsimp only [s]
    rw [← Category.assoc, hSq, Category.assoc, ← Category.assoc (nerveMap eV),
      nerveMap_comp_eq]
    have hFun : eV ⋙ F = edgeFunctor (F.map m001) := by
      refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
      rintro ⟨i⟩ ⟨j⟩ m
      fin_cases i <;> fin_cases j
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
        change F.map m001 = 𝟙 _ ≫ (ComposableArrows.mk₁ (F.map m001)).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
        simp
      · exact absurd (ulift_le m) (by decide)
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hFun, ← Category.assoc, ← yonedaEquiv_symm_mk₁]
    rfl
  have hHoriz1 : arrowSquareHorizontal 1 ≫ s =
      arrowNerveEdge (xorCoverCocone.ι.app spanVertical) := by
    let eH : ULift.{1} (Fin 2) ⥤ SquarePoset.{1} :=
      { obj := fun k ↦ ⟨(k.down, 1)⟩
        map := fun h ↦ homOfLE (show ((_, 1) : Fin 2 × Fin 2) ≤ (_, 1) from ⟨ulift_le h, le_rfl⟩) }
    have hSq : arrowSquareHorizontal 1 ≫ squareIsoNerve.{1}.hom =
        (stdSimplex.isoNerve.{1} 1).hom ≫ nerveMap eH := by
      apply nerve_poset_hom_ext'
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    dsimp only [s]
    rw [← Category.assoc, hSq, Category.assoc, ← Category.assoc (nerveMap eH),
      nerveMap_comp_eq]
    have hFun : eH ⋙ F = edgeFunctor (xorCoverCocone.ι.app spanVertical) := by
      refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨i⟩; fin_cases i <;> rfl) ?_
      rintro ⟨i⟩ ⟨j⟩ m
      fin_cases i <;> fin_cases j
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      · obtain rfl : m = walkingArrowHom := Subsingleton.elim _ _
        change xorCoverCocone.ι.app spanVertical =
          𝟙 _ ≫ (ComposableArrows.mk₁ _).map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _
        simp
      · exact absurd (ulift_le m) (by decide)
      · obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hFun, ← Category.assoc, ← yonedaEquiv_symm_mk₁]
    rfl
  have hBasePb : ∀ {i j : SpanPoset.{1}} (m : i ⟶ j),
      IsPullback ((xorCoverSpanDiagramTypes ⋙ setUp.mapArrow).obj i).hom
        ((xorCoverSpanDiagramTypes ⋙ setUp.mapArrow).map m).left
        ((xorCoverSpanDiagramTypes ⋙ setUp.mapArrow).map m).right
        ((xorCoverSpanDiagramTypes ⋙ setUp.mapArrow).obj j).hom :=
    (isCartesianTransformation_nerveMap_iff
      (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow)).1 (by
        have hBase : (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ xorCoverTransformation :
            nerve SpanPoset.{1} ⟶ (ihom Δ[1]).obj setNerve) =
            nerveMap (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom := by
          unfold xorCoverTransformation
          change simplicialJoinInl _ _ ≫ nerveCoconeDiagram xorCoverCocone ≫ _ = _
          rw [nerveCoconeDiagram_inl_assoc]
        exact hBase ▸ isCartesianTransformation_xorCoverBase)
  have hh0 : IsCartesianEdge (arrowEndpoint setNerve 1) (arrowSquareHorizontal 0 ≫ s) := by
    rw [hHoriz0, isCartesianEdge_arrowNerveEdge_iff]
    exact hBasePb spanToHorizontal
  have hv0 : IsCartesianEdge (arrowEndpoint setNerve 1) (arrowSquareVertical 0 ≫ s) := by
    rw [hVert0, isCartesianEdge_arrowNerveEdge_iff]
    exact hBasePb spanToVertical
  have hOut := (hPush s hsPush hh0 hv0).1
  rw [hHoriz1] at hOut
  have hLegEq : CartesianEdgeColimits.coneLeg (nerveVertex spanVertical) ≫ xorCoverTransformation =
      arrowNerveEdge (xorCoverCocone.ι.app spanVertical) := by
    unfold xorCoverTransformation
    rw [← ordinaryNerveCoconeLeg_eq_coneLeg, ← Category.assoc]
    have hl : ordinaryNerveCoconeLeg spanVertical ≫ nerveCoconeDiagram xorCoverCocone =
        ordEdge (xorCoverCocone.ι.app spanVertical) :=
      SSet.yonedaEquiv.injective ((nerveCoconeDiagram_leg xorCoverCocone spanVertical).trans
        (Equiv.apply_symm_apply _ _).symm)
    rw [hl]; rfl
  exact not_isCartesianEdge_xorCoverOutgoingLegs.2 (hLegEq.symm ▸ hOut)

/-- **Why compactness of endpoints cannot replace a classifying object**: in `setNerve`, no
pullback-stable class `S` containing the finite arrows `Prod.fst : Bool × Bool ⟶ Bool` and
`Bool ⟶ PUnit` admits a classifying object, by contrapositive of
`isCartesianTransformation_of_classifyingObject`. -/
theorem no_classifyingObject_containing_xorCoverArrows
    (S : Set ((Δ[1] : SSet.{1}) ⟶ setNerve))
    (hS : IsPullbackStableArrowClass S)
    (hCentral : ordEdge (setUp.map xorCentralHom) ∈ S)
    (hSide : ordEdge (setUp.map xorSideHom) ∈ S)
    (y : setNerve _⦋0⦌) :
    ¬ IsClassifyingObject S y := by
  intro hy
  apply not_isCartesianTransformation_xorCoverTransformation
  refine isCartesianTransformation_of_classifyingObject
    hasUniversalColimitsOfShape_span_setNerve
    exists_colimitDiagram_span_setNerve
    hS hy isColimitDiagram_xorCoverTransformation ?_ isCartesianTransformation_xorCoverBase
  intro k
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective k
  have hBase : (simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫ xorCoverTransformation :
      nerve SpanPoset.{1} ⟶ (ihom Δ[1]).obj setNerve) =
      nerveMap (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow) ≫ (arrowNerveIso SetCat).hom := by
    unfold xorCoverTransformation
    change simplicialJoinInl _ _ ≫ nerveCoconeDiagram xorCoverCocone ≫ _ = _
    rw [nerveCoconeDiagram_inl_assoc]
  let fObj := (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow).obj p
  have hv : arrowVertexEquiv setNerve
      ((simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫
        xorCoverTransformation).app (op ⦋0⦌) (nerveEquiv.symm p)) =
      ordEdge fObj.hom := by
    have h1 : ((simplicialRightConeDiagram.app (nerve SpanPoset.{1}) ≫
        xorCoverTransformation).app (op ⦋0⦌) (nerveEquiv.symm p)) =
        (arrowNerveIso SetCat).hom.app (op ⦋0⦌) (nerveVertex fObj) := by
      have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hBase (op ⦋0⦌)) (nerveEquiv.symm p)
      have hm0 : (nerveMap (xorCoverSpanDiagramTypes ⋙ setUp.mapArrow)).app (op ⦋0⦌)
          (nerveEquiv.symm p) = nerveVertex fObj := ComposableArrows.ext₀ rfl
      exact hApp.trans (congrArg ((arrowNerveIso SetCat).hom.app (op ⦋0⦌)) hm0)
    exact (congrArg (arrowVertexEquiv setNerve) h1).trans
      (arrowVertexEquiv_arrowNerveIso_vertex fObj)
  rw [hv]
  rcases p with ⟨⟨⟨a, b⟩, hp⟩⟩
  fin_cases a <;> fin_cases b
  · exact hCentral
  · exact hSide
  · exact hSide
  · exact absurd rfl hp

end

end HigherToposTheory.Examples.RelativeCompactClassifierDescent
