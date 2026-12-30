module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter4.StrictKanLimitCones
import HigherToposTheory.Chapter1.InjectiveDiagramCofiberedRestriction
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import HigherToposTheory.Chapter7.InjectivelyFibrantMapping
import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Homotopy limits of Kan complexes are limits in spaces

Let `F` be an ordinary functor from a small category `C` to simplicial sets with values Kan
complexes, and let `c` be a strict cone over `F` with Kan vertex. The nerve of the extended
diagram is a cone `strictKanConeNerve c` in `spaces`. The theorem
`isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit` says that this is a limit diagram exactly
when `c` is a homotopy limit in the sense of HTT §A.2.8. This is the limit form of
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275),
April 9, 2017, printed p. 257, for the simplicial category of Kan complexes and an ordinary index
category. The colimit form is in `HigherToposTheory.Chapter4.StrictKanHomotopyColimits`.

The printed theorem uses homotopy colimits, and dually homotopy limits, which are tested on mapping
spaces (HTT Remark A.3.3.13). For a cone of Kan complexes with Kan vertex, the two notions agree:
the cone is a homotopy limit in the sense of §A.2.8 exactly when its mapping complexes out of every
Kan complex form a homotopy limit cone (HTT Remark A.3.3.14,
`isHomotopyLimit_iff_forall_covariantHom`). The theorem is also derived from the limit form of the
general recognition theorem, `StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit`,
as `isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition`. Both are in
`HigherToposTheory.Chapter4.StrictKanLimitRecognition`.

The proof does not follow the printed one. Extend `c` to a diagram on the left cone of `C` and
replace that diagram by an injectively fibrant one, `G`. The cone in `spaces` is a limit exactly
when restriction to `nerve C` is an equivalence on sections of the relative nerve of `G`. Such
sections are maps into `G` from the free diagrams on the nerves of `C` and of its left cone. These
free diagrams are objectwise weakly equivalent to the diagrams which are a point on the original
objects, respectively everywhere. Maps from the latter two into `G` are the limit of `G` over `C`
and the value of `G` at the cone point.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### The homotopy limit test -/

private theorem generatingCofibrations_rlp :
    SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

private theorem isLocallyPresentable_sSet : IsLocallyPresentable.{u} SSet.{u} :=
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

private theorem exists_replacement {D : Type u} [SmallCategory D] (H : D ⥤ SSet.{u}) :
    Nonempty (InjectiveFibrantReplacement H) := by
  let := isLocallyPresentable_sSet.{u}
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
    MorphismProperty.isSmall_ofHoms _
  exact exists_injectiveFibrantReplacement generatingCofibrations_rlp
    SSet.modelCategoryQuillen.fibrations_eq.symm H

/-- In the Kan–Quillen model structure, a cone is a homotopy limit exactly when it maps by a weak
equivalence to any limit of any injectively fibrant replacement of the diagram. -/
theorem isHomotopyLimit_kanQuillen_iff {D : Type u} [SmallCategory D] {H : D ⥤ SSet.{u}}
    (c : Cone H) (R : InjectiveFibrantReplacement H) {t : Cone R.diagram} (ht : IsLimit t) :
    IsHomotopyLimit c ↔
      simplicialGeometricWeakEquivalences (ht.lift ((Cone.postcompose R.hom).obj c)) := by
  let := isLocallyPresentable_sSet.{u}
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
    MorphismProperty.isSmall_ofHoms _
  let e := ht.conePointUniqueUpToIso (limit.isLimit R.diagram)
  have h : ht.lift ((Cone.postcompose R.hom).obj c) ≫ e.hom = R.comparison c := by
    apply limit.hom_ext
    intro a
    rw [Category.assoc]
    refine (congrArg _ (ht.conePointUniqueUpToIso_hom_comp (limit.isLimit _) a)).trans ?_
    exact (ht.fac _ a).trans (limit.lift_π _ a).symm
  refine (isHomotopyLimit_iff_of_injectiveReplacement generatingCofibrations_rlp
    SSet.modelCategoryQuillen.fibrations_eq.symm c R).trans ((weakEquivalence_iff _).trans ?_)
  rw [← h]
  exact simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _

/-! ### The nerve of a strict cone -/

/-- The ordinary left cone of a small category, formed by adjoining one object with a unique
arrow from it to each original object. -/
abbrev OrdinaryLeftCone (C : Type u) [SmallCategory C] : Type u := Join (ULift.{u} (Fin 1)) C

namespace OrdinaryLeftCone

variable (C : Type u) [SmallCategory C]

/-- The added initial object of the categorical left cone. -/
abbrev apex : OrdinaryLeftCone C := Join.left (ULift.up 0)

/-- The inclusion of the original category into its ordinary left cone. -/
abbrev incl : C ⥤ OrdinaryLeftCone C := Join.inclRight _ _

/-- The apex is initial in the ordinary left cone. -/
def apexIsInitial : IsInitial (apex C) :=
  IsInitial.ofUniqueHom
    (fun x ↦ match x with
      | Join.left _ => (Join.inclLeft _ C).map (𝟙 _ ≫ eqToHom (Subsingleton.elim _ _))
      | Join.right a => Join.edge _ a)
    (by
      rintro (x | x) m
      · exact congrArg ULift.up (Subsingleton.elim _ _)
      · rfl)

/-- The cone of the arrows out of the apex. -/
@[expose]
def cone : Cone (incl C) where
  pt := apex C
  π :=
    { app a := Join.edge _ a
      naturality _ _ _ := by rfl }

end OrdinaryLeftCone

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

/-- Extend a cone to the ordinary left cone. The new object is sent to the vertex and the arrows
out of it are sent to the cone legs. -/
@[expose]
def coneExtendToLeftCone (c : Cone F) : OrdinaryLeftCone C ⥤ SSet.{u} :=
  Join.mkFunctor ((Functor.const _).obj c.pt) F
    { app := fun p ↦ c.π.app p.2
      naturality := by
        rintro ⟨x, a⟩ ⟨y, b⟩ ⟨f, g⟩
        exact c.π.naturality g }

theorem coneExtendToLeftCone_kanComplex (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) : ∀ a, ((coneExtendToLeftCone c).obj a).KanComplex := by
  intro a
  cases a with
  | left a => exact hc
  | right a => exact hF a

/-- The cone in `spaces` given by a strict cone of Kan complexes, over the simplicial left cone on
the lifted nerve of the indexing category. -/
def strictKanConeNerve (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ⟶ spaces.{u} :=
  strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone C)) (coneExtendToLeftCone c)
    (coneExtendToLeftCone_kanComplex c hF hc)

/-- Definitional unfolding of `strictKanConeNerve` as a `strictKanCone` over `coneExtendToLeftCone`. -/
theorem strictKanConeNerve_eq (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    strictKanConeNerve c hF hc =
      strictKanCone (nerveLeftCone (OrdinaryLeftCone.cone C)) (coneExtendToLeftCone c)
        (coneExtendToLeftCone_kanComplex c hF hc) := by
  rfl

/-- The diagram of the cone is the nerve of the strict diagram. -/
theorem strictKanConeNerve_base (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ≫
      strictKanConeNerve c hF hc = strictKanDiagramNerve F hF := by
  rw [strictKanConeNerve, simplicialLeftConeDiagram_strictKanCone,
    simplicialLeftConeDiagram_nerveLeftCone, strictKanDiagramNerve_restrict]
  rfl

/-- The cone point is the vertex of the strict cone, as an object of `spaces`. -/
theorem strictKanConeNerve_point (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) :
    simplicialLeftConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) ≫
      strictKanConeNerve c hF hc = SSet.yonedaEquiv.symm (spaces.ofKan ⟨c.pt, hc⟩) := by
  rw [strictKanConeNerve, simplicialLeftConePoint_strictKanCone,
    simplicialLeftConePoint_nerveLeftCone]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact strictKanDiagramNerve_vertex (coneExtendToLeftCone c)
    (coneExtendToLeftCone_kanComplex c hF hc) (OrdinaryLeftCone.apex C)

/-! ### Diagrams supported on a set of objects -/

section Support

variable {D : Type u} [SmallCategory D]

/-- The diagram which is a point at the objects satisfying `S` and empty elsewhere. -/
private def support (S : D → Prop) (hS : ∀ {x y : D}, (x ⟶ y) → S x → S y) : D ⥤ SSet.{u} where
  obj x := (Functor.const _).obj (ULift.{u} (PLift (S x)))
  map f := (Functor.const _).map (↾fun s ↦ ULift.up (PLift.up (hS f s.down.down)))

variable {S : D → Prop} {hS : ∀ {x y : D}, (x ⟶ y) → S x → S y} {G : D ⥤ SSet.{u}}

private theorem support_hom_ext {P : D ⥤ SSet.{u}} (f g : P ⟶ support S hS) : f = g := by
  ext x d y
  exact congrArg ULift.up (Subsingleton.elim _ _)

/-- Over an object in the support, a simplicial set maps to its tensor with the diagram. -/
private def supportSection {x : D} (hx : S x) (K : SSet.{u}) :
    K ⟶ (presheafTensor (support S hS) K).obj x where
  app _ := ↾fun k ↦ (ULift.up (PLift.up hx), k)
  naturality _ _ _ := rfl

/-- Evaluation of the mapping complex at an object in the support. -/
private def supportEval (G : D ⥤ SSet.{u}) {x : D} (hx : S x) :
    simplicialPresheafMappingSpace (support S hS) G ⟶ G.obj x :=
  supportSection hx _ ≫ (simplicialPresheafMappingHomEquiv _ _ _ (𝟙 _)).app x

private theorem comp_supportEval {x : D} (hx : S x) {K : SSet.{u}}
    (g : K ⟶ simplicialPresheafMappingSpace (support S hS) G) :
    g ≫ supportEval G hx =
      supportSection hx K ≫ (simplicialPresheafMappingHomEquiv _ _ _ g).app x := by
  have h := simplicialPresheafMappingHomEquiv_parameter g
    (𝟙 (simplicialPresheafMappingSpace (support S hS) G))
  rw [Category.comp_id] at h
  rw [h]
  rfl

private theorem supportEval_ext {K : SSet.{u}}
    {g h : K ⟶ simplicialPresheafMappingSpace (support S hS) G}
    (w : ∀ x (hx : S x), g ≫ supportEval G hx = h ≫ supportEval G hx) : g = h := by
  apply (simplicialPresheafMappingHomEquiv _ _ _).injective
  apply NatTrans.ext
  funext x
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, k⟩
  have hx := w x s.down.down
  rw [comp_supportEval, comp_supportEval] at hx
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hx d) k

private theorem supportEval_naturality {x y : D} (f : x ⟶ y) (hx : S x) :
    supportEval (hS := hS) G hx ≫ G.map f = supportEval G (hS f hx) := by
  have h := (simplicialPresheafMappingHomEquiv _ _ _
    (𝟙 (simplicialPresheafMappingSpace (support S hS) G))).naturality f
  rw [supportEval, Category.assoc, ← h]
  rfl

private theorem precomp_supportEval {S' : D → Prop} {hS' : ∀ {x y : D}, (x ⟶ y) → S' x → S' y}
    (r : support S hS ⟶ support S' hS') {x : D} (hx : S x) (hx' : S' x) :
    simplicialPresheafMappingPrecomp G r ≫ supportEval G hx = supportEval G hx' := by
  rw [comp_supportEval]
  have h := simplicialPresheafMappingHomEquiv_precomp r
    (𝟙 (simplicialPresheafMappingSpace (support S' hS') G))
  rw [Category.id_comp] at h
  rw [h]
  rfl

/-- A compatible family of maps into the values on the support. -/
private def supportLift {K : SSet.{u}} (s : ∀ x, S x → (K ⟶ G.obj x))
    (hs : ∀ {x y : D} (f : x ⟶ y) (hx : S x), s x hx ≫ G.map f = s y (hS f hx)) :
    K ⟶ simplicialPresheafMappingSpace (support S hS) G :=
  (simplicialPresheafMappingHomEquiv _ _ _).symm
    { app x :=
        { app d := ↾fun p : ULift.{u} (PLift (S x)) × K.obj d ↦ (s x p.1.down.down).app d p.2
          naturality _ _ a := by
            apply ConcreteCategory.hom_ext
            rintro ⟨p, k⟩
            exact (s x p.down.down).naturality_apply a k }
      naturality x y f := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨p, k⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hs f p.down.down) d) k).symm }

private theorem supportLift_eval {K : SSet.{u}} (s : ∀ x, S x → (K ⟶ G.obj x))
    (hs : ∀ {x y : D} (f : x ⟶ y) (hx : S x), s x hx ≫ G.map f = s y (hS f hx))
    {x : D} (hx : S x) : supportLift s hs ≫ supportEval G hx = s x hx := by
  rw [comp_supportEval, supportLift, Equiv.apply_symm_apply]
  rfl

end Support

/-! ### Free diagrams on nerves -/

section Free

/-- A map to a point is a weak equivalence when its source has a weakly equivalent point. -/
private theorem weakEquivalence_of_point {X Y Z : SSet.{u}} (i : X ⟶ Y)
    (hi : simplicialGeometricWeakEquivalences i) (hX : IsTerminal X) (hZ : IsTerminal Z)
    (f : Y ⟶ Z) : simplicialGeometricWeakEquivalences f := by
  let e := hX.uniqueUpToIso hZ
  have h : i ≫ f = e.hom := hZ.hom_ext _ _
  refine simplicialGeometricWeakEquivalences.of_precomp _ _ hi ?_
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem weakEquivalence_freeNerve {D : Type u} [SmallCategory D] (x : D) {Z : SSet.{u}}
    (hZ : IsTerminal Z) (f : (leftAdjointFunctor.obj (Over.mk (𝟙 (nerve D)))).obj x ⟶ Z) :
    simplicialGeometricWeakEquivalences f := by
  let X := Over.mk (𝟙 (nerve D))
  refine weakEquivalence_of_point (strictFiberToLeftAdjointValue X x)
    (simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue X x
      (leftFibrations.of_isIso (𝟙 (nerve D)))) ?_ hZ f
  let : IsIso (pullback.snd X.hom (nervePoint x)) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (nerve D)) (nervePoint x)))
  exact stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd X.hom (nervePoint x))).symm

/-- The nerve of a category inside the nerve of its left cone. -/
private abbrev baseNerve (C : Type u) [SmallCategory C] : Over (nerve (OrdinaryLeftCone C)) :=
  Over.mk (nerveMap (OrdinaryLeftCone.incl C) ≫ 𝟙 _)

/-- Over an original object, the free diagram on the nerve of `C` inside its left cone is the free
diagram on the nerve of `C`. -/
private def freeBaseIso (a : C) :
    (leftAdjointFunctor.obj (baseNerve C)).obj (Join.right a) ≅
      (leftAdjointFunctor.obj (Over.mk (𝟙 (nerve C)))).obj a where
  hom :=
    { app d := ↾fun s : LeftAdjointSimplex (baseNerve C) (Join.right a) d ↦
        (⟨s.simplex, s.simplex, rfl, ULift.down (eqToHom (congrArg
          (fun σ : ComposableArrows (OrdinaryLeftCone C) d.unop.len ↦ σ.obj (Fin.last _)) s.over) ≫
            s.hom)⟩ : LeftAdjointSimplex (Over.mk (𝟙 (nerve C))) a d)
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _, rfl, g⟩
        refine LeftAdjointSimplex.ext_data rfl rfl (heq_of_eq ?_)
        change ULift.down (𝟙 _ ≫ LeftAdjointSimplex.lastMap f _ ≫ g) =
          LeftAdjointSimplex.lastMap f _ ≫ ULift.down (𝟙 _ ≫ g)
        rw [LeftAdjointSimplex.lastMap_eq, LeftAdjointSimplex.lastMap_eq, Category.id_comp,
          Category.id_comp]
        rfl }
  inv :=
    { app d := ↾fun s : LeftAdjointSimplex (Over.mk (𝟙 (nerve C))) a d ↦
        (⟨s.simplex, _, rfl, (OrdinaryLeftCone.incl C).map (eqToHom (congrArg
          (fun σ : ComposableArrows C d.unop.len ↦ σ.obj (Fin.last _)) s.over) ≫ s.hom)⟩ :
            LeftAdjointSimplex (baseNerve C) (Join.right a) d)
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _, rfl, g⟩
        refine LeftAdjointSimplex.ext_data rfl rfl (heq_of_eq ?_)
        change (OrdinaryLeftCone.incl C).map (𝟙 _ ≫ LeftAdjointSimplex.lastMap f _ ≫ g) =
          LeftAdjointSimplex.lastMap f ((nerveMap (OrdinaryLeftCone.incl C)).app d x) ≫
            (OrdinaryLeftCone.incl C).map (𝟙 _ ≫ g)
        rw [LeftAdjointSimplex.lastMap_eq, LeftAdjointSimplex.lastMap_eq, Category.id_comp,
          Category.id_comp]
        rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _, rfl, g⟩
    refine LeftAdjointSimplex.ext_data rfl rfl (heq_of_eq ?_)
    change (OrdinaryLeftCone.incl C).map (𝟙 _ ≫ ULift.down (𝟙 _ ≫ g)) = g
    rw [Category.id_comp, Category.id_comp]
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _, rfl, g⟩
    refine LeftAdjointSimplex.ext_data rfl rfl (heq_of_eq ?_)
    change ULift.down (𝟙 _ ≫ (OrdinaryLeftCone.incl C).map (𝟙 _ ≫ g)) = g
    rw [Category.id_comp, Category.id_comp]
    rfl

end Free

/-! ### The two diagrams on the left cone -/

section Comparison

/-- A free diagram maps to a supported diagram if its simplices end in the support. -/
private def toSupport {D : Type u} [SmallCategory D] {S : D → Prop}
    {hS : ∀ {x y : D}, (x ⟶ y) → S x → S y} (X : Over (nerve D))
    (h : ∀ x d, LeftAdjointSimplex X x d → S x) :
    leftAdjointFunctor.obj X ⟶ support S hS where
  app x :=
    { app d := ↾fun s ↦ ULift.up (PLift.up (h x d s))
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        exact fun _ ↦ congrArg ULift.up (Subsingleton.elim _ _) }
  naturality _ _ _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    exact fun _ ↦ congrArg ULift.up (Subsingleton.elim _ _)

private def supportIsTerminal {D : Type u} [SmallCategory D] {S : D → Prop}
    {hS : ∀ {x y : D}, (x ⟶ y) → S x → S y} {x : D} (hx : S x) :
    IsTerminal ((support S hS).obj x) :=
  IsTerminal.ofUniqueHom
    (fun K ↦
      { app d := ↾fun _ ↦ ULift.up (PLift.up hx)
        naturality _ _ _ := rfl })
    (fun _ _ ↦ by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      exact fun _ ↦ congrArg ULift.up (Subsingleton.elim _ _))

/-- The property of being an original object of the left cone. -/
private def IsBase (x : OrdinaryLeftCone C) : Prop :=
  match x with
  | Join.left _ => False
  | Join.right _ => True

private theorem isBase_map {x y : OrdinaryLeftCone C} (_f : x ⟶ y) (hx : IsBase x) : IsBase y := by
  cases x with
  | left x => exact hx.elim
  | right x =>
    cases y with
    | left y => exact PEmpty.elim _f
    | right y => trivial

variable (C) in
private abbrev baseSupport : OrdinaryLeftCone C ⥤ SSet.{u} := support IsBase isBase_map

variable (C) in
private abbrev fullSupport : OrdinaryLeftCone C ⥤ SSet.{u} :=
  support (fun _ ↦ True) fun _ _ ↦ trivial

variable (C) in
private def freeBaseToSupport : leftAdjointFunctor.obj (baseNerve C) ⟶ baseSupport C :=
  toSupport _ fun _ _ s ↦ isBase_map s.hom (by
    rw [← s.over]
    trivial)

variable (C) in
private def freeToSupport :
    leftAdjointFunctor.obj (Over.mk (𝟙 (nerve (OrdinaryLeftCone C)))) ⟶ fullSupport C :=
  toSupport _ fun _ _ _ ↦ trivial

variable (C) in
private def supportInclusion : baseSupport C ⟶ fullSupport C where
  app _ := (supportIsTerminal (S := fun _ ↦ True) trivial).from _
  naturality _ _ _ := (supportIsTerminal (S := fun _ ↦ True) trivial).hom_ext _ _

private theorem weakEquivalence_freeToSupport (x : OrdinaryLeftCone C) :
    simplicialGeometricWeakEquivalences ((freeToSupport C).app x) :=
  weakEquivalence_freeNerve x (supportIsTerminal (S := fun _ ↦ True) trivial) _

private theorem weakEquivalence_freeBaseToSupport :
    ∀ x : OrdinaryLeftCone C,
      simplicialGeometricWeakEquivalences ((freeBaseToSupport C).app x) := by
  intro x
  match x with
  | Join.left x =>
    have : IsIso ((freeBaseToSupport C).app (Join.left x)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun s ↦ (((freeBaseToSupport C).app (Join.left x)).app d s).down.down.elim,
        fun s ↦ s.down.down.elim⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _
  | Join.right a =>
    have h := weakEquivalence_freeNerve a (supportIsTerminal (S := IsBase) (hS := isBase_map)
      (x := (Join.right a : OrdinaryLeftCone C)) trivial)
      ((freeBaseIso a).inv ≫ (freeBaseToSupport C).app (Join.right a))
    rw [← Iso.hom_inv_id_assoc (freeBaseIso a) ((freeBaseToSupport C).app (Join.right a))]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) h

/-- For an injectively fibrant diagram on the left cone, restriction of sections to the base is a
weak equivalence exactly when restriction from the whole cone to the base support is. -/
private theorem sectionRestriction_iff_support {G : OrdinaryLeftCone C ⥤ SSet.{u}}
    (hG : IsInjectivelyFibrant G) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction
        (nerveMap (OrdinaryLeftCone.incl C)) (relativeNerveProjection G) (𝟙 _)) ↔
      simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp G (supportInclusion C)) := by
  rw [simplicialGeometricWeakEquivalences_sectionSpaceRestriction_iff]
  have hb := weakEquivalence_mappingPrecomp_of_isInjectivelyFibrant hG _
    (weakEquivalence_freeBaseToSupport (C := C))
  have hf := weakEquivalence_mappingPrecomp_of_isInjectivelyFibrant hG _
    (weakEquivalence_freeToSupport (C := C))
  have h : simplicialPresheafMappingPrecomp G (freeToSupport C) ≫
      simplicialPresheafMappingPrecomp G (leftAdjointFunctor.map
        (Over.homMk (nerveMap (OrdinaryLeftCone.incl C)) : baseNerve C ⟶ Over.mk (𝟙 _))) =
      simplicialPresheafMappingPrecomp G (supportInclusion C) ≫
        simplicialPresheafMappingPrecomp G (freeBaseToSupport C) := by
    rw [← simplicialPresheafMappingPrecomp_comp, ← simplicialPresheafMappingPrecomp_comp]
    exact congrArg _ (support_hom_ext _ _)
  constructor
  · intro hi
    refine simplicialGeometricWeakEquivalences.of_postcomp _ _ hb ?_
    rw [← h]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hf hi
  · intro hr
    refine simplicialGeometricWeakEquivalences.of_precomp _ _ hf ?_
    rw [h]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hr hb

/-- The cone on the values of a diagram on the left cone. -/
private abbrev valueCone (G : OrdinaryLeftCone C ⥤ SSet.{u}) :
    Cone (OrdinaryLeftCone.incl C ⋙ G) where
  pt := G.obj (OrdinaryLeftCone.apex C)
  π := (G.mapCone (OrdinaryLeftCone.cone C)).π

private theorem isIso_supportEval_apex (G : OrdinaryLeftCone C ⥤ SSet.{u}) :
    IsIso (supportEval (S := fun _ ↦ True) (hS := fun _ _ ↦ trivial) G
      (x := OrdinaryLeftCone.apex C) trivial) := by
  let t := OrdinaryLeftCone.apexIsInitial C
  let l : G.obj (OrdinaryLeftCone.apex C) ⟶ simplicialPresheafMappingSpace (fullSupport C) G :=
    supportLift (fun x _ ↦ G.map (t.to x)) fun f _ ↦ by
      rw [← G.map_comp, t.hom_ext (t.to _ ≫ f) (t.to _)]
  refine ⟨l, ?_, ?_⟩
  · apply supportEval_ext
    intro x hx
    rw [Category.assoc, supportLift_eval, supportEval_naturality, Category.id_comp]
  · rw [supportLift_eval, t.hom_ext (t.to _) (𝟙 _), G.map_id]

/-- The evaluations at the original objects exhibit the mapping complex out of the base support as
the limit of the restricted diagram. -/
private def baseEvalCone (G : OrdinaryLeftCone C ⥤ SSet.{u}) :
    Cone (OrdinaryLeftCone.incl C ⋙ G) where
  pt := simplicialPresheafMappingSpace (baseSupport C) G
  π :=
    { app a := supportEval (S := IsBase) (hS := isBase_map) G (x := Join.right a) trivial
      naturality _ _ f :=
        (Category.id_comp _).trans
          (supportEval_naturality ((OrdinaryLeftCone.incl C).map f) trivial).symm }

private def baseEvalLift {G : OrdinaryLeftCone C ⥤ SSet.{u}}
    (s : Cone (OrdinaryLeftCone.incl C ⋙ G)) (x : OrdinaryLeftCone C) (hx : IsBase x) :
    s.pt ⟶ G.obj x :=
  match x, hx with
  | Join.right a, _ => s.π.app a

private def baseEvalIsLimit (G : OrdinaryLeftCone C ⥤ SSet.{u}) : IsLimit (baseEvalCone G) where
  lift s := supportLift (S := IsBase) (hS := isBase_map) (G := G) (baseEvalLift s)
    (fun {x y} f hx ↦ match x, y, f, hx with
      | Join.right _, Join.right _, f, _ => s.w (ULift.down f))
  fac s a := supportLift_eval _ _ _
  uniq s m hm := by
    apply supportEval_ext
    intro x hx
    match x, hx with
    | Join.right a, hx =>
      exact (hm a).trans (supportLift_eval (S := IsBase) (hS := isBase_map) (G := G)
        (baseEvalLift s) _ (x := Join.right a) hx).symm

private theorem support_iff_valueCone (G : OrdinaryLeftCone C ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPrecomp G (supportInclusion C)) ↔
      simplicialGeometricWeakEquivalences (limit.lift _ (valueCone G)) := by
  let e := supportEval (S := fun _ ↦ True) (hS := fun _ _ ↦ trivial) G
      (x := OrdinaryLeftCone.apex C) trivial
  let : IsIso e := isIso_supportEval_apex G
  refine simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk (asIso e)
    ((baseEvalIsLimit G).conePointUniqueUpToIso (limit.isLimit _)) ?_)
  apply limit.hom_ext
  intro a
  refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (limit.lift_π _ a)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (simplicialPresheafMappingPrecomp G (supportInclusion C) ≫ ·)
    ((baseEvalIsLimit G).conePointUniqueUpToIso_hom_comp (limit.isLimit _) a)).symm
  exact (supportEval_naturality _ _).trans (precomp_supportEval _ _ _).symm

end Comparison

/-! ### The comparison -/

private theorem isCofiberedInSets_incl : IsCofiberedInSets (OrdinaryLeftCone.incl C) := by
  intro a d f
  match d, f with
  | Join.left d, f => exact PEmpty.elim f
  | Join.right d, f =>
    exact ⟨{ default := ⟨⟨d, rfl⟩, ULift.down f, Category.comp_id _⟩
             uniq := by
              rintro ⟨⟨b, hb⟩, g, hg⟩
              cases hb
              obtain rfl : g = ULift.down f :=
                congrArg ULift.down ((Category.comp_id _).symm.trans hg)
              rfl }⟩

/-- The nerve of a cone in a category with initial vertex starts at a left anodyne point. -/
private theorem leftAnodyne_apex : leftAnodyneExtensions
    (simplicialLeftConePoint.app (nerve C) ≫ nerveLeftCone (OrdinaryLeftCone.cone C)) := by
  rw [simplicialLeftConePoint_nerveLeftCone]
  exact ((isInitial_nerve_iff_nonempty_isInitial (OrdinaryLeftCone.apex C)).2
    ⟨OrdinaryLeftCone.apexIsInitial C⟩).leftAnodyneExtensions_point

private theorem hasInverse_iff {A B : SSet.{u}} (i : A ⟶ B) {G : C ⥤ SSet.{u}}
    (hG : ∀ a, (G.obj a).KanComplex) (g : B ⟶ nerve C) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i (relativeNerveProjection G) g) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction i (relativeNerveProjection G) g) := by
  have hp := leftFibrations_relativeNerveProjection G hG
  let := kanComplex_sectionSpace_left hp g
  let := kanComplex_sectionSpace_left hp (i ≫ g)
  exact ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)).symm

private theorem isLimitDiagram_iff_sections (c : Cone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) :
    IsLimitDiagram (strictKanConeNerve c hF hc) ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (nerveMap (OrdinaryLeftCone.incl C))
        (relativeNerveProjection (coneExtendToLeftCone c)) (𝟙 _)) := by
  have h := isLimitDiagram_strictKanCone_comp_iff (nerveLeftCone (OrdinaryLeftCone.cone C))
    leftAnodyne_apex (𝟙 _) (coneExtendToLeftCone c) (coneExtendToLeftCone_kanComplex c hF hc)
  rw [simplicialLeftConeDiagram_nerveLeftCone] at h
  rw [← h, strictKanConeNerve]
  simp only [Category.comp_id]

/-- For a strict diagram `F` of Kan complexes on an ordinary small category, a strict cone with Kan
vertex is a homotopy limit exactly when its nerve is a limit diagram in `spaces`. -/
theorem isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit (c : Cone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsLimitDiagram (strictKanConeNerve c hF hc) ↔ IsHomotopyLimit c := by
  have hG := coneExtendToLeftCone_kanComplex c hF hc
  obtain ⟨R⟩ := exists_replacement (coneExtendToLeftCone c)
  have hR := kanComplex_obj_of_isInjectivelyFibrant R.fibrant
  have hw (x) : simplicialGeometricWeakEquivalences (R.hom.app x) :=
    (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 R.weakEquivalence x)
  let R' : InjectiveFibrantReplacement F :=
    { diagram := OrdinaryLeftCone.incl C ⋙ R.diagram
      hom := { app a := R.hom.app (Join.right a)
               naturality _ _ f := R.hom.naturality ((OrdinaryLeftCone.incl C).map f) }
      weakEquivalence := fun a ↦ R.weakEquivalence (Join.right a)
      fibrant := isCofiberedInSets_incl.injectiveFibrations_restriction _ R.fibrant }
  let v : c.pt ⟶ (valueCone R.diagram).pt := R.hom.app (OrdinaryLeftCone.apex C)
  have hv : simplicialGeometricWeakEquivalences v := hw _
  have hcomp : (limit.isLimit R'.diagram).lift ((Cone.postcompose R'.hom).obj c) =
      v ≫ limit.lift _ (valueCone R.diagram) := by
    apply limit.hom_ext
    intro a
    refine (limit.lift_π _ a).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (R.hom.naturality (Join.edge (ULift.up 0) a)).trans
      (congrArg (v ≫ ·) (limit.lift_π (valueCone R.diagram) a)).symm
  have h₁ : IsHomotopyLimit c ↔
      simplicialGeometricWeakEquivalences (limit.lift _ (valueCone R.diagram)) := by
    rw [isHomotopyLimit_kanQuillen_iff c R' (limit.isLimit _), hcomp]
    exact ⟨fun h ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ hv h,
      fun h ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ hv h⟩
  have h₂ := (relativeNerve_covariantZigzag_of_weakEquivalence hG hR R.hom
    hw).sectionRestriction_iff (𝟙 _) (nerveMap (OrdinaryLeftCone.incl C))
  exact (isLimitDiagram_iff_sections c hF hc).trans (h₂.trans ((hasInverse_iff _ hR _).trans
    ((sectionRestriction_iff_support R.fibrant).trans
      ((support_iff_valueCone R.diagram).trans h₁.symm))))

end

end HigherToposTheory
