module

public import HigherToposTheory.Chapter1.DiagramGoodCellDescent
import HigherToposTheory.Chapter1.CellTreePairDescent
import HigherToposTheory.Chapter1.LowerSubtreeUnion
import HigherToposTheory.Chapter1.LowerCellSubtrees
public import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Order.Zorn
import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Compatible intersections of diagram slices

The ordinary specialization of HTT Lemma A.3.3.16 descends the canonical
inclusion from the intersection into the full stage as one arrow. Both
components of each equation descend together, including when stage maps
identify different maps from a compact source.
-/

public section

open CategoryTheory Limits MorphismProperty

universe k w v u

namespace HigherToposTheory
namespace CellTree.GoodPresentation

set_option backward.isDefEq.respectTransparency false

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A]
  [HasColimitsOfSize.{w,w} A] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {S : MorphismProperty A} {F H : J ⥤ A} {f : F ⟶ H}
  (T : ∀ j : J, GoodPresentation S κ (Under.mk (f.app j)))

/-- The actual colimit at a lower stage. -/
noncomputable abbrev lowerStage (j : J) (B : LowerSet (T j).Vertex) :=
  colimit (restrict (T j).tree.diagram (B : Set (T j).Vertex))

/-- The original comparison from a lower stage to the target. -/
noncomputable abbrev lowerLeg (j : J) (B : LowerSet (T j).Vertex) :
    lowerStage T j B ⟶ Under.mk (f.app j) :=
  inclusion (T j).tree.diagram (Set.subset_univ _) ≫ (T j).totalIso.hom

/-- A slice with possibly large lower supports on the chosen component trees. -/
structure Slice where
  support (j : J) : LowerSet (T j).Vertex
  map {x y : J} (a : x ⟶ y) : (lowerStage T x (support x)).right ⟶
    (lowerStage T y (support y)).right
  map_id (j : J) : map (𝟙 j) = 𝟙 _
  map_comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z) : map (a ≫ b) = map a ≫ map b
  root {x y : J} (a : x ⟶ y) :
    (lowerStage T x (support x)).hom ≫ map a = F.map a ≫ (lowerStage T y (support y)).hom
  leg {x y : J} (a : x ⟶ y) :
    map a ≫ (lowerLeg T y (support y)).right = (lowerLeg T x (support x)).right ≫ H.map a

variable {T} in
/-- The diagram of actual lower colimits, under the source and over the target. -/
@[expose] noncomputable def Slice.diagram (M : Slice T) : J ⥤ A where
  obj j := (lowerStage T j (M.support j)).right
  map := M.map
  map_id := M.map_id
  map_comp := M.map_comp

variable {T} in
/-- The lower colimit maps from the source of the original transformation. -/
noncomputable def Slice.fromSource (M : Slice T) : F ⟶ M.diagram where
  app j := (lowerStage T j (M.support j)).hom
  naturality _ _ a := (M.root a).symm

variable {T} in
/-- The lower colimit maps into the target of the original transformation. -/
noncomputable def Slice.toTarget (M : Slice T) : M.diagram ⟶ H where
  app j := (lowerLeg T j (M.support j)).right
  naturality _ _ a := M.leg a

variable {T} in
@[simp]
theorem Slice.fromSource_toTarget (M : Slice T) : M.fromSource ≫ M.toTarget = f :=
  NatTrans.ext (funext fun j ↦ Under.w (lowerLeg T j (M.support j)))

/-- Two slices are compatible along an inclusion when the canonical inclusions
of their underlying lower stages are natural. -/
structure Slice.Extends (M N : Slice T) : Prop where
  le (j : J) : M.support j ≤ N.support j
  naturality {x y : J} (a : x ⟶ y) :
    M.map a ≫ (inclusion (T y).tree.diagram (le y)).right =
      (inclusion (T x).tree.diagram (le x)).right ≫ N.map a

variable {T} in
/-- The transition of compatible slices uses the canonical lower inclusions. -/
@[expose] noncomputable def Slice.Extends.hom {M N : Slice T} (e : Slice.Extends T M N) :
    M.diagram ⟶ N.diagram where
  app j := (inclusion (T j).tree.diagram (e.le j)).right
  naturality _ _ a := e.naturality a

section ArrowUnder

variable {X : A}

private abbrev identityArrow (A : Type u) [Category.{v} A] : A ⥤ Arrow A where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)

set_option backward.isDefEq.respectTransparency false in
@[expose] def arrowUnder : Arrow (Under X) ⥤ Under (Arrow.mk (𝟙 X)) where
  obj a := Under.mk (Arrow.homMk (f := Arrow.mk (𝟙 X)) (g := Arrow.mk a.hom.right)
    a.left.hom a.right.hom (by
      change _ = 𝟙 X ≫ _
      rw [Category.id_comp]
      exact Under.w a.hom))
  map {a b} s := Under.homMk
    (Arrow.homMk s.left.right s.right.right (congrArg Under.Hom.right s.w)) (by
      apply Arrow.hom_ext
      · exact Under.w s.left
      · exact Under.w s.right)

set_option backward.isDefEq.respectTransparency false in
@[expose] def underArrow : Under (Arrow.mk (𝟙 X)) ⥤ Arrow (Under X) where
  obj a := Arrow.mk (Under.homMk (U := Under.mk a.hom.left) (V := Under.mk a.hom.right)
    a.right.hom (by
      have h := a.hom.w
      change _ = 𝟙 X ≫ _ at h
      exact h.trans (Category.id_comp _)))
  map {a b} s := Arrow.homMk
    (Under.homMk s.right.left (congrArg Arrow.Hom.left (Under.w s)))
    (Under.homMk s.right.right (congrArg Arrow.Hom.right (Under.w s)))
    (Under.UnderMorphism.ext s.right.w)

@[expose] def arrowUnderEquivalence (X : A) : Arrow (Under X) ≌ Under (Arrow.mk (𝟙 X)) where
  functor := arrowUnder
  inverse := underArrow
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

end ArrowUnder

section IntersectionStages

variable {X Y : A} {g : X ⟶ Y}
  (T₀ : GoodPresentation S κ (Under.mk g)) (B : LowerSet T₀.Vertex)

/-- The leg from a lower support to the original arrow under its source. -/
noncomputable abbrev intersectionTarget :=
  inclusion T₀.tree.diagram (Set.subset_univ (B : Set T₀.Vertex)) ≫ T₀.totalIso.hom

/-- The original source gives a square from its identity arrow to the leg
from the lower colimit to the target. -/
@[expose] noncomputable def intersectionRoot :
    Arrow.mk (𝟙 X) ⟶ Arrow.mk (intersectionTarget T₀ B).right :=
  Arrow.homMk (colimit (restrict T₀.tree.diagram (B : Set T₀.Vertex))).hom g
    ((Under.w (intersectionTarget T₀ B)).trans (Category.id_comp _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Small stages of the arrow from the actual intersection to the ambient
lower stage. Both coordinates use inclusions on the same tree. -/
@[expose] noncomputable def intersectionStages [LocallySmall.{w} A] :
    DiagramLowerStages.Presentation (κ := κ) (Under.mk (intersectionRoot T₀ B)) := by
  let B₀ := B
  let V := T₀.Vertex
  let L := T₀.tree.diagram
  let B : Set V := B₀
  let I := SmallLowerSet V κ
  let E := arrowUnderEquivalence X
  let stage (D : I) : Set V := D.val
  let mono : Monotone stage := fun _ _ h ↦ h
  let D := stagePairs L B stage mono
  let whole : Cocone D := stagePairCocone L B stage mono (Set.subset_univ _)
    (fun _ ↦ Set.inter_subset_left) (fun _ ↦ Set.subset_univ _)
  let : IsCardinalFiltered I κ := isCardinalFiltered_smallLowerSet
  let : IsFiltered I := isFiltered_of_isCardinalFiltered I κ
  let : IsDirectedOrder I := IsFiltered.isDirectedOrder _
  have cover (a : V) : ∃ i : I, a ∈ stage i :=
    ⟨⟨LowerSet.Iic a, hasCardinalLT_Iic a (T₀.good.predecessors a)⟩, le_rfl⟩
  have hWhole : IsColimit whole :=
    isColimit_stagePairCocone L B stage mono (Set.subset_univ _)
      (fun _ ↦ Set.inter_subset_left) (fun _ ↦ Set.subset_univ _)
      (fun a ↦ by obtain ⟨i, hi⟩ := cover a.val; exact ⟨i, a.property, hi⟩)
      (fun a ↦ cover a.val)
  let iso : whole.pt ≅ Arrow.mk (intersectionTarget T₀ B₀) :=
    Arrow.isoMk (Iso.refl _) T₀.totalIso (Category.id_comp _)
  let c := E.functor.mapCocone (whole.extend iso.hom)
  have hc : IsColimit c := isColimitOfPreserves E.functor
    (hWhole.ofIsoColimit (Cocone.ext iso))
  refine ⟨V, D ⋙ E.functor, ?_, ?_, ?_, ?_⟩
  · exact c.ι
  · exact hc
  · intro U
    let : IsCardinalPresentable (colimit (restrict L (B ∩ stage U))) κ :=
      T₀.good.isCardinalPresentable_restrict
        (U.property.of_injective (Set.inclusion Set.inter_subset_right) (Set.inclusion_injective _))
    let : IsCardinalPresentable (colimit (restrict L (stage U))) κ :=
      T₀.good.isCardinalPresentable_restrict U.property
    let : IsCardinalPresentable (D.obj U) κ :=
      Comma.isCardinalPresentable_mk (F₁ := 𝟭 (Under X)) (F₂ := 𝟭 (Under X)) _
    exact isCardinalPresentable_of_equivalence _ κ E
  · intro chain U hU
    let sets (n : ℕ) := stage (chain.obj n)
    let hsets : Monotone sets := fun _ _ h ↦ leOfHom (chain.map (homOfLE h))
    let into (n : ℕ) : sets n ⊆ stage U := by change _ ⊆ (U.val : Set V); rw [hU]; exact Set.subset_iUnion _ n
    let intoInter (n : ℕ) : B ∩ sets n ⊆ B ∩ stage U := fun _ h ↦ ⟨h.1, into n h.2⟩
    have covers (a : stage U) : ∃ n, a.val ∈ sets n := by
      exact Set.mem_iUnion.mp
        (Eq.mp (congrArg (fun C : Set V ↦ a.val ∈ C) hU) a.property)
    apply IsColimit.ofIsoColimit (isColimitOfPreserves E.functor
      (isColimit_stagePairCocone L B sets hsets Set.inter_subset_right intoInter into
        (fun a ↦ by obtain ⟨n, hn⟩ := covers ⟨a.val, a.property.2⟩; exact ⟨n, a.property.1, hn⟩)
        covers))
    exact Cocone.ext (Iso.refl _) (by intro n; simp [DiagramLowerStages.unionCocone]; rfl)

end IntersectionStages

variable [LocallySmall.{w} A] (M : Slice T)

private noncomputable abbrev pairedTarget : J ⥤ Arrow A where
  obj j := Arrow.mk (M.toTarget.app j)
  map a := Arrow.homMk (M.diagram.map a) (H.map a) (M.toTarget.naturality a)
  map_id j := Arrow.hom_ext _ _ (M.diagram.map_id j) (H.map_id j)
  map_comp a b := Arrow.hom_ext _ _ (M.diagram.map_comp a b) (H.map_comp a b)

private noncomputable abbrev pairedMap : F ⋙ identityArrow A ⟶ pairedTarget T M where
  app j := Arrow.homMk (M.fromSource.app j) (f.app j) (by
    change M.fromSource.app j ≫ M.toTarget.app j = 𝟙 _ ≫ f.app j
    rw [Category.id_comp]
    exact NatTrans.congr_app M.fromSource_toTarget j)
  naturality _ _ a := Arrow.hom_ext _ _ (M.fromSource.naturality a) (f.naturality a)

set_option backward.isDefEq.respectTransparency false in
private noncomputable abbrev pairedPresentation (j : J) :
    DiagramLowerStages.Presentation (κ := κ) (Under.mk ((pairedMap T M).app j)) :=
  intersectionStages (T j) (M.support j)

set_option backward.isDefEq.respectTransparency false in
/-- For an arbitrary earlier slice and prescribed small seeds, there is a
small slice whose actual intersection with the earlier slice is compatible
with both. This is the ordinary form of HTT Lemma A.3.3.16. -/
theorem exists_compatible_intersection (hκ : Cardinal.aleph0 < κ)
    (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (T j).Vertex κ) :
    ∃ (N I : Slice T), (∀ j, (B j).val ≤ N.support j) ∧
      (∀ j, HasCardinalLT (N.support j : Set (T j).Vertex) κ) ∧
      (∀ j, I.support j = M.support j ⊓ N.support j) ∧
      Slice.Extends T I M ∧ Slice.Extends T I N := by
  let : HasColimitsOfSize.{w,w} (Arrow A) := by
    change HasColimitsOfSize.{w,w} (Comma (𝟭 A) (𝟭 A))
    infer_instance
  obtain ⟨P, hP⟩ := DiagramLowerStages.exists_slice (pairedPresentation T M) hκ hJ B
  let N : Slice T :=
    ⟨fun j ↦ (P.support j).val, fun a ↦ (P.map a).right,
      fun j ↦ congrArg Arrow.Hom.right (P.map_id j),
      fun a b ↦ congrArg Arrow.Hom.right (P.map_comp a b),
      fun a ↦ congrArg Arrow.Hom.right (P.root a),
      fun a ↦ congrArg Arrow.Hom.right (P.leg a)⟩
  have hCompat {x y : J} (a : x ⟶ y) :
      (P.map a).left ≫ (inclusion (T y).tree.diagram
        (inf_le_left : M.support y ⊓ N.support y ≤ M.support y)).right =
      (inclusion (T x).tree.diagram
        (inf_le_left : M.support x ⊓ N.support x ≤ M.support x)).right ≫ M.map a := by
    have eq := congrArg Arrow.Hom.left (P.leg a)
    change (P.map a).left ≫ (((inclusion (T y).tree.diagram Set.inter_subset_left) ≫ 𝟙 _).right) =
      (((inclusion (T x).tree.diagram Set.inter_subset_left) ≫ 𝟙 _).right) ≫ M.map a at eq
    simpa only [Category.comp_id] using eq
  let I : Slice T :=
    ⟨fun j ↦ M.support j ⊓ N.support j, fun a ↦ (P.map a).left,
      fun j ↦ congrArg Arrow.Hom.left (P.map_id j),
      fun a b ↦ congrArg Arrow.Hom.left (P.map_comp a b),
      fun a ↦ congrArg Arrow.Hom.left (P.root a),
      fun {x y} a ↦ by
        let i (j : J) := inclusion (T j).tree.diagram
          (inf_le_left : M.support j ⊓ N.support j ≤ M.support j)
        have eq (j : J) : (i j).right ≫ (lowerLeg T j (M.support j)).right =
            (lowerLeg T j (M.support j ⊓ N.support j)).right :=
          congrArg Under.Hom.right (inclusion_comp_assoc (T j).tree.diagram inf_le_left
            (Set.subset_univ _) (T j).totalIso.hom)
        rw [← eq y, ← Category.assoc, hCompat a, Category.assoc, M.leg,
          ← Category.assoc, eq x]⟩
  refine ⟨N, I, hP, fun j ↦ (P.support j).property, fun _ ↦ rfl, ?_, ?_⟩
  · exact ⟨fun _ ↦ inf_le_left, hCompat⟩
  · exact ⟨fun _ ↦ inf_le_right, fun a ↦ (P.map a).w⟩


section Union

variable {I M N : Slice T} (e : Slice.Extends T I M) (d : Slice.Extends T I N)
  (hI : ∀ j, I.support j = M.support j ⊓ N.support j)

private noncomputable abbrev unionLeft (j : J) :=
  (inclusion (T j).tree.diagram (le_sup_left : M.support j ≤ M.support j ⊔ N.support j)).right

private noncomputable abbrev unionRight (j : J) :=
  (inclusion (T j).tree.diagram (le_sup_right : N.support j ≤ M.support j ⊔ N.support j)).right

omit [LocallySmall.{w} A] in
include hI in
private theorem unionPushout (j : J) :
    IsPushout (e.hom.app j) (d.hom.app j) (unionLeft T (N := N) j) (unionRight T (M := M) j) := by
  let L := (T j).tree.diagram
  let B := M.support j
  let C := N.support j
  have hj := isPushout_lowerUnion L B.lower' C.lower'
  -- Quantifying over the inclusions permits transport of the intersection support.
  suffices ∀ (K : LowerSet (T j).Vertex) (l : K ≤ B) (r : K ≤ C), K = B ⊓ C →
      IsPushout (inclusion L l).right (inclusion L r).right
        (unionLeft T (M := M) (N := N) j) (unionRight T (M := M) (N := N) j) from
    this _ (e.le j) (d.le j) (hI j)
  intro K l r hk
  subst K
  exact hj.map (Under.forget (F.obj j))

include hI in
private noncomputable def unionMap {x y : J} (a : x ⟶ y) :
    (lowerStage T x (M.support x ⊔ N.support x)).right ⟶
      (lowerStage T y (M.support y ⊔ N.support y)).right :=
  (unionPushout T e d hI x).desc (M.map a ≫ unionLeft T y) (N.map a ≫ unionRight T y) (by
    calc
      _ = I.map a ≫ e.hom.app y ≫ unionLeft T y :=
        (e.hom.naturality_assoc a _).symm
      _ = I.map a ≫ d.hom.app y ≫ unionRight T y :=
        congrArg (I.map a ≫ ·) (unionPushout T e d hI y).w
      _ = _ := d.hom.naturality_assoc a _)

omit [LocallySmall.{w} A] in
@[reassoc]
private theorem left_unionMap {x y : J} (a : x ⟶ y) :
    unionLeft T x ≫ unionMap T e d hI a = M.map a ≫ unionLeft T y :=
  (unionPushout T e d hI x).inl_desc _ _ _

omit [LocallySmall.{w} A] in
@[reassoc]
private theorem right_unionMap {x y : J} (a : x ⟶ y) :
    unionRight T x ≫ unionMap T e d hI a = N.map a ≫ unionRight T y :=
  (unionPushout T e d hI x).inr_desc _ _ _

omit [LocallySmall.{w} A] in
private theorem slice_target {K L : Slice T} (t : Slice.Extends T K L) :
    t.hom ≫ L.toTarget = K.toTarget := by
  ext j
  exact congrArg Under.Hom.right (inclusion_comp_assoc (T j).tree.diagram (t.le j)
    (Set.subset_univ _) (T j).totalIso.hom)

include hI in
/-- The union of two compatible slices is computed by the original
intersection-to-union pushout in each component. -/
noncomputable def Slice.union : Slice T where
  support j := M.support j ⊔ N.support j
  map := unionMap T e d hI
  map_id j := by
    apply (unionPushout T e d hI j).hom_ext
    · rw [left_unionMap, M.map_id, Category.id_comp, Category.comp_id]
    · rw [right_unionMap, N.map_id, Category.id_comp, Category.comp_id]
  map_comp a b := by
    apply (unionPushout T e d hI _).hom_ext
    · rw [left_unionMap, M.map_comp, Category.assoc, left_unionMap_assoc, left_unionMap]
    · rw [right_unionMap, N.map_comp, Category.assoc, right_unionMap_assoc, right_unionMap]
  root {x y} a := by
    have hr (j : J) : (lowerStage T j (M.support j)).hom ≫ unionLeft T (N := N) j =
        (lowerStage T j (M.support j ⊔ N.support j)).hom :=
      Under.w (inclusion (T j).tree.diagram le_sup_left)
    rw [← hr x, Category.assoc, left_unionMap, ← Category.assoc, M.root, Category.assoc, hr y]
  leg {x y} a := by
    have hl (j : J) : unionLeft T (N := N) j ≫ (lowerLeg T j (M.support j ⊔ N.support j)).right =
        (lowerLeg T j (M.support j)).right :=
      congrArg Under.Hom.right (inclusion_comp_assoc (T j).tree.diagram le_sup_left
        (Set.subset_univ _) (T j).totalIso.hom)
    have hr (j : J) : unionRight T (M := M) j ≫ (lowerLeg T j (M.support j ⊔ N.support j)).right =
        (lowerLeg T j (N.support j)).right :=
      congrArg Under.Hom.right (inclusion_comp_assoc (T j).tree.diagram le_sup_right
        (Set.subset_univ _) (T j).totalIso.hom)
    apply (unionPushout T e d hI x).hom_ext
    · change unionLeft T (N := N) x ≫ (unionMap T e d hI a ≫ _) =
        unionLeft T (N := N) x ≫ (_ ≫ H.map a)
      rw [left_unionMap_assoc, hl, ← Category.assoc (unionLeft T (N := N) x), hl]
      exact M.leg a
    · change unionRight T (M := M) x ≫ (unionMap T e d hI a ≫ _) =
        unionRight T (M := M) x ≫ (_ ≫ H.map a)
      rw [right_unionMap_assoc, hr, ← Category.assoc (unionRight T (M := M) x), hr]
      exact N.leg a

omit [LocallySmall.{w} A] in
/-- The first slice maps into the actual union by the component inclusions. -/
theorem Slice.extends_union_left : Slice.Extends T M (Slice.union T e d hI) :=
  ⟨fun _ ↦ le_sup_left, fun a ↦ (left_unionMap T e d hI a).symm⟩

omit [LocallySmall.{w} A] in
/-- The second slice maps into the actual union by the component inclusions. -/
theorem Slice.extends_union_right : Slice.Extends T N (Slice.union T e d hI) :=
  ⟨fun _ ↦ le_sup_right, fun a ↦ (right_unionMap T e d hI a).symm⟩

omit [LocallySmall.{w} A] in
/-- The square of the canonical inclusion transformations is a pushout. -/
theorem Slice.isPushout_union :
    IsPushout e.hom d.hom (Slice.extends_union_left T e d hI).hom
      (Slice.extends_union_right T e d hI).hom :=
  IsPushout.of_forall_isPushout_app (unionPushout T e d hI)

end Union

section DirectedUnion

variable {K : Type k} [Preorder K] [IsDirectedOrder K] [Nonempty K]
  (M : K → Slice T) (compatible : ∀ {i j}, i ≤ j → Slice.Extends T (M i) (M j))

/-- The functor of compatible slices with their actual inclusions. -/
noncomputable def sliceDiagram : K ⥤ J ⥤ A where
  obj i := (M i).diagram
  map a := (compatible (leOfHom a)).hom
  map_id i := by
    ext j
    exact congrArg Under.Hom.right (inclusion_refl (T j).tree.diagram _)
  map_comp a b := by
    ext j
    exact congrArg Under.Hom.right (inclusion_comp (T j).tree.diagram
      ((compatible (leOfHom a)).le j) ((compatible (leOfHom b)).le j)).symm

private def unionSupport (j : J) : LowerSet (T j).Vertex :=
  ⟨⋃ i, (M i).support j, isLowerSet_iUnion (fun i ↦ ((M i).support j).lower')⟩

omit [LocallySmall.{w} A] [Preorder K] [IsDirectedOrder K] [Nonempty K] in
private theorem le_unionSupport (i : K) (j : J) : (M i).support j ≤ unionSupport T M j :=
  Set.subset_iUnion (fun i ↦ ((M i).support j : Set (T j).Vertex)) i

private noncomputable def componentUnionCocone (j : J) :
    Cocone ((sliceDiagram T M compatible).flip.obj j) := by
  let stage (i : K) : Set (T j).Vertex := (M i).support j
  let ordered : Monotone stage := fun _ _ h ↦ (compatible h).le j
  let : IsFiltered K := inferInstance
  let : IsConnected K := IsFiltered.isConnected _
  exact (Under.forget (F.obj j)).mapCocone
    (stageCoconePreorder (T j).tree.diagram stage ordered (fun i ↦ le_unionSupport T M i j))

private noncomputable def componentUnionIsColimit (j : J) :
    IsColimit (componentUnionCocone T M compatible j) := by
  let stage (i : K) : Set (T j).Vertex := (M i).support j
  let ordered : Monotone stage := fun _ _ h ↦ (compatible h).le j
  let : IsFiltered K := inferInstance
  let : IsConnected K := IsFiltered.isConnected _
  exact isColimitOfPreserves (Under.forget (F.obj j))
    (isColimit_stageUnionCoconePreorder (T j).tree.diagram stage ordered)

/-- The natural inclusions into the directed union. -/
noncomputable def directedUnionCocone : Cocone (sliceDiagram T M compatible) :=
  combineCocones _ (fun j ↦ ⟨componentUnionCocone T M compatible j,
    componentUnionIsColimit T M compatible j⟩)

private noncomputable def directedUnionIsColimit :
    IsColimit (directedUnionCocone T M compatible) :=
  combinedIsColimit _ (fun j ↦ ⟨componentUnionCocone T M compatible j,
    componentUnionIsColimit T M compatible j⟩)

private noncomputable def targetCocone : Cocone (sliceDiagram T M compatible) where
  pt := H
  ι.app i := (M i).toTarget
  ι.naturality i k a := by
    change (compatible (leOfHom a)).hom ≫ (M k).toTarget = (M i).toTarget ≫ 𝟙 _
    rw [Category.comp_id, slice_target]

private noncomputable def directedTarget : (directedUnionCocone T M compatible).pt ⟶ H :=
  (directedUnionIsColimit T M compatible).desc (targetCocone T M compatible)

omit [LocallySmall.{w} A] in
private theorem directedTarget_app (j : J) :
    (directedTarget T M compatible).app j = (lowerLeg T j (unionSupport T M j)).right := by
  apply (componentUnionIsColimit T M compatible j).hom_ext
  intro i
  have h := NatTrans.congr_app ((directedUnionIsColimit T M compatible).fac
    (targetCocone T M compatible) i) j
  exact h.trans (congrArg Under.Hom.right (inclusion_comp_assoc (T j).tree.diagram
    (le_unionSupport T M i j) (Set.subset_univ _) (T j).totalIso.hom)).symm

/-- Compatible slices on a nonempty directed family assemble on the actual
unions of the lower supports. -/
noncomputable def Slice.directedUnion : Slice T where
  support := unionSupport T M
  map := (directedUnionCocone T M compatible).pt.map
  map_id := (directedUnionCocone T M compatible).pt.map_id
  map_comp := (directedUnionCocone T M compatible).pt.map_comp
  root a := by
    let i := Classical.arbitrary K
    have h := ((M i).fromSource ≫ (directedUnionCocone T M compatible).ι.app i).naturality a
    have hr (j : J) : (((M i).fromSource ≫ (directedUnionCocone T M compatible).ι.app i).app j) =
        (lowerStage T j (unionSupport T M j)).hom :=
      Under.w (inclusion (T j).tree.diagram (le_unionSupport T M i j))
    rw [hr, hr] at h
    exact h.symm
  leg a := by
    simpa only [directedTarget_app] using (directedTarget T M compatible).naturality a

omit [LocallySmall.{w} A] in
/-- Each original slice maps into the union by its actual lower inclusions. -/
theorem Slice.extends_directedUnion (i : K) :
    Slice.Extends T (M i) (Slice.directedUnion T M compatible) :=
  ⟨le_unionSupport T M i, fun a ↦ ((directedUnionCocone T M compatible).ι.app i).naturality a⟩

/-- The directed union computes the colimit of the original slice diagrams. -/
noncomputable def Slice.directedUnion_isColimit :
    IsColimit (directedUnionCocone T M compatible) :=
  directedUnionIsColimit T M compatible

end DirectedUnion

omit [LocallySmall.{w} A] in
private theorem Slice.Extends.trans {M N P : Slice T}
    (e : Slice.Extends T M N) (d : Slice.Extends T N P) : Slice.Extends T M P := by
  refine ⟨fun j ↦ (e.le j).trans (d.le j), fun {x y} a ↦ ?_⟩
  have comp (j : J) : (inclusion (T j).tree.diagram (e.le j)).right ≫
      (inclusion (T j).tree.diagram (d.le j)).right =
      (inclusion (T j).tree.diagram ((e.le j).trans (d.le j))).right :=
    congrArg Under.Hom.right (inclusion_comp (T j).tree.diagram (e.le j) (d.le j))
  rw [← comp y, ← comp x, ← Category.assoc, e.naturality, Category.assoc, d.naturality, Category.assoc]

/-- A specified family of small supports can be added to an earlier slice.
The changes in all components are simultaneously small. -/
theorem Slice.exists_extension (hκ : Cardinal.aleph0 < κ) (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (T j).Vertex κ) :
    ∃ (P : Slice T) (_ : Slice.Extends T M P), (∀ j, (B j).val ≤ P.support j) ∧
      ∀ j, HasCardinalLT (↥((P.support j : Set (T j).Vertex) \ (M.support j : Set (T j).Vertex))) κ := by
  obtain ⟨N, I, hB, hN, hI, e, d⟩ := exists_compatible_intersection T M hκ hJ B
  refine ⟨Slice.union T e d hI, Slice.extends_union_left T e d hI,
    fun j ↦ (hB j).trans le_sup_right, fun j ↦ ?_⟩
  apply (hN j).of_injective (Set.inclusion ?_) (Set.inclusion_injective _)
  rintro a ⟨ha | ha, hn⟩
  · exact (hn ha).elim
  · exact ha


section Exhaustion

private noncomputable abbrev emptyStageIso (j : J) :=
  (Under.forget (F.obj j)).mapIso (T j).tree.emptyColimitIso

omit [LocallySmall.{w} A] in
private theorem emptyStage_leg (j : J) :
    (lowerLeg T j (⊥ : LowerSet (T j).Vertex)).right = (emptyStageIso T j).hom ≫ f.app j := by
  apply (cancel_epi (emptyStageIso T j).inv).mp
  change (T j).tree.emptyColimitIso.inv.right ≫ _ =
    (emptyStageIso T j).inv ≫ (emptyStageIso T j).hom ≫ f.app j
  rw [Iso.inv_hom_id_assoc, CellTree.emptyColimitIso_inv_right]
  exact Under.w (lowerLeg T j ⊥)

omit [LocallySmall.{w} A] in
private theorem emptyStage_root (j : J) :
    (lowerStage T j (⊥ : LowerSet (T j).Vertex)).hom = (emptyStageIso T j).inv :=
  (T j).tree.emptyColimitIso_inv_right.symm

/-- The empty slice has the original source as its colimit in each component. -/
noncomputable def Slice.empty : Slice T where
  support _ := ⊥
  map {x y} a := (emptyStageIso T x).hom ≫ F.map a ≫ (emptyStageIso T y).inv
  map_id j := by
    rw [F.map_id]
    exact (congrArg ((emptyStageIso T j).hom ≫ ·) (Category.id_comp _)).trans
      (emptyStageIso T j).hom_inv_id
  map_comp a b := by simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  root {x y} a := by
    rw [emptyStage_root, emptyStage_root, Iso.inv_hom_id_assoc]
  leg {x y} a := by
    simp only [emptyStage_leg, Category.assoc, Iso.inv_hom_id_assoc, f.naturality]

omit [LocallySmall.{w} A] in
private theorem Slice.Extends.refl (M : Slice T) : Slice.Extends T M M :=
  ⟨fun _ ↦ le_rfl, fun {x y} a ↦ by
    have eq (j : J) := congrArg Under.Hom.right (inclusion_refl (T j).tree.diagram (M.support j))
    simp only [eq x, eq y, Under.id_right, Category.id_comp, Category.comp_id]⟩

omit [LocallySmall.{w} A] in
private theorem Slice.Extends.comp_hom {M N P : Slice T}
    (e : Slice.Extends T M N) (d : Slice.Extends T N P) :
    e.hom ≫ d.hom = (Slice.Extends.trans T e d).hom :=
  NatTrans.ext (funext fun j ↦ congrArg Under.Hom.right
    (inclusion_comp (T j).tree.diagram (e.le j) (d.le j)))

omit [LocallySmall.{w} A] in
private theorem Slice.Extends.source {M N : Slice T} (e : Slice.Extends T M N) :
    M.fromSource ≫ e.hom = N.fromSource :=
  NatTrans.ext (funext fun j ↦ Under.w (inclusion (T j).tree.diagram (e.le j)))

variable {X Y : J ⥤ A} {a : F ⟶ X} {b : H ⟶ Y} {p : X ⟶ Y}

private structure SliceLift (sq : CommSq a f p b) where
  slice : Slice T
  map : slice.diagram ⟶ X
  source : slice.fromSource ≫ map = a
  target : map ≫ p = slice.toTarget ≫ b

variable {sq : CommSq a f p b}

private instance : Preorder (SliceLift T sq) where
  le l m := ∃ e : Slice.Extends T l.slice m.slice, e.hom ≫ m.map = l.map
  le_refl l := ⟨Slice.Extends.refl T l.slice, by
    ext j
    change (inclusion (T j).tree.diagram Set.Subset.rfl).right ≫ l.map.app j = _
    rw [inclusion_refl]
    exact Category.id_comp _⟩
  le_trans l m n := by
    rintro ⟨e, he⟩ ⟨d, hd⟩
    exact ⟨e.trans T d, by rw [← Slice.Extends.comp_hom T e d, Category.assoc, hd, he]⟩

private noncomputable def SliceLift.empty (sq : CommSq a f p b) : SliceLift T sq := by
  let M := Slice.empty T
  let m : M.diagram ⟶ X :=
    ⟨fun j ↦ (emptyStageIso T j).hom ≫ a.app j, fun x y g ↦ by
      change ((emptyStageIso T x).hom ≫ F.map g ≫ (emptyStageIso T y).inv) ≫
          (emptyStageIso T y).hom ≫ a.app y =
        ((emptyStageIso T x).hom ≫ a.app x) ≫ X.map g
      simp only [Category.assoc, Iso.inv_hom_id_assoc, a.naturality]⟩
  refine ⟨M, m, ?_, ?_⟩
  · ext j
    change (lowerStage T j ⊥).hom ≫ (emptyStageIso T j).hom ≫ a.app j = _
    rw [emptyStage_root, Iso.inv_hom_id_assoc]
  · ext j
    change ((emptyStageIso T j).hom ≫ a.app j) ≫ p.app j =
      (lowerLeg T j ⊥).right ≫ b.app j
    rw [emptyStage_leg, Category.assoc, Category.assoc]
    exact congrArg ((emptyStageIso T j).hom ≫ ·) (NatTrans.congr_app sq.w j)

private noncomputable def SliceLift.directedUnion {K : Type k} [Preorder K]
    [IsDirectedOrder K] [Nonempty K] (L : K → SliceLift T sq) (hL : Monotone L) : SliceLift T sq := by
  let M (i : K) := (L i).slice
  let compatible {i j : K} (h : i ≤ j) : Slice.Extends T (M i) (M j) := (hL h).choose
  let C := directedUnionCocone T M compatible
  let hc := Slice.directedUnion_isColimit T M compatible
  let u : Cocone (sliceDiagram T M compatible) :=
    ⟨X, ⟨fun i ↦ (L i).map, fun i j t ↦ by
      change (compatible (leOfHom t)).hom ≫ (L j).map = (L i).map ≫ 𝟙 _
      rw [Category.comp_id]
      exact (hL (leOfHom t)).choose_spec⟩⟩
  refine ⟨Slice.directedUnion T M compatible, hc.desc u, ?_, ?_⟩
  · let i := Classical.arbitrary K
    change (Slice.directedUnion T M compatible).fromSource ≫ hc.desc u = _
    have h := Slice.Extends.source T (Slice.extends_directedUnion T M compatible i)
    change (M i).fromSource ≫ C.ι.app i = _ at h
    rw [← h, Category.assoc, hc.fac]
    exact (L i).source
  · apply hc.hom_ext
    intro i
    rw [← Category.assoc, hc.fac, ← Category.assoc]
    exact (L i).target.trans (congrArg (· ≫ b)
      (slice_target T (Slice.extends_directedUnion T M compatible i))).symm

omit [LocallySmall.{w} A] in
private theorem SliceLift.le_directedUnion {K : Type k} [Preorder K]
    [IsDirectedOrder K] [Nonempty K] (L : K → SliceLift T sq) (hL : Monotone L) (i : K) :
    L i ≤ SliceLift.directedUnion T L hL := by
  let M (i : K) := (L i).slice
  let compatible {i j : K} (h : i ≤ j) : Slice.Extends T (M i) (M j) := (hL h).choose
  exact ⟨Slice.extends_directedUnion T M compatible i,
    (Slice.directedUnion_isColimit T M compatible).fac _ i⟩

/-- The lifting form of the exhaustion of the chosen component trees. A
lift across every compatible extension with small new supports gives a
lift for the original map. Compatible partial lifts glue at directed unions
of arbitrary size, and a maximal lift exhausts all the vertices. -/
theorem hasLiftingProperty_of_slice_extensions (hκ : Cardinal.aleph0 < κ)
    (hJ : HasCardinalLT (Arrow J) κ) (p : X ⟶ Y)
    (step : ∀ {M N : Slice T} (e : Slice.Extends T M N),
      (∀ j, HasCardinalLT (↥((N.support j : Set (T j).Vertex) \ (M.support j : Set (T j).Vertex))) κ) →
      HasLiftingProperty e.hom p) : HasLiftingProperty f p := by
  classical
  refine ⟨fun {a b} sq ↦ ?_⟩
  let L := SliceLift T sq
  let : Nonempty L := ⟨SliceLift.empty T sq⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := L) (fun chain hc hn ↦ by
    let : Nonempty chain := hn.to_subtype
    let : IsDirectedOrder chain := ⟨fun i j ↦ by
      rcases hc.total i.property j.property with h | h
      · exact ⟨j, h, le_rfl⟩
      · exact ⟨i, le_rfl, h⟩⟩
    exact ⟨SliceLift.directedUnion T (fun i : chain ↦ i.val) (fun _ _ h ↦ h),
      fun l hl ↦ SliceLift.le_directedUnion T (fun i : chain ↦ i.val) (fun _ _ h ↦ h) ⟨l, hl⟩⟩)
  have full (j : J) : m.slice.support j = ⊤ := by
    apply le_antisymm le_top
    intro v _
    let seed (z : J) : SmallLowerSet (T z).Vertex κ := if h : z = j then
      h.symm ▸ ⟨LowerSet.Iic v, hasCardinalLT_Iic v ((T j).good.predecessors v)⟩
      else ⟨⊥, show HasCardinalLT (↥(∅ : Set (T z).Vertex)) κ from
        hasCardinalLT_of_finite _ κ hκ.le⟩
    obtain ⟨N, e, hseed, hsmall⟩ := Slice.exists_extension T m.slice hκ hJ seed
    let : HasLiftingProperty e.hom p := step e hsmall
    let s : CommSq m.map e.hom p (N.toTarget ≫ b) :=
      ⟨by rw [m.target, ← Category.assoc, slice_target]⟩
    let n : L := ⟨N, s.lift, by rw [← Slice.Extends.source T e, Category.assoc, s.fac_left, m.source],
      s.fac_right⟩
    obtain ⟨back, _⟩ := hm (show m ≤ n from ⟨e, s.fac_left⟩)
    apply back.le j (hseed j ?_)
    rw [show (seed j).val = LowerSet.Iic v by simp [seed]]
    exact le_rfl
  have : IsIso m.slice.toTarget := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    generalize h : m.slice.support j = B
    suffices ∀ (B : LowerSet (T j).Vertex), B = ⊤ → IsIso (lowerLeg T j B).right from this _ (full j)
    intro B hB
    subst B
    have h : (lowerLeg T j ⊤).right = (T j).totalIso.hom.right := by
      change (inclusion (T j).tree.diagram Set.Subset.rfl ≫ (T j).totalIso.hom).right = _
      rw [inclusion_refl, Category.id_comp]
    rw [h]
    exact (Under.forget _).map_isIso (T j).totalIso.hom
  refine CommSq.HasLift.mk' ⟨inv m.slice.toTarget ≫ m.map, ?_, ?_⟩
  · calc
      _ = (m.slice.fromSource ≫ m.slice.toTarget) ≫ inv m.slice.toTarget ≫ m.map :=
        congrArg (· ≫ inv m.slice.toTarget ≫ m.map) m.slice.fromSource_toTarget.symm
      _ = _ := by rw [Category.assoc, IsIso.hom_inv_id_assoc, m.source]
  · rw [Category.assoc, m.target, IsIso.inv_hom_id_assoc]

end Exhaustion

end CellTree.GoodPresentation
end HigherToposTheory
