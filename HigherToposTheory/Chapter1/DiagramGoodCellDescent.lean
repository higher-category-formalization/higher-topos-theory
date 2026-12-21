module

public import HigherToposTheory.Chapter1.GoodCellTreePresentation
import HigherToposTheory.Chapter1.LowerCellSubtrees
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Descent along the original component trees

The ordinary specialization of the proof of HTT Lemma A.3.3.3 uses small
lower stages of the good trees of the actual components of a natural
transformation. Under a structure map, a compact stage factors into a
small stage of the target tree, and existing comparison squares descend
together with that factorization.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory
namespace CellTree.GoodPresentation

variable {A : Type u} [Category.{v} A] [HasColimitsOfSize.{w,w} A]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] {S : MorphismProperty A}
  {X Y : A} {P : Under X} {Q : Under Y}

variable (T : GoodPresentation S κ Q)

/-- The cocone of small lower colimits ending at the chosen target under the root. -/
noncomputable abbrev smallStageCocone : Cocone (smallLowerSetDiagram T.tree.diagram κ) :=
  (smallLowerSetCocone T.tree.diagram κ).extend T.totalIso.hom

/-- The actual small lower stages recover the original arrow. -/
noncomputable def smallStageIsColimit : IsColimit T.smallStageCocone :=
  (isColimit_smallLowerSetCocone T.tree.diagram κ T.good.predecessors).ofIsoColimit
    (Cocone.ext T.totalIso)

/-- For a change of root by precomposition the same stage legs are colimiting.
The indexing category is connected, so both forgetful functors create these colimits. -/
private noncomputable def smallStageIsColimit_map (a : X ⟶ Y) :
    IsColimit ((Under.map a).mapCocone T.smallStageCocone) := by
  letI : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  letI : IsFiltered (SmallLowerSet T.Vertex κ) := isFiltered_of_isCardinalFiltered _ κ
  letI : IsConnected (SmallLowerSet T.Vertex κ) := IsFiltered.isConnected _
  apply isColimitOfReflects (Under.forget X)
  exact isColimitOfPreserves (Under.forget Y) T.smallStageIsColimit

/-- A map out of a compact object under the source factors through a small
lower stage of the target over the given change of root. -/
theorem exists_stageFactor [IsCardinalPresentable P κ] (a : X ⟶ Y)
    (h : P ⟶ (Under.map a).obj Q) (B : SmallLowerSet T.Vertex κ) :
    ∃ (D : SmallLowerSet T.Vertex κ) (_ : B ≤ D)
      (lift : P ⟶ (Under.map a).obj ((smallLowerSetDiagram T.tree.diagram κ).obj D)),
      lift ≫ (Under.map a).map (T.smallStageCocone.ι.app D) = h := by
  let : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  obtain ⟨D, d, lift, hlift⟩ :=
    IsCardinalPresentable.exists_hom_above_of_isColimit κ (T.smallStageIsColimit_map a) h B
  exact ⟨D, leOfHom d, lift, hlift⟩

/-- A factorization with a previously prescribed map on a compact object
descends as a square using the actual small-stage inclusion. -/
theorem exists_stageSquare {P' : Under X} [IsCardinalPresentable P κ]
    [IsCardinalPresentable P' κ] (a : X ⟶ Y) (B : SmallLowerSet T.Vertex κ)
    (i : P ⟶ P') (h : P' ⟶ (Under.map a).obj Q)
    (g : P ⟶ (Under.map a).obj ((smallLowerSetDiagram T.tree.diagram κ).obj B))
    (comm : g ≫ (Under.map a).map (T.smallStageCocone.ι.app B) = i ≫ h) :
    ∃ (D : SmallLowerSet T.Vertex κ) (b : B ≤ D)
      (lift : P' ⟶ (Under.map a).obj ((smallLowerSetDiagram T.tree.diagram κ).obj D)),
      i ≫ lift = g ≫ (Under.map a).map (inclusion T.tree.diagram b) ∧
      lift ≫ (Under.map a).map (T.smallStageCocone.ι.app D) = h := by
  let : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  obtain ⟨D, d, lift, hh, hlift⟩ :=
    IsCardinalPresentable.exists_of_square κ (T.smallStageIsColimit_map a) i h g comm.symm
  exact ⟨D, leOfHom d, lift, hh, hlift.symm⟩

/-- Fewer than κ equations between maps out of compact objects can be imposed
at a single later lower stage. Each pair may have a different source and a
different change of root. -/
theorem exists_stageEqualities {I : Type w} (hI : HasCardinalLT I κ)
    (B : SmallLowerSet T.Vertex κ)
    {X : I → A} (a : ∀ i, X i ⟶ Y) (P : ∀ i, Under (X i))
    (hP : ∀ i, IsCardinalPresentable (P i) κ)
    (g h : ∀ i, P i ⟶ (Under.map (a i)).obj ((smallLowerSetDiagram T.tree.diagram κ).obj B))
    (eq : ∀ i, g i ≫ (Under.map (a i)).map (T.smallStageCocone.ι.app B) =
      h i ≫ (Under.map (a i)).map (T.smallStageCocone.ι.app B)) :
    ∃ (D : SmallLowerSet T.Vertex κ) (d : B ≤ D), ∀ i,
      g i ≫ (Under.map (a i)).map (inclusion T.tree.diagram d) =
        h i ≫ (Under.map (a i)).map (inclusion T.tree.diagram d) := by
  let : IsCardinalFiltered (SmallLowerSet T.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  have stages (i : I) : ∃ (D : SmallLowerSet T.Vertex κ) (d : B ⟶ D),
      g i ≫ ((smallLowerSetDiagram T.tree.diagram κ) ⋙ Under.map (a i)).map d =
        h i ≫ ((smallLowerSetDiagram T.tree.diagram κ) ⋙ Under.map (a i)).map d := by
    let := hP i
    exact IsCardinalPresentable.exists_eq_of_isColimit' κ (T.smallStageIsColimit_map (a i))
      (g i) (h i) (eq i)
  choose D d hd using stages
  obtain ⟨E, e, b, hb⟩ := IsCardinalFiltered.wideSpan d hI
  refine ⟨E, leOfHom b, fun i ↦ ?_⟩
  let L := (smallLowerSetDiagram T.tree.diagram κ) ⋙ Under.map (a i)
  change g i ≫ L.map b = h i ≫ L.map b
  rw [← hb i, L.map_comp, ← Category.assoc, ← Category.assoc, hd i]

/-- Adding a κ-small difference to a lower stage is an actual pushout of a compact
arrow. The old stage can have any size. -/
theorem inclusion_pushout_of_smallDifference [IsCardinalAccessibleCategory.{w} A κ]
    (G : MorphismProperty A) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hcompact : G ≤ compactArrows S κ) {B E : Set T.Vertex}
    (hB : IsLowerSet B) (hE : IsLowerSet E) (hBE : B ⊆ E)
    (hsmall : HasCardinalLT (↥(E \ B)) κ) :
    (compactArrows S κ).pushouts (inclusion T.tree.diagram hBE).right := by
  have hmem : weakSaturation.{w} G (inclusion T.tree.diagram hBE).right := by
    apply weakSaturation_le (G := compactArrows S κ) (fun _ _ g hg ↦ ?_)
      _ (T.tree.inclusion_mem_weakSaturation hB hE hBE)
    exact hG.symm ▸ hg.1
  obtain ⟨U, V, d, a, b, hU, hV, sq, hd⟩ :=
    exists_compact_pushout_of_under_presentable G κ
      (fun x ↦ (hcompact _ x.property).2.1) (fun x ↦ (hcompact _ x.property).2.2)
      hmem (T.good.presentable_inclusion hB hE hBE hsmall)
  exact (compactArrows S κ).pushouts_mk sq.flip ⟨hG ▸ hd, hU, hV⟩

end CellTree.GoodPresentation

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A]
  [HasColimitsOfSize.{w,w} A] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {S : MorphismProperty A} {F H : J ⥤ A}

/-- Present the actual components of the original natural transformation under
their literal sources, with the same cardinal and generating class throughout. -/
noncomputable def diagramGoodCellTrees [IsCardinalAccessibleCategory.{w} A κ] (hκ : Cardinal.aleph0 < κ)
    (G : MorphismProperty A) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hcompact : G ≤ compactArrows S κ) (f : F ⟶ H) (hf : ∀ j, S (f.app j))
    (j : J) : CellTree.GoodPresentation S κ (Under.mk (f.app j)) :=
  Classical.choice (CellTree.exists_goodCellTree_of_generators hκ G hG hcompact (hf j))

namespace DiagramLowerStages

variable {V : Type w} [PartialOrder V] {C : Type*} [Category* C]

/-- The designated upper stage gives a cocone over any sequence of smaller stages. -/
@[expose] noncomputable def unionCocone (L : SmallLowerSet V κ ⥤ C)
    (chain : ℕ ⥤ SmallLowerSet V κ) (E : SmallLowerSet V κ)
    (h : ∀ n, chain.obj n ≤ E) : Cocone (chain ⋙ L) where
  pt := L.obj E
  ι.app n := L.map (homOfLE (h n))
  ι.naturality n m g := by
    change L.map (chain.map g) ≫ L.map _ = L.map _ ≫ 𝟙 (L.obj E)
    rw [Category.comp_id, ← L.map_comp]
    congr 1

/-- The stage data used by countable descent. This also applies when a stage
is an arrow between two lower colimits. -/
structure Presentation (Q : Under (T := A) X) where
  Vertex : Type w
  [order : PartialOrder Vertex]
  stages : SmallLowerSet Vertex κ ⥤ Under X
  legs : stages ⟶ (Functor.const _).obj Q
  isColimit : IsColimit (Cocone.mk Q legs)
  compact : ∀ B, IsCardinalPresentable (stages.obj B) κ
  union (chain : ℕ ⥤ SmallLowerSet Vertex κ) (E : SmallLowerSet Vertex κ)
      (h : (E.val : Set Vertex) = ⋃ n, ((chain.obj n).val : Set Vertex)) :
      IsColimit (unionCocone stages chain E (fun n ↦ by
        change ((chain.obj n).val : Set Vertex) ⊆ (E.val : Set Vertex)
        exact h.symm ▸ Set.subset_iUnion (fun m : ℕ ↦ ((chain.obj m).val : Set Vertex)) n))

attribute [instance] Presentation.order

variable {X Y : A} {Q : Under Y} (D : Presentation (κ := κ) Q)

/-- The stage cocone at the original target. -/
noncomputable abbrev Presentation.target : Cocone D.stages := Cocone.mk Q D.legs

private noncomputable def Presentation.target_isColimit_map (a : X ⟶ Y) :
    IsColimit ((Under.map a).mapCocone D.target) := by
  letI : IsCardinalFiltered (SmallLowerSet D.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  letI : IsFiltered (SmallLowerSet D.Vertex κ) := isFiltered_of_isCardinalFiltered _ κ
  letI : IsConnected (SmallLowerSet D.Vertex κ) := IsFiltered.isConnected _
  apply isColimitOfReflects (Under.forget X)
  exact isColimitOfPreserves (Under.forget Y) D.isColimit

/-- A map out of a compact object under the source factors through a small
lower stage of the target over the given change of root. -/
theorem Presentation.exists_factor {P : Under X} [IsCardinalPresentable P κ] (a : X ⟶ Y)
    (h : P ⟶ (Under.map a).obj Q) (B : SmallLowerSet D.Vertex κ) :
    ∃ (E : SmallLowerSet D.Vertex κ) (_ : B ≤ E)
      (lift : P ⟶ (Under.map a).obj (D.stages.obj E)),
      lift ≫ (Under.map a).map (D.target.ι.app E) = h := by
  let : IsCardinalFiltered (SmallLowerSet D.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  obtain ⟨D, d, lift, hlift⟩ :=
    IsCardinalPresentable.exists_hom_above_of_isColimit κ (D.target_isColimit_map a) h B
  exact ⟨D, leOfHom d, lift, hlift⟩

/-- Fewer than κ equations between maps out of compact objects can be imposed
at a single later lower stage. Each pair may have a different source and a
different change of root. -/
theorem Presentation.exists_equalities {I : Type w} (hI : HasCardinalLT I κ)
    (B : SmallLowerSet D.Vertex κ)
    {X : I → A} (a : ∀ i, X i ⟶ Y) (P : ∀ i, Under (X i))
    (hP : ∀ i, IsCardinalPresentable (P i) κ)
    (g h : ∀ i, P i ⟶ (Under.map (a i)).obj (D.stages.obj B))
    (eq : ∀ i, g i ≫ (Under.map (a i)).map (D.target.ι.app B) =
      h i ≫ (Under.map (a i)).map (D.target.ι.app B)) :
    ∃ (E : SmallLowerSet D.Vertex κ) (d : B ≤ E), ∀ i,
      g i ≫ (Under.map (a i)).map (D.stages.map (homOfLE d)) =
        h i ≫ (Under.map (a i)).map (D.stages.map (homOfLE d)) := by
  let : IsCardinalFiltered (SmallLowerSet D.Vertex κ) κ := isCardinalFiltered_smallLowerSet
  have stages (i : I) : ∃ (E : SmallLowerSet D.Vertex κ) (d : B ⟶ E),
      g i ≫ (D.stages ⋙ Under.map (a i)).map d =
        h i ≫ (D.stages ⋙ Under.map (a i)).map d := by
    let := hP i
    exact IsCardinalPresentable.exists_eq_of_isColimit' κ (D.target_isColimit_map (a i))
      (g i) (h i) (eq i)
  choose W d hd using stages
  obtain ⟨E, e, b, hb⟩ := IsCardinalFiltered.wideSpan d hI
  refine ⟨E, leOfHom b, fun i ↦ ?_⟩
  let L := D.stages ⋙ Under.map (a i)
  change g i ≫ L.map b = h i ≫ L.map b
  rw [← hb i, L.map_comp, ← Category.assoc, ← Category.assoc, hd i]


variable {f : F ⟶ H} (P : ∀ j : J, Presentation (κ := κ) (Under.mk (f.app j)))

private theorem exists_stageMap {x y : J} (a : x ⟶ y)
    (B : SmallLowerSet (P x).Vertex κ) (D : SmallLowerSet (P y).Vertex κ) :
    ∃ (E : SmallLowerSet (P y).Vertex κ) (_ : D ≤ E)
      (h : ((P x).stages.obj B).right ⟶
        ((P y).stages.obj E).right),
      ((P x).stages.obj B).hom ≫ h =
        F.map a ≫ ((P y).stages.obj E).hom ∧
      h ≫ ((P y).target.ι.app E).right =
        ((P x).target.ι.app B).right ≫ H.map a := by
  let source := (P x).stages.obj B
  let : IsCardinalPresentable source κ := (P x).compact B
  let h : source ⟶ (Under.map (F.map a)).obj (P y).target.pt :=
    Under.homMk (((P x).target.ι.app B).right ≫ H.map a) (by
      rw [← Category.assoc, Under.w]
      exact (f.naturality a).symm)
  obtain ⟨E, hDE, g, hg⟩ := (P y).exists_factor (F.map a) h D
  exact ⟨E, hDE, g.right, Under.w g, congrArg Under.Hom.right hg⟩

private theorem exists_stageMaps (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (P j).Vertex κ) :
    ∃ (E : ∀ j, SmallLowerSet (P j).Vertex κ) (_ : ∀ j, B j ≤ E j)
      (h : ∀ {x y : J}, (x ⟶ y) →
        (((P x).stages.obj (B x)).right ⟶
        ((P y).stages.obj (E y)).right)),
      ∀ {x y : J} (a : x ⟶ y),
        ((P x).stages.obj (B x)).hom ≫ h a =
          F.map a ≫ ((P y).stages.obj (E y)).hom ∧
        h a ≫ ((P y).target.ι.app (E y)).right =
          ((P x).target.ι.app (B x)).right ≫ H.map a := by
  classical
  let incoming (y : J) := Σ x : J, x ⟶ y
  have size (y : J) : HasCardinalLT (incoming y) κ := hJ.of_injective
    (fun a ↦ Arrow.mk a.2) (by
      rintro ⟨x, a⟩ ⟨x', b⟩ h
      have hx : x = x' := congrArg Comma.left h
      subst x'
      exact congrArg (Sigma.mk x) ((Arrow.mk_inj _ _).1 h))
  choose D hBD g hg using fun (y : J) (a : incoming y) ↦
    exists_stageMap P a.2 (B a.1) (B y)
  let inst (y : J) : IsCardinalFiltered (SmallLowerSet (P y).Vertex κ) κ :=
    isCardinalFiltered_smallLowerSet
  let E (y : J) := IsCardinalFiltered.max (D y) (size y)
  let hDE (y : J) (a : incoming y) : D y a ≤ E y :=
    leOfHom (IsCardinalFiltered.toMax (D y) (size y) a)
  refine ⟨E, fun y ↦ (hBD y ⟨y, 𝟙 y⟩).trans (hDE y ⟨y, 𝟙 y⟩),
    fun {x y} a ↦ g y ⟨x, a⟩ ≫ ((P y).stages.map (homOfLE (hDE y ⟨x, a⟩))).right,
    fun {x y} a ↦ ?_⟩
  let m := (P y).stages.map (homOfLE (hDE y ⟨x, a⟩))
  have hw : m ≫ (P y).target.ι.app (E y) =
      (P y).target.ι.app (D y ⟨x, a⟩) := (P y).target.w (homOfLE (hDE y ⟨x, a⟩))
  constructor
  · exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m.right) (hg y ⟨x, a⟩).1).trans
        ((Category.assoc _ _ _).trans (congrArg (F.map a ≫ ·) (Under.w m)))))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (g y ⟨x, a⟩ ≫ ·) (congrArg Under.Hom.right hw)).trans (hg y ⟨x, a⟩).2)

private abbrev StageFamily := ∀ j, SmallLowerSet (P j).Vertex κ

private noncomputable abbrev stage (j : J) (B : SmallLowerSet (P j).Vertex κ) :=
  (P j).stages.obj B

private noncomputable abbrev transition (j : J) {B E : SmallLowerSet (P j).Vertex κ}
    (h : B ≤ E) := (P j).stages.map (homOfLE h)

private noncomputable abbrev stageLeg (j : J) (B : SmallLowerSet (P j).Vertex κ) :=
  (P j).target.ι.app B

omit [HasColimitsOfSize.{w,w} A] in
@[reassoc (attr := simp)]
private theorem transition_stageLeg (j : J) {B E : SmallLowerSet (P j).Vertex κ} (h : B ≤ E) :
    (transition P j h).right ≫ (stageLeg P j E).right = (stageLeg P j B).right :=
  congrArg Under.Hom.right ((P j).target.w (homOfLE h))

omit [HasColimitsOfSize.{w,w} A] in
@[reassoc (attr := simp)]
private theorem transition_root (j : J) {B E : SmallLowerSet (P j).Vertex κ} (h : B ≤ E) :
    (stage P j B).hom ≫ (transition P j h).right = (stage P j E).hom :=
  Under.w _

private structure StageStep (B : StageFamily P) where
  next : StageFamily P
  le_next : ∀ j, B j ≤ next j
  map {x y : J} (a : x ⟶ y) : (stage P x (B x)).right ⟶ (stage P y (next y)).right
  root {x y : J} (a : x ⟶ y) :
    (stage P x (B x)).hom ≫ map a = F.map a ≫ (stage P y (next y)).hom
  leg {x y : J} (a : x ⟶ y) :
    map a ≫ (stageLeg P y (next y)).right = (stageLeg P x (B x)).right ≫ H.map a

attribute [reassoc] StageStep.root StageStep.leg
attribute [local simp] StageStep.root StageStep.root_assoc StageStep.leg StageStep.leg_assoc

private noncomputable def firstStageStep (hJ : HasCardinalLT (Arrow J) κ) (B : StageFamily P) :
    StageStep P B := Classical.choice <| by
  obtain ⟨E, hBE, g, eq⟩ := exists_stageMaps P hJ B
  exact ⟨⟨E, hBE, g, fun a ↦ (eq a).1, fun a ↦ (eq a).2⟩⟩

private structure StageExtension {B : StageFamily P} (m : StageStep P B) where
  step : StageStep P m.next
  unit (j : J) :
    m.map (𝟙 j) ≫ (transition P j (step.le_next j)).right =
      (transition P j ((m.le_next j).trans (step.le_next j))).right
  naturality {x y : J} (a : x ⟶ y) :
    (transition P x (m.le_next x)).right ≫ step.map a =
      m.map a ≫ (transition P y (step.le_next y)).right
  comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z) :
    m.map a ≫ step.map b = m.map (a ≫ b) ≫ (transition P z (step.le_next z)).right

/-- The domains of the comparisons at a target consist of the identity,
the incoming arrows and the composable pairs ending there. -/
private inductive StageRelation (z : J)
  | unit
  | naturality (x : J) (a : x ⟶ z)
  | comp (x y : J) (a : x ⟶ y) (b : y ⟶ z)

private def StageRelation.source {z : J} : StageRelation z → J
  | .unit => z
  | .naturality x _ => x
  | .comp x _ _ _ => x

private def StageRelation.arrow {z : J} (r : StageRelation z) : r.source ⟶ z :=
  match r with
  | .unit => 𝟙 z
  | .naturality _ a => a
  | .comp _ _ a b => a ≫ b

private theorem StageRelation.small (hJ : HasCardinalLT (Arrow J) κ) (z : J) :
    HasCardinalLT (StageRelation z) κ := by
  let e : StageRelation z → Option (Arrow J ⊕ (Arrow J × Arrow J)) := fun
    | .unit => none
    | .naturality _ a => some (.inl (Arrow.mk a))
    | .comp _ _ a b => some (.inr (Arrow.mk a, Arrow.mk b))
  have he : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp [e] at h ⊢
    · rename_i x a x' b
      have hx : x = x' := congrArg Comma.left h
      subst x'
      exact ⟨rfl, heq_of_eq ((Arrow.mk_inj _ _).1 h)⟩
    · rename_i x y a b x' y' a' b'
      have hx : x = x' := congrArg Comma.left h.1
      have hy : y = y' := congrArg Comma.right h.1
      subst x'
      subst y'
      exact ⟨rfl, rfl, heq_of_eq ((Arrow.mk_inj _ _).1 h.1), heq_of_eq ((Arrow.mk_inj _ _).1 h.2)⟩
  let hκ := (Fact.out : κ.IsRegular).aleph0_le
  exact ((hasCardinalLT_option_iff _ κ hκ).2
    ((hasCardinalLT_sum_iff _ _ κ hκ).2 ⟨hJ, hasCardinalLT_prod hκ hJ hJ⟩)).of_injective e he

set_option backward.isDefEq.respectTransparency false in
private noncomputable def extendStageStep (hJ : HasCardinalLT (Arrow J) κ)
    {B : StageFamily P} (m : StageStep P B) : StageExtension P m := Classical.choice <| by
  let n := firstStageStep P hJ m.next
  let left (z : J) (r : StageRelation z) :
      (stage P r.source (B r.source)).right ⟶ (stage P z (n.next z)).right :=
    match r with
    | .unit => m.map (𝟙 z) ≫ (transition P z (n.le_next z)).right
    | .naturality x a => (transition P x (m.le_next x)).right ≫ n.map a
    | .comp _ _ a b => m.map a ≫ n.map b
  let right (z : J) (r : StageRelation z) :
      (stage P r.source (B r.source)).right ⟶ (stage P z (n.next z)).right :=
    match r with
    | .unit => (transition P z ((m.le_next z).trans (n.le_next z))).right
    | .naturality _ a => m.map a ≫ (transition P z (n.le_next z)).right
    | .comp _ _ a b => m.map (a ≫ b) ≫ (transition P z (n.le_next z)).right
  have hLeft (z : J) (r : StageRelation z) :
      (stage P r.source (B r.source)).hom ≫ left z r =
        F.map r.arrow ≫ (stage P z (n.next z)).hom := by
    cases r with
    | unit => simp [left, StageRelation.source, StageRelation.arrow]
    | naturality x a =>
      change (stage P x (B x)).hom ≫ ((transition P x (m.le_next x)).right ≫ n.map a) = _
      rw [← Category.assoc, transition_root]
      exact n.root a
    | comp x y a b => simp [left, StageRelation.source, StageRelation.arrow, F.map_comp]
  have hRight (z : J) (r : StageRelation z) :
      (stage P r.source (B r.source)).hom ≫ right z r =
        F.map r.arrow ≫ (stage P z (n.next z)).hom := by
    cases r <;> simp [right, StageRelation.source, StageRelation.arrow]
  let l (z : J) (r : StageRelation z) :
      stage P r.source (B r.source) ⟶ (Under.map (F.map r.arrow)).obj (stage P z (n.next z)) :=
    Under.homMk (left z r) (hLeft z r)
  let r (z : J) (q : StageRelation z) :
      stage P q.source (B q.source) ⟶ (Under.map (F.map q.arrow)).obj (stage P z (n.next z)) :=
    Under.homMk (right z q) (hRight z q)
  have hWhole (z : J) (q : StageRelation z) :
      l z q ≫ (Under.map (F.map q.arrow)).map (stageLeg P z (n.next z)) =
        r z q ≫ (Under.map (F.map q.arrow)).map (stageLeg P z (n.next z)) := by
    apply Under.UnderMorphism.ext
    change left z q ≫ (stageLeg P z (n.next z)).right =
      right z q ≫ (stageLeg P z (n.next z)).right
    cases q with
    | unit => simp [left, right, StageRelation.source]
    | naturality x a =>
      dsimp only [left, right]
      rw [Category.assoc, n.leg]
      calc
        _ = ((transition P x (m.le_next x)).right ≫ (stageLeg P x (m.next x)).right) ≫ H.map a :=
          (Category.assoc _ _ _).symm
        _ = (stageLeg P x (B x)).right ≫ H.map a :=
          congrArg (· ≫ H.map a) (transition_stageLeg P x (m.le_next x))
        _ = m.map a ≫ (stageLeg P z (m.next z)).right := (m.leg a).symm
        _ = m.map a ≫ ((transition P z (n.le_next z)).right ≫ (stageLeg P z (n.next z)).right) :=
          congrArg (m.map a ≫ ·) (transition_stageLeg P z (n.le_next z)).symm
        _ = _ := (Category.assoc _ _ _).symm
    | comp x y a b => simp [left, right, Category.assoc, H.map_comp]
  choose E hNE hEq using fun z ↦
    (P z).exists_equalities (StageRelation.small hJ z) (n.next z)
      (fun q ↦ F.map q.arrow) (fun q ↦ stage P q.source (B q.source))
      (fun q ↦ (P q.source).compact (B q.source))
      (l z) (r z) (hWhole z)
  let extra (z : J) := (transition P z (hNE z)).right
  let step : StageStep P m.next :=
    ⟨E, fun z ↦ (n.le_next z).trans (hNE z), fun {x y} a ↦ n.map a ≫ extra y,
      fun a ↦ by simp [extra], fun a ↦ by simp [extra, Category.assoc]⟩
  have eq (z : J) (q : StageRelation z) : left z q ≫ extra z = right z q ≫ extra z :=
    congrArg Under.Hom.right (hEq z q)
  have hTrans (z : J) {U V W : SmallLowerSet (P z).Vertex κ} (h : U ≤ V) (k : V ≤ W) :
      (transition P z h).right ≫ (transition P z k).right = (transition P z (h.trans k)).right :=
    congrArg Under.Hom.right ((P z).stages.map_comp (homOfLE h) (homOfLE k)).symm
  refine ⟨⟨step, fun z ↦ ?_, fun {x y} a ↦ ?_, fun {x y z} a b ↦ ?_⟩⟩
  · simpa only [step, left, right, Category.assoc, extra, hTrans] using eq z .unit
  · simpa only [step, left, right, Category.assoc, extra, hTrans] using eq y (.naturality x a)
  · simpa only [step, left, right, Category.assoc, extra, hTrans] using eq z (.comp x y a b)

/-- A κ-small slice consists of actual lower stages and a diagram structure
compatible with the source and target of the original natural transformation. -/
structure Slice where
  support (j : J) : SmallLowerSet (P j).Vertex κ
  map {x y : J} (a : x ⟶ y) :
    ((P x).stages.obj (support x)).right ⟶
    ((P y).stages.obj (support y)).right
  map_id (j : J) : map (𝟙 j) = 𝟙 _
  map_comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z) : map (a ≫ b) = map a ≫ map b
  root {x y : J} (a : x ⟶ y) :
    ((P x).stages.obj (support x)).hom ≫ map a =
      F.map a ≫ ((P y).stages.obj (support y)).hom
  leg {x y : J} (a : x ⟶ y) :
    map a ≫ ((P y).target.ι.app (support y)).right =
      ((P x).target.ι.app (support x)).right ≫ H.map a

private noncomputable def sliceStages (hJ : HasCardinalLT (Arrow J) κ) (B : StageFamily P) :
    ℕ → (D : StageFamily P) × StageStep P D
  | 0 => ⟨B, firstStageStep P hJ B⟩
  | n + 1 =>
    let z := sliceStages hJ B n
    ⟨z.2.next, (extendStageStep P hJ z.2).step⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compact stage systems descend the structure maps and functor equations
simultaneously to a common support at each object. -/
theorem exists_slice (hκ : Cardinal.aleph0 < κ) (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (P j).Vertex κ) :
    ∃ M : Slice P, ∀ j, B j ≤ M.support j := by
  let seq := sliceStages P hJ B
  let stages (j : J) (n : ℕ) : Set (P j).Vertex := (seq n).1 j
  have monotone (j : J) : Monotone (stages j) :=
    monotone_nat_of_le_succ (fun n ↦ (seq n).2.le_next j)
  let E (j : J) : SmallLowerSet (P j).Vertex κ :=
    ⟨⟨⋃ n, stages j n, isLowerSet_iUnion (fun n ↦ ((seq n).1 j).val.lower')⟩,
      hasCardinalLT_iUnion _ (by simpa [HasCardinalLT, Cardinal.mk_nat] using hκ)
        (fun n ↦ ((seq n).1 j).property)⟩
  let chain (j : J) : ℕ ⥤ SmallLowerSet (P j).Vertex κ :=
    (show Monotone (fun n ↦ (seq n).1 j) from monotone j).functor
  let D (j : J) := chain j ⋙ (P j).stages ⋙ Under.forget (F.obj j)
  let c (j : J) : Cocone (D j) := (Under.forget (F.obj j)).mapCocone
    (unionCocone (P j).stages (chain j) (E j) (fun n ↦ Set.subset_iUnion (stages j) n))
  let : IsConnected ℕ := IsFiltered.isConnected _
  let hc (j : J) : IsColimit (c j) := isColimitOfPreserves (Under.forget (F.obj j))
    ((P j).union (chain j) (E j) rfl)
  let inc (j : J) (n : ℕ) := (c j).ι.app n
  have hInc (j : J) (n : ℕ) :
      (transition P j ((seq n).2.le_next j)).right ≫ inc j (n + 1) = inc j n :=
    (c j).w (homOfLE (Nat.le_succ n))
  have hCompInc (j : J) (n : ℕ) :
      (transition P j (((seq n).2.le_next j).trans ((seq (n+1)).2.le_next j))).right ≫
        inc j (n + 2) = inc j n :=
    (c j).w (homOfLE (Nat.le_add_right n 2))
  have hLeg (j : J) (n : ℕ) : inc j n ≫ (stageLeg P j (E j)).right =
      (stageLeg P j ((seq n).1 j)).right :=
    transition_stageLeg P j (B := (seq n).1 j) (E := E j) (Set.subset_iUnion (stages j) n)
  let mapCocone {x y : J} (a : x ⟶ y) : Cocone (D x) :=
    ⟨(c y).pt, NatTrans.ofSequence (fun n ↦ (seq n).2.map a ≫ inc y (n + 1)) (by
      intro n
      change (transition P x ((seq n).2.le_next x)).right ≫
        ((seq (n + 1)).2.map a ≫ inc y (n + 2)) = ((seq n).2.map a ≫ inc y (n + 1)) ≫ 𝟙 _
      rw [← Category.assoc]
      erw [(extendStageStep P hJ (seq n).2).naturality a,
        Category.assoc, hInc y (n + 1), Category.comp_id])⟩
  let map {x y : J} (a : x ⟶ y) := (hc x).desc (mapCocone a)
  have fac {x y : J} (a : x ⟶ y) (n : ℕ) :
      inc x n ≫ map a = (seq n).2.map a ≫ inc y (n + 1) :=
    (hc x).fac (mapCocone a) n
  refine ⟨⟨E, map, ?_, ?_, ?_, ?_⟩, fun j ↦ Set.subset_iUnion (stages j) 0⟩
  · intro j
    apply (hc j).hom_ext
    intro n
    change inc j n ≫ map (𝟙 j) = inc j n ≫ 𝟙 _
    rw [fac, Category.comp_id, ← hInc j (n + 1), ← Category.assoc,
      (extendStageStep P hJ (seq n).2).unit, hCompInc]
  · intro x y z a b
    apply (hc x).hom_ext
    intro n
    change inc x n ≫ map (a ≫ b) = inc x n ≫ (map a ≫ map b)
    rw [fac, ← Category.assoc, fac, Category.assoc, fac, ← Category.assoc]
    erw [(extendStageStep P hJ (seq n).2).comp a b, Category.assoc, hInc z (n + 1)]
  · intro x y a
    have hRoot (j : J) (n : ℕ) : (stage P j ((seq n).1 j)).hom ≫ inc j n =
        (stage P j (E j)).hom := Under.w ((P j).stages.map (homOfLE (Set.subset_iUnion (stages j) n)))
    change (stage P x (E x)).hom ≫ map a = F.map a ≫ (stage P y (E y)).hom
    rw [← hRoot x 0, Category.assoc, fac, ← Category.assoc, (seq 0).2.root,
      Category.assoc]
    exact congrArg (F.map a ≫ ·) (hRoot y 1)
  · intro x y a
    apply (hc x).hom_ext
    intro n
    change inc x n ≫ (map a ≫ (stageLeg P y (E y)).right) =
      inc x n ≫ ((stageLeg P x (E x)).right ≫ H.map a)
    rw [← Category.assoc, fac, Category.assoc, hLeg, ← Category.assoc, hLeg]
    exact (seq n).2.leg a

end DiagramLowerStages

namespace CellTree.GoodPresentation

variable [LocallySmall.{w} A] {f : F ⟶ H}
  (T : ∀ j : J, GoodPresentation S κ (Under.mk (f.app j)))

/-- Regard the small lower colimits of a good tree as a system of stages. -/
@[expose] noncomputable def lowerStagePresentation {X : A} {Q : Under X}
    (T₀ : GoodPresentation S κ Q) : DiagramLowerStages.Presentation (κ := κ) Q where
  Vertex := T₀.Vertex
  stages := smallLowerSetDiagram T₀.tree.diagram κ
  legs := T₀.smallStageCocone.ι
  isColimit := T₀.smallStageIsColimit
  compact B := T₀.good.isCardinalPresentable_restrict B.property
  union chain E h := by
    let stage (n : ℕ) : Set T₀.Vertex := (chain.obj n).val
    let mono : Monotone stage := fun _ _ l ↦ leOfHom (chain.map (homOfLE l))
    exact isColimit_stageCocone T₀.tree.diagram stage mono (B := (E.val : Set T₀.Vertex))
      (fun n ↦ h.symm ▸ Set.subset_iUnion stage n)
      (fun v ↦ Set.mem_iUnion.mp
        (Eq.mp (congrArg (fun B : Set T₀.Vertex ↦ v.val ∈ B) h) v.property))

/-- The actual target structure map of a natural transformation factors on a
chosen κ-small lower stage, retaining the equation over the literal source
structure map. This is the first stage of the diagram-slice construction. -/
theorem exists_diagramStageMap {x y : J} (a : x ⟶ y)
    (B : SmallLowerSet (T x).Vertex κ) (D : SmallLowerSet (T y).Vertex κ) :
    ∃ (E : SmallLowerSet (T y).Vertex κ) (_ : D ≤ E)
      (h : ((smallLowerSetDiagram (T x).tree.diagram κ).obj B).right ⟶
        ((smallLowerSetDiagram (T y).tree.diagram κ).obj E).right),
      ((smallLowerSetDiagram (T x).tree.diagram κ).obj B).hom ≫ h =
        F.map a ≫ ((smallLowerSetDiagram (T y).tree.diagram κ).obj E).hom ∧
      h ≫ ((T y).smallStageCocone.ι.app E).right =
        ((T x).smallStageCocone.ι.app B).right ≫ H.map a :=
  DiagramLowerStages.exists_stageMap (fun j ↦ lowerStagePresentation (T j)) a B D

/-- Factor all structure maps out of the chosen stages at once. Smallness of
the indexing category gives a common larger support at each target. -/
theorem exists_diagramStageMaps (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (T j).Vertex κ) :
    ∃ (E : ∀ j, SmallLowerSet (T j).Vertex κ) (_ : ∀ j, B j ≤ E j)
      (h : ∀ {x y : J}, (x ⟶ y) →
        (((smallLowerSetDiagram (T x).tree.diagram κ).obj (B x)).right ⟶
        ((smallLowerSetDiagram (T y).tree.diagram κ).obj (E y)).right)),
      ∀ {x y : J} (a : x ⟶ y),
        ((smallLowerSetDiagram (T x).tree.diagram κ).obj (B x)).hom ≫ h a =
          F.map a ≫ ((smallLowerSetDiagram (T y).tree.diagram κ).obj (E y)).hom ∧
        h a ≫ ((T y).smallStageCocone.ι.app (E y)).right =
          ((T x).smallStageCocone.ι.app (B x)).right ≫ H.map a :=
  DiagramLowerStages.exists_stageMaps (fun j ↦ lowerStagePresentation (T j)) hJ B

/-- A κ-small slice consists of actual lower stages and a diagram structure
compatible with the source and target of the original natural transformation. -/
structure SmallSlice where
  support (j : J) : SmallLowerSet (T j).Vertex κ
  map {x y : J} (a : x ⟶ y) :
    ((smallLowerSetDiagram (T x).tree.diagram κ).obj (support x)).right ⟶
    ((smallLowerSetDiagram (T y).tree.diagram κ).obj (support y)).right
  map_id (j : J) : map (𝟙 j) = 𝟙 _
  map_comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z) : map (a ≫ b) = map a ≫ map b
  root {x y : J} (a : x ⟶ y) :
    ((smallLowerSetDiagram (T x).tree.diagram κ).obj (support x)).hom ≫ map a =
      F.map a ≫ ((smallLowerSetDiagram (T y).tree.diagram κ).obj (support y)).hom
  leg {x y : J} (a : x ⟶ y) :
    map a ≫ ((T y).smallStageCocone.ι.app (support y)).right =
      ((T x).smallStageCocone.ι.app (support x)).right ≫ H.map a

variable {T} in
/-- The intermediate diagram on the actual lower-stage colimits. -/
@[expose] noncomputable def SmallSlice.diagram (M : SmallSlice T) : J ⥤ A where
  obj j := ((smallLowerSetDiagram (T j).tree.diagram κ).obj (M.support j)).right
  map := M.map
  map_id := M.map_id
  map_comp := M.map_comp

variable {T} in
/-- The original source factors through the slice by the actual root maps. -/
@[expose] noncomputable def SmallSlice.fromSource (M : SmallSlice T) : F ⟶ M.diagram where
  app j := ((smallLowerSetDiagram (T j).tree.diagram κ).obj (M.support j)).hom
  naturality _ _ a := (M.root a).symm

variable {T} in
/-- The map to the original target uses the canonical legs of the component trees. -/
@[expose] noncomputable def SmallSlice.toTarget (M : SmallSlice T) : M.diagram ⟶ H where
  app j := ((T j).smallStageCocone.ι.app (M.support j)).right
  naturality _ _ a := M.leg a

omit [LocallySmall.{w} A] in
variable {T} in
@[simp]
theorem SmallSlice.fromSource_toTarget (M : SmallSlice T) :
    M.fromSource ≫ M.toTarget = f := by
  ext j
  exact Under.w ((T j).smallStageCocone.ι.app (M.support j))

/-- The ordinary specialization of HTT Lemma A.3.3.15. The chosen small
supports extend simultaneously to an actual small intermediate diagram. -/
theorem exists_smallSlice (hκ : Cardinal.aleph0 < κ) (hJ : HasCardinalLT (Arrow J) κ)
    (B : ∀ j, SmallLowerSet (T j).Vertex κ) :
    ∃ M : SmallSlice T, ∀ j, B j ≤ M.support j := by
  obtain ⟨M, h⟩ := DiagramLowerStages.exists_slice (fun j ↦ lowerStagePresentation (T j)) hκ hJ B
  exact ⟨⟨M.support, M.map, M.map_id, M.map_comp, M.root, M.leg⟩, h⟩

/-- The specified κ-small seeds need not themselves be lower sets. -/
theorem exists_smallSlice_containing (hκ : Cardinal.aleph0 < κ) (hJ : HasCardinalLT (Arrow J) κ)
    {B : ∀ j, Set (T j).Vertex} (hB : ∀ j, HasCardinalLT (B j) κ) :
    ∃ M : SmallSlice T, ∀ j, B j ⊆ (M.support j).val := by
  let D (j : J) := smallLowerClosure (T j).good.predecessors (hB j)
  obtain ⟨M, hM⟩ := exists_smallSlice T hκ hJ D
  exact ⟨M, fun j ↦ (smallLowerClosure_le_iff _ (hB j) _).1 (hM j)⟩

omit [LocallySmall.{w} A] in
variable {T} in
/-- The original source-to-slice map has compact pushout presentations at
each component, even when the source diagram is large. -/
theorem SmallSlice.fromSource_app_pushouts [IsCardinalAccessibleCategory.{w} A κ]
    (M : SmallSlice T) (G : MorphismProperty A) [IsSmall.{w} G]
    (hG : weakSaturation.{w} G = S) (hcompact : G ≤ compactArrows S κ) (j : J) :
    (compactArrows S κ).pushouts (M.fromSource.app j) := by
  let V := (T j).tree
  let B := (M.support j).val
  have hSize : HasCardinalLT (↥((B : Set (T j).Vertex) \ ∅)) κ :=
    (M.support j).property.of_injective (Set.inclusion Set.sdiff_subset) (Set.inclusion_injective _)
  have hp := (T j).inclusion_pushout_of_smallDifference G hG hcompact
    (B := ∅) (E := B) (by simp [IsLowerSet]) B.lower' (Set.empty_subset _) hSize
  let : IsIso V.emptyColimitIso.inv.right :=
    (Under.forget _).map_isIso V.emptyColimitIso.inv
  change (compactArrows S κ).pushouts ((colimit (restrict V.diagram (B : Set _))).hom)
  rw [← V.emptyColimitIso_inv_inclusion_right]
  exact ((compactArrows S κ).pushouts.cancel_left_of_respectsIso _ _).2 hp

end CellTree.GoodPresentation
end HigherToposTheory
