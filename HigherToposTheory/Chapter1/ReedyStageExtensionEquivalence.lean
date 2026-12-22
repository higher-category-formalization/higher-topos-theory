module

public import HigherToposTheory.Chapter1.ReedyFactorizationNerve
public import HigherToposTheory.Chapter1.ReedyLatchingEnlargement
public import HigherToposTheory.Chapter1.ReedyStageExtension
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Categorical equivalence, naturality, and exact scope of HTT Corollary A.2.9.15

[HTT Corollary A.2.9.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855)
(April 9, 2017, printed pp. 837–838) relates extensions of a diagram across one stage of a
good filtration of a Reedy category to factorizations of the canonical latching-to-matching
map.

Building on `HigherToposTheory.Chapter1.ReedyStageExtension`, this module establishes:
1. Direct connection to `ReedyCategory.GoodFiltration` (HTT Notation A.2.9.11), the
   Notation A.2.9.7 latching and matching objects (`latchingObjects`, `MatchingIndex`), and
   the Remark A.2.9.10 enlarged over/undercategory finality/initiality comparisons.
2. Naturality of stage extensions (`stageNatTransEquiv`), extending natural transformations
   across one Reedy stage, and the full equivalence of categories between strict extensions
   and the bi-comma category of factorizations `L_J(X) ⟶ C ⟶ M_J(X)`.
3. The stage-lifting and stage-factorization equivalences used in the proof of
   HTT Proposition A.2.9.19.
4. The exact necessity-and-sufficiency characterization showing that the Hub #2852
   endomorphism condition (`left_endomorphism` and `right_endomorphism` at the adjoined
   object) is both necessary and sufficient for the stage extension correspondence.
-/

universe u v w z

public section

open CategoryTheory Limits

namespace HigherToposTheory

namespace ReedyCategory

variable {J : Type u} [Category.{v} J]

/-! ## Filtration stages and `GoodFiltration` bridge -/

/-- The pure good-filtration conditions at a single adjoined object `j` over an earlier
full subcategory `P`, without any endomorphism restriction at `j`. -/
structure FiltrationStage (R : ReedyCategory J) (P : ObjectProperty J) (j : J) : Prop where
  earlier : ∀ ⦃X Y : J⦄, reedyStep R.left R.right X Y → P Y → P X
  predecessors : ∀ ⦃X : J⦄, reedyStep R.left R.right X j → P X
  new_not_earlier : ¬ P j

/-- Every corrected `StageExtension` forgets to a pure `FiltrationStage`. -/
theorem StageExtension.toFiltrationStage {R : ReedyCategory J} {P : ObjectProperty J} {j : J}
    (h : R.StageExtension P j) : R.FiltrationStage P j :=
  ⟨h.earlier, h.predecessors, h.new_not_earlier⟩

/-- Adding the Hub #2852 endomorphism conditions at `j` promotes a `FiltrationStage`
to a `StageExtension`. -/
theorem FiltrationStage.toStageExtension {R : ReedyCategory J} {P : ObjectProperty J} {j : J}
    (h : R.FiltrationStage P j)
    (hLeft : ∀ f : j ⟶ j, R.left f → f = 𝟙 j)
    (hRight : ∀ f : j ⟶ j, R.right f → f = 𝟙 j) :
    R.StageExtension P j :=
  ⟨h.earlier, h.predecessors, h.new_not_earlier, hLeft, hRight⟩

/-- In a `FiltrationStage`, no object of `P` lies above `j` in the Reedy ordering. -/
theorem FiltrationStage.not_precedes_of_mem {R : ReedyCategory J} {P : ObjectProperty J} {j : J}
    (h : R.FiltrationStage P j) {X : J} (hX : P X) : ¬ R.Precedes j X := by
  intro hp
  have hj : P j := by
    induction hp with
    | refl => exact hX
    | tail _ step ih => exact ih (h.earlier step hX)
  exact h.new_not_earlier hj

/-- Every factorization of a map from `P` into `j` has middle object in `P`, requiring only
the pure filtration conditions. -/
theorem FiltrationStage.factor_in_mem {R : ReedyCategory J} {P : ObjectProperty J} {j : J}
    (h : R.FiltrationStage P j) {X : J} (hX : P X) {f : X ⟶ j}
    (d : R.left.MapFactorizationData R.right f) : P d.Z := by
  by_cases hz : d.Z = j
  · cases d with
    | mk Z i p fac hi hp =>
      dsimp only at hz
      subst Z
      exact False.elim (h.new_not_earlier (h.earlier (reedyStep_iff.2
        ⟨fun e ↦ h.new_not_earlier (e.symm ▸ hX), Or.inr ⟨i, hi⟩⟩) hX))
  · exact h.predecessors (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)

/-- Every factorization of a map from `j` into `P` has middle object in `P`. -/
theorem FiltrationStage.factor_out_mem {R : ReedyCategory J} {P : ObjectProperty J} {j : J}
    (h : R.FiltrationStage P j) {Y : J} (hY : P Y) {f : j ⟶ Y}
    (d : R.left.MapFactorizationData R.right f) : P d.Z :=
  R.factorizationMiddle_mem P h.earlier d hY

namespace GoodFiltration

variable {R : ReedyCategory J}

/-- Every ordinal stage `β` of a `GoodFiltration` satisfies the pure `FiltrationStage` axioms. -/
theorem filtrationStage (F : GoodFiltration R) (β : Set.Iio F.length) :
    R.FiltrationStage (F.earlier β) (F.adjoined β) where
  earlier _ _ step hY := (F.strictMono (.single step)).trans hY
  predecessors _ step := F.earlier_of_strictLower β (.single step)
  new_not_earlier := by
    change ¬ (F.stage (F.stage.symm β)).val < β.val
    rw [F.stage.apply_symm_apply]
    exact lt_irrefl _

/-- Every ordinal stage `β` of a `GoodFiltration` satisfying the Hub #2852 endomorphism
conditions at the adjoined object yields a `StageExtension`. -/
theorem stageExtension (F : GoodFiltration R) (β : Set.Iio F.length)
    (hLeft : ∀ f : F.adjoined β ⟶ F.adjoined β, R.left f → f = 𝟙 _)
    (hRight : ∀ f : F.adjoined β ⟶ F.adjoined β, R.right f → f = 𝟙 _) :
    R.StageExtension (F.earlier β) (F.adjoined β) :=
  (F.filtrationStage β).toStageExtension hLeft hRight

/-- The stage `F.atStage β` has literally the same object predicate as
`enlargedStageProperty (F.earlier β) (F.adjoined β)`. -/
theorem atStage_eq_enlargedStageProperty (F : GoodFiltration R) (β : Set.Iio F.length) :
    F.atStage β = enlargedStageProperty (F.earlier β) (F.adjoined β) := by
  funext X
  exact propext (F.atStage_iff β X)

/-- The inclusion of `J_{<β}` into `J_β` in a good filtration. -/
@[expose] def earlierToAtStage (F : GoodFiltration R) (β : Set.Iio F.length) :
    (F.earlier β).FullSubcategory ⥤ (F.atStage β).FullSubcategory :=
  ObjectProperty.ιOfLE (fun _ h ↦ le_of_lt h)

/-- The canonical isomorphism of categories identifying `(F.atStage β).FullSubcategory` with
`(enlargedStageProperty (F.earlier β) (F.adjoined β)).FullSubcategory`. -/
@[expose] def atStageEquivEnlarged (F : GoodFiltration R) (β : Set.Iio F.length) :
    (F.atStage β).FullSubcategory ≌
      (enlargedStageProperty (F.earlier β) (F.adjoined β)).FullSubcategory where
  functor := ObjectProperty.ιOfLE (fun X hX ↦ (F.atStage_iff β X).1 hX)
  inverse := ObjectProperty.ιOfLE (fun X hX ↦ (F.atStage_iff β X).2 hX)
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

theorem earlierToAtStage_comp_atStageEquivEnlarged (F : GoodFiltration R) (β : Set.Iio F.length) :
    F.earlierToAtStage β ⋙ (F.atStageEquivEnlarged β).functor =
      earlierToEnlargedStage (F.earlier β) (F.adjoined β) := rfl

theorem earlierToEnlargedStage_comp_atStageEquivEnlarged_inv
    (F : GoodFiltration R) (β : Set.Iio F.length) :
    earlierToEnlargedStage (F.earlier β) (F.adjoined β) ⋙ (F.atStageEquivEnlarged β).inverse =
      F.earlierToAtStage β := rfl

end GoodFiltration

/-! ## Comparison with Notation A.2.9.7 latching/matching objects and Remark A.2.9.10 -/

section NotationComparison

variable (R : ReedyCategory J) {P : ObjectProperty J} {j : J}

/-- The Notation A.2.9.7 latching index `(R.latchingObjects j).FullSubcategory` is strictly
isomorphic to the stage latching index `R.LatchingIndex`. -/
@[expose] def latchingObjectsEquivStageLatchingIndex (h : R.FiltrationStage P j) :
    (R.latchingObjects j).FullSubcategory ≌ R.LatchingIndex (P := P) (j := j) where
  functor :=
    { obj a :=
        let x : P.FullSubcategory :=
          ⟨a.obj.left.obj,
            h.predecessors (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)⟩
        ⟨CostructuredArrow.mk (Y := x) (a.obj.hom.hom : P.ι.obj x ⟶ j), a.obj.hom.property⟩
      map f := ObjectProperty.homMk
        (CostructuredArrow.homMk (ObjectProperty.homMk f.hom.left.hom)
          (congrArg (fun t ↦ t.hom) (Over.w f.hom)))
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj a :=
        let f : (⟨a.obj.left.obj⟩ : WideSubcategory R.right) ⟶ ⟨j⟩ := ⟨a.obj.hom, a.property⟩
        ⟨Over.mk f, fun e ↦ h.new_not_earlier (e ▸ a.obj.left.property)⟩
      map f := ObjectProperty.homMk
        (Over.homMk ⟨f.hom.left.hom, R.latchingIndex_map_right f⟩
          (WideSubcategory.hom_ext R.right f.hom.w))
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

/-- The Notation A.2.9.7 matching index `R.MatchingIndex j` is strictly isomorphic to the
stage matching index `R.StageMatchingIndex`. -/
@[expose] def matchingIndexEquivStageMatchingIndex (h : R.FiltrationStage P j) :
    R.MatchingIndex j ≌ R.StageMatchingIndex (P := P) (j := j) where
  functor :=
    { obj a :=
        let y : P.FullSubcategory :=
          ⟨a.obj.right,
            h.predecessors (reedyStep_iff.2 ⟨a.property.2, Or.inr ⟨a.obj.hom, a.property.1⟩⟩)⟩
        ⟨StructuredArrow.mk (Y := y) (a.obj.hom : j ⟶ P.ι.obj y), a.property.1⟩
      map f := ObjectProperty.homMk
        (StructuredArrow.homMk (ObjectProperty.homMk f.hom.right) (Under.w f.hom))
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj a :=
        ⟨Under.mk a.obj.hom, a.property,
          fun e ↦ h.new_not_earlier (e ▸ a.obj.right.property)⟩
      map f := ObjectProperty.homMk (Under.homMk f.hom.right.hom f.hom.w)
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

variable {D : Type w} [Category.{z} D]

/-- The Notation A.2.9.7 latching diagram for a functor `X : P.FullSubcategory ⥤ D`
defined only on the earlier stage `P` (as noted in HTT Corollary A.2.9.15). -/
@[expose] def notationLatchingDiagram (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D) :
    (R.latchingObjects j).FullSubcategory ⥤ D :=
  (R.latchingObjectsEquivStageLatchingIndex h).functor ⋙ R.latchingDiagram (j := j) X

/-- The Notation A.2.9.7 matching diagram for a functor `X : P.FullSubcategory ⥤ D`
defined only on the earlier stage `P`. -/
@[expose] def notationMatchingDiagram (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D) :
    R.MatchingIndex j ⥤ D :=
  (R.matchingIndexEquivStageMatchingIndex h).functor ⋙ R.stageMatchingDiagram (j := j) X

/-- For the restriction of a global diagram `Y : J ⥤ D`, `notationLatchingDiagram` is
literally the Book's `rightSieveDiagram Y (R.latchingObjects j)`. -/
theorem notationLatchingDiagram_restrict (h : R.FiltrationStage P j) (Y : J ⥤ D) :
    R.notationLatchingDiagram h (P.ι ⋙ Y) = rightSieveDiagram Y (R.latchingObjects j) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    change Y.map _ = 𝟙 _ ≫ Y.map _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]; rfl)

/-- For the restriction of a global diagram `Y : J ⥤ D`, `notationMatchingDiagram` is
literally the Book's `R.matchingDiagram Y j`. -/
theorem notationMatchingDiagram_restrict (h : R.FiltrationStage P j) (Y : J ⥤ D) :
    R.notationMatchingDiagram h (P.ι ⋙ Y) = R.matchingDiagram Y j :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    change Y.map _ = 𝟙 _ ≫ Y.map _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]; rfl)

/-- Canonical isomorphism identifying the Notation A.2.9.7 latching object of `X` with
the stage latching colimit `colimit (R.latchingDiagram X)`. -/
noncomputable def notationLatchingIso (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (R.notationLatchingDiagram h X)] :
    colimit (R.notationLatchingDiagram h X) ≅ colimit (R.latchingDiagram (j := j) X) :=
  Functor.Final.colimitIso (R.latchingObjectsEquivStageLatchingIndex h).functor
    (R.latchingDiagram (j := j) X)

@[reassoc (attr := simp)]
theorem notationLatchingIso_ι (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (R.notationLatchingDiagram h X)]
    (a : (R.latchingObjects j).FullSubcategory) :
    colimit.ι (R.notationLatchingDiagram h X) a ≫ (R.notationLatchingIso h X).hom =
      colimit.ι (R.latchingDiagram (j := j) X)
        ((R.latchingObjectsEquivStageLatchingIndex h).functor.obj a) :=
  Functor.Final.ι_colimitIso_hom _ _ a

/-- Canonical isomorphism identifying the Notation A.2.9.7 matching object of `X` with
the stage matching limit `limit (R.stageMatchingDiagram X)`. -/
noncomputable def notationMatchingIso (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D)
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (R.notationMatchingDiagram h X)] :
    limit (R.notationMatchingDiagram h X) ≅ limit (R.stageMatchingDiagram (j := j) X) :=
  Functor.Initial.limitIso (R.matchingIndexEquivStageMatchingIndex h).functor
    (R.stageMatchingDiagram (j := j) X)

@[reassoc (attr := simp)]
theorem notationMatchingIso_inv_π (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D)
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (R.notationMatchingDiagram h X)]
    (a : R.MatchingIndex j) :
    (R.notationMatchingIso h X).inv ≫ limit.π (R.notationMatchingDiagram h X) a =
      limit.π (R.stageMatchingDiagram (j := j) X)
        ((R.matchingIndexEquivStageMatchingIndex h).functor.obj a) :=
  limit.pre_π (R.stageMatchingDiagram (j := j) X)
    (R.matchingIndexEquivStageMatchingIndex h).functor a

/-- The canonical map `α : L_J(X) ⟶ M_J(X)` between the Notation A.2.9.7 latching and
matching objects of `X : P.FullSubcategory ⥤ D`. -/
noncomputable def notationLatchingToMatching (h : R.FiltrationStage P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (R.notationLatchingDiagram h X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (R.notationMatchingDiagram h X)] :
    colimit (R.notationLatchingDiagram h X) ⟶ limit (R.notationMatchingDiagram h X) :=
  (R.notationLatchingIso h X).hom ≫ R.latchingToMatching (j := j) X ≫
    (R.notationMatchingIso h X).inv

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem notationLatchingToMatching_ι_π (h : R.FiltrationStage P j) (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (R.notationLatchingDiagram h X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (R.notationMatchingDiagram h X)]
    (a : (R.latchingObjects j).FullSubcategory) (b : R.MatchingIndex j) :
    colimit.ι (R.notationLatchingDiagram h X) a ≫ R.notationLatchingToMatching h X ≫
      limit.π (R.notationMatchingDiagram h X) b =
        X.map (ObjectProperty.homMk
          (X := ((R.latchingObjectsEquivStageLatchingIndex h).functor.obj a).obj.left)
          (Y := ((R.matchingIndexEquivStageMatchingIndex h).functor.obj b).obj.right)
          (a.obj.hom.hom ≫ b.obj.hom)) := by
  rw [notationLatchingToMatching, ← Category.assoc, notationLatchingIso_ι_assoc,
    Category.assoc, Category.assoc, notationMatchingIso_inv_π]
  exact R.latchingToMatching_ι_π X _ _

/-! ### Enlarged overcategory `(J_{<β})/J` and undercategory `(J_{<β})_{J/}` (Remark A.2.9.10) -/

private def earlierOverProperty (P : ObjectProperty J) (j : J) : ObjectProperty (Over j) :=
  fun a ↦ P a.left

private def earlierUnderProperty (P : ObjectProperty J) (j : J) : ObjectProperty (Under j) :=
  fun a ↦ P a.right

private theorem isLatchingEnlargement_earlierOver (h : R.FiltrationStage P j) :
    R.IsLatchingEnlargement (earlierOverProperty P j) where
  contains _ hr hne := h.predecessors (reedyStep_iff.2 ⟨hne, Or.inl ⟨_, hr⟩⟩)
  excludes _ ha := h.not_precedes_of_mem ha

private theorem isMatchingEnlargement_earlierUnder (h : R.FiltrationStage P j) :
    R.IsMatchingEnlargement (earlierUnderProperty P j) where
  contains _ hl hne := h.predecessors (reedyStep_iff.2 ⟨hne, Or.inr ⟨_, hl⟩⟩)
  excludes _ ha := h.not_precedes_of_mem ha

private def earlierOverEquivCostructured (P : ObjectProperty J) (j : J) :
    (earlierOverProperty P j).FullSubcategory ≌ CostructuredArrow P.ι j where
  functor :=
    { obj a :=
        let x : P.FullSubcategory := ⟨a.obj.left, a.property⟩
        CostructuredArrow.mk (Y := x) (a.obj.hom : P.ι.obj x ⟶ j)
      map f := CostructuredArrow.homMk (ObjectProperty.homMk f.hom.left) (Over.w f.hom)
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj a := ⟨Over.mk a.hom, a.left.property⟩
      map f := ObjectProperty.homMk (Over.homMk f.left.hom f.w)
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

private def earlierUnderEquivStructured (P : ObjectProperty J) (j : J) :
    (earlierUnderProperty P j).FullSubcategory ≌ StructuredArrow j P.ι where
  functor :=
    { obj a :=
        let y : P.FullSubcategory := ⟨a.obj.right, a.property⟩
        StructuredArrow.mk (Y := y) (a.obj.hom : j ⟶ P.ι.obj y)
      map f := StructuredArrow.homMk (ObjectProperty.homMk f.hom.right) (Under.w f.hom)
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj a := ⟨Under.mk a.hom, a.right.property⟩
      map f := ObjectProperty.homMk (Under.homMk f.right.hom f.w)
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- By HTT Remark A.2.9.10 (`ReedyLatchingEnlargement`), the inclusion of the stage latching
index into the full overcategory `CostructuredArrow P.ι j` is final. -/
theorem latchingIndexToOver_final (h : R.FiltrationStage P j) :
    (ObjectProperty.ι (fun a : CostructuredArrow P.ι j ↦ R.right a.hom)).Final := by
  let E := R.latchingObjectsEquivStageLatchingIndex h
  let F := R.latchingInclusion (R.isLatchingEnlargement_earlierOver h)
  let G := (earlierOverEquivCostructured P j).functor
  let : F.Final := R.latchingInclusion_final (R.isLatchingEnlargement_earlierOver h)
  have hcomp : E.functor ⋙ ObjectProperty.ι (fun a : CostructuredArrow P.ι j ↦ R.right a.hom) =
      F ⋙ G :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)
  let : (F ⋙ G).Final := inferInstance
  let : (E.functor ⋙ ObjectProperty.ι (fun a : CostructuredArrow P.ι j ↦ R.right a.hom)).Final :=
    hcomp.symm ▸ inferInstance
  exact Functor.final_of_equivalence_comp E.functor _

set_option backward.isDefEq.respectTransparency false in
/-- Dual to `latchingIndexToOver_final`: the inclusion of the stage matching index into the
full undercategory `StructuredArrow j P.ι` is initial. -/
theorem stageMatchingIndexToUnder_initial (h : R.FiltrationStage P j) :
    (ObjectProperty.ι (fun a : StructuredArrow j P.ι ↦ R.left a.hom)).Initial := by
  let E := R.matchingIndexEquivStageMatchingIndex h
  let F := R.matchingInclusion (R.isMatchingEnlargement_earlierUnder h)
  let G := (earlierUnderEquivStructured P j).functor
  let : F.Initial := R.matchingInclusion_initial (R.isMatchingEnlargement_earlierUnder h)
  have hcomp : E.functor ⋙ ObjectProperty.ι (fun a : StructuredArrow j P.ι ↦ R.left a.hom) =
      F ⋙ G :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)
  let : (F ⋙ G).Initial := inferInstance
  let : (E.functor ⋙ ObjectProperty.ι (fun a : StructuredArrow j P.ι ↦ R.left a.hom)).Initial :=
    hcomp.symm ▸ inferInstance
  exact Functor.initial_of_equivalence_comp E.functor _

/-- The stage latching object is canonically isomorphic to `colimit (X |_{(J_{<β})/J})`. -/
noncomputable def latchingIsoEnlargedOverColimit (h : R.FiltrationStage P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (CostructuredArrow.proj P.ι j ⋙ X)] :
    colimit (R.latchingDiagram (j := j) X) ≅ colimit (CostructuredArrow.proj P.ι j ⋙ X) := by
  let := R.latchingIndexToOver_final h
  exact Functor.Final.colimitIso
    (ObjectProperty.ι (fun a : CostructuredArrow P.ι j ↦ R.right a.hom))
    (CostructuredArrow.proj P.ι j ⋙ X)

/-- The stage matching object is canonically isomorphic to `limit (X |_{(J_{<β})_{J/}})`. -/
noncomputable def matchingIsoEnlargedUnderLimit (h : R.FiltrationStage P j)
    (X : P.FullSubcategory ⥤ D)
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (StructuredArrow.proj j P.ι ⋙ X)] :
    limit (R.stageMatchingDiagram (j := j) X) ≅ limit (StructuredArrow.proj j P.ι ⋙ X) := by
  let := R.stageMatchingIndexToUnder_initial h
  exact Functor.Initial.limitIso
    (ObjectProperty.ι (fun a : StructuredArrow j P.ι ↦ R.left a.hom))
    (StructuredArrow.proj j P.ι ⋙ X)

end NotationComparison

/-! ## Functoriality, naturality, and categorical equivalence of HTT Corollary A.2.9.15 -/

section Naturality

set_option backward.isDefEq.respectTransparency false

variable (R : ReedyCategory J) {P : ObjectProperty J} {j : J}
variable {D : Type w} [Category.{z} D]

/-- Action of a natural transformation on earlier diagrams on the stage latching colimit. -/
noncomputable def latchingColimitMap {X₁ X₂ : P.FullSubcategory ⥤ D} (η : X₁ ⟶ X₂)
    [HasColimit (R.latchingDiagram (j := j) X₁)]
    [HasColimit (R.latchingDiagram (j := j) X₂)] :
    colimit (R.latchingDiagram (j := j) X₁) ⟶ colimit (R.latchingDiagram (j := j) X₂) :=
  colimit.desc (R.latchingDiagram (j := j) X₁)
    { pt := colimit (R.latchingDiagram (j := j) X₂)
      ι :=
        { app a := η.app a.obj.left ≫ colimit.ι (R.latchingDiagram (j := j) X₂) a
          naturality a b f := by
            change X₁.map f.hom.left ≫ η.app b.obj.left ≫
              colimit.ι (R.latchingDiagram (j := j) X₂) b =
              (η.app a.obj.left ≫ colimit.ι (R.latchingDiagram (j := j) X₂) a) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, η.naturality, Category.assoc]
            exact congrArg (η.app a.obj.left ≫ ·)
              (colimit.w (R.latchingDiagram (j := j) X₂) f) } }

@[reassoc (attr := simp)]
theorem latchingColimitMap_ι {X₁ X₂ : P.FullSubcategory ⥤ D} (η : X₁ ⟶ X₂)
    [HasColimit (R.latchingDiagram (j := j) X₁)]
    [HasColimit (R.latchingDiagram (j := j) X₂)]
    (a : R.LatchingIndex (P := P) (j := j)) :
    colimit.ι (R.latchingDiagram (j := j) X₁) a ≫ R.latchingColimitMap η =
      η.app a.obj.left ≫ colimit.ι (R.latchingDiagram (j := j) X₂) a :=
  colimit.ι_desc _ a

@[simp]
theorem latchingColimitMap_id (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)] :
    R.latchingColimitMap (P := P) (j := j) (𝟙 X) = 𝟙 _ := by
  apply colimit.hom_ext
  intro a
  rw [R.latchingColimitMap_ι, Category.comp_id]
  exact Category.id_comp _

@[simp]
theorem latchingColimitMap_comp {X₁ X₂ X₃ : P.FullSubcategory ⥤ D}
    (η₁ : X₁ ⟶ X₂) (η₂ : X₂ ⟶ X₃)
    [HasColimit (R.latchingDiagram (j := j) X₁)]
    [HasColimit (R.latchingDiagram (j := j) X₂)]
    [HasColimit (R.latchingDiagram (j := j) X₃)] :
    R.latchingColimitMap (P := P) (j := j) (η₁ ≫ η₂) =
      R.latchingColimitMap (P := P) (j := j) η₁ ≫ R.latchingColimitMap (P := P) (j := j) η₂ := by
  apply colimit.hom_ext
  intro a
  rw [R.latchingColimitMap_ι, R.latchingColimitMap_ι_assoc, R.latchingColimitMap_ι,
    ← Category.assoc]
  rfl

/-- Action of a natural transformation on earlier diagrams on the stage matching limit. -/
noncomputable def matchingLimitMap {X₁ X₂ : P.FullSubcategory ⥤ D} (η : X₁ ⟶ X₂)
    [HasLimit (R.stageMatchingDiagram (j := j) X₁)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₂)] :
    limit (R.stageMatchingDiagram (j := j) X₁) ⟶ limit (R.stageMatchingDiagram (j := j) X₂) :=
  limit.lift (R.stageMatchingDiagram (j := j) X₂)
    { pt := limit (R.stageMatchingDiagram (j := j) X₁)
      π :=
        { app b := limit.π (R.stageMatchingDiagram (j := j) X₁) b ≫ η.app b.obj.right
          naturality a b f := by
            change 𝟙 _ ≫ limit.π (R.stageMatchingDiagram (j := j) X₁) b ≫ η.app b.obj.right =
              (limit.π (R.stageMatchingDiagram (j := j) X₁) a ≫ η.app a.obj.right) ≫
                X₂.map f.hom.right
            rw [Category.id_comp, Category.assoc, ← η.naturality, ← Category.assoc]
            exact congrArg (· ≫ η.app b.obj.right)
              (limit.w (R.stageMatchingDiagram (j := j) X₁) f).symm } }

@[reassoc (attr := simp)]
theorem matchingLimitMap_π {X₁ X₂ : P.FullSubcategory ⥤ D} (η : X₁ ⟶ X₂)
    [HasLimit (R.stageMatchingDiagram (j := j) X₁)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₂)]
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    R.matchingLimitMap η ≫ limit.π (R.stageMatchingDiagram (j := j) X₂) b =
      limit.π (R.stageMatchingDiagram (j := j) X₁) b ≫ η.app b.obj.right :=
  limit.lift_π _ b

@[simp]
theorem matchingLimitMap_id (X : P.FullSubcategory ⥤ D)
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    R.matchingLimitMap (P := P) (j := j) (𝟙 X) = 𝟙 _ := by
  apply limit.hom_ext
  intro b
  rw [R.matchingLimitMap_π, Category.id_comp]
  exact Category.comp_id _

@[simp]
theorem matchingLimitMap_comp {X₁ X₂ X₃ : P.FullSubcategory ⥤ D}
    (η₁ : X₁ ⟶ X₂) (η₂ : X₂ ⟶ X₃)
    [HasLimit (R.stageMatchingDiagram (j := j) X₁)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₂)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₃)] :
    R.matchingLimitMap (P := P) (j := j) (η₁ ≫ η₂) =
      R.matchingLimitMap (P := P) (j := j) η₁ ≫ R.matchingLimitMap (P := P) (j := j) η₂ := by
  apply limit.hom_ext
  intro b
  rw [R.matchingLimitMap_π, Category.assoc, R.matchingLimitMap_π, R.matchingLimitMap_π_assoc]
  rfl

/-- Naturality of the canonical latching-to-matching map `α : L_J(X) ⟶ M_J(X)`. -/
@[reassoc]
theorem latchingToMatching_naturality {X₁ X₂ : P.FullSubcategory ⥤ D} (η : X₁ ⟶ X₂)
    [HasColimit (R.latchingDiagram (j := j) X₁)]
    [HasColimit (R.latchingDiagram (j := j) X₂)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₁)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₂)] :
    R.latchingColimitMap η ≫ R.latchingToMatching (j := j) X₂ =
      R.latchingToMatching (j := j) X₁ ≫ R.matchingLimitMap η := by
  apply colimit.hom_ext
  intro a
  apply limit.hom_ext
  intro b
  rw [Category.assoc, Category.assoc, R.latchingColimitMap_ι_assoc, R.latchingToMatching_ι_π,
    Category.assoc, Category.assoc, R.matchingLimitMap_π, R.latchingToMatching_ι_π_assoc]
  exact (η.naturality (ObjectProperty.homMk (a.obj.hom ≫ b.obj.hom))).symm

/-- The canonical extraction map sending a strict extension on `(enlargedStageProperty P j).FullSubcategory`
to its latching-matching factorization, defined without any stage or endomorphism hypotheses. -/
noncomputable def enlargedStageExtraction (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (F : {G : (enlargedStageProperty P j).FullSubcategory ⥤ D // earlierToEnlargedStage P j ⋙ G = X}) :
    R.LatchingMatchingFactorization (j := j) X :=
  R.latchingMatchingFactorizationOfDiagram X
    ((stageDiagramEquivFunctors X).symm ⟨stageComparison P j ⋙ F.1, F.2⟩)

theorem enlargedStageExtraction_eq_equiv (h : R.StageExtension P j) (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (F : {G : (enlargedStageProperty P j).FullSubcategory ⥤ D // earlierToEnlargedStage P j ⋙ G = X}) :
    R.enlargedStageExtraction X F = R.enlargedStageFunctorEquivLatchingMatching h X F :=
  (R.enlargedStageFunctorEquivLatchingMatching_apply h X F).symm

@[simp]
theorem enlargedStageExtraction_obj (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (F : {G : (enlargedStageProperty P j).FullSubcategory ⥤ D // earlierToEnlargedStage P j ⋙ G = X}) :
    (R.enlargedStageExtraction X F).obj = F.1.obj ⟨j, Or.inr rfl⟩ := by
  rw [enlargedStageExtraction, R.latchingMatchingFactorizationOfDiagram_obj,
    stageDiagramEquivFunctors_symm_obj]
  rfl

/-- The canonical incoming latching map of a functor on the enlarged stage. -/
noncomputable def stageIncoming (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))] :
    colimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F)) ⟶
      F.obj ⟨j, Or.inr rfl⟩ :=
  colimit.desc (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))
    { pt := F.obj ⟨j, Or.inr rfl⟩
      ι :=
        { app a := F.map (ObjectProperty.homMk (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
            (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom)
          naturality a b f := by
            let x : (enlargedStageProperty P j).FullSubcategory :=
              ⟨a.obj.left.obj, Or.inl a.obj.left.property⟩
            let y : (enlargedStageProperty P j).FullSubcategory :=
              ⟨b.obj.left.obj, Or.inl b.obj.left.property⟩
            let z : (enlargedStageProperty P j).FullSubcategory := ⟨j, Or.inr rfl⟩
            change F.map (ObjectProperty.homMk (X := x) (Y := y) f.hom.left.hom) ≫
              F.map (ObjectProperty.homMk (X := y) (Y := z) b.obj.hom) =
              F.map (ObjectProperty.homMk (X := x) (Y := z) a.obj.hom) ≫ 𝟙 _
            rw [Category.comp_id, ← F.map_comp]
            exact congrArg F.map (ObjectProperty.hom_ext _ f.hom.w) } }

@[reassoc (attr := simp)]
theorem stageIncoming_ι (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    (a : R.LatchingIndex (P := P) (j := j)) :
    colimit.ι (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F)) a ≫
      R.stageIncoming F =
      F.map (ObjectProperty.homMk (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
        (enlargedStageProperty P j).FullSubcategory))
        (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom) :=
  colimit.ι_desc _ a

/-- The canonical outgoing matching map of a functor on the enlarged stage. -/
noncomputable def stageOutgoing (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))] :
    F.obj ⟨j, Or.inr rfl⟩ ⟶
      limit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F)) :=
  limit.lift (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))
    { pt := F.obj ⟨j, Or.inr rfl⟩
      π :=
        { app b := F.map (ObjectProperty.homMk (X := (⟨j, Or.inr rfl⟩ :
            (enlargedStageProperty P j).FullSubcategory))
            (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
              (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)
          naturality a b f := by
            let z : (enlargedStageProperty P j).FullSubcategory := ⟨j, Or.inr rfl⟩
            let x : (enlargedStageProperty P j).FullSubcategory :=
              ⟨a.obj.right.obj, Or.inl a.obj.right.property⟩
            let y : (enlargedStageProperty P j).FullSubcategory :=
              ⟨b.obj.right.obj, Or.inl b.obj.right.property⟩
            change 𝟙 _ ≫ F.map (ObjectProperty.homMk (X := z) (Y := y) b.obj.hom) =
              F.map (ObjectProperty.homMk (X := z) (Y := x) a.obj.hom) ≫
                F.map (ObjectProperty.homMk (X := x) (Y := y) f.hom.right.hom)
            rw [Category.id_comp, ← F.map_comp]
            exact congrArg F.map (ObjectProperty.hom_ext _ f.hom.w.symm) } }

@[reassoc (attr := simp)]
theorem stageOutgoing_π (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    R.stageOutgoing F ≫
      limit.π (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F)) b =
      F.map (ObjectProperty.homMk (X := (⟨j, Or.inr rfl⟩ :
        (enlargedStageProperty P j).FullSubcategory))
        (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
          (enlargedStageProperty P j).FullSubcategory)) b.obj.hom) :=
  limit.lift_π _ b

theorem stageIncoming_comp_stageOutgoing (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))] :
    R.stageIncoming F ≫ R.stageOutgoing F =
      R.latchingToMatching (j := j) (earlierToEnlargedStage P j ⋙ F) := by
  apply colimit.hom_ext
  intro a
  apply limit.hom_ext
  intro b
  rw [Category.assoc, Category.assoc, R.stageIncoming_ι_assoc, R.stageOutgoing_π,
    Category.assoc, R.latchingToMatching_ι_π, ← F.map_comp]
  rfl

theorem enlargedStageExtraction_incoming_eq (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))] :
    (R.enlargedStageExtraction (earlierToEnlargedStage P j ⋙ F) ⟨F, rfl⟩).incoming ≫
      eqToHom (R.enlargedStageExtraction_obj (earlierToEnlargedStage P j ⋙ F) ⟨F, rfl⟩) =
        R.stageIncoming F := by
  apply colimit.hom_ext
  intro a
  rw [R.stageIncoming_ι]
  let X := earlierToEnlargedStage P j ⋙ F
  let G : {G : AdjoinedStage P j ⥤ D // earlierStageInclusion P j ⋙ G = X} :=
    ⟨stageComparison P j ⋙ F, rfl⟩
  let S := (stageDiagramEquivFunctors X).symm G
  have h1 : colimit.ι (R.latchingDiagram (j := j) X) a ≫
      (R.latchingMatchingFactorizationOfDiagram X S).incoming ≫
        eqToHom (R.latchingMatchingFactorizationOfDiagram_obj X S) =
      S.map (a := some a.obj.left) (b := none) a.obj.hom :=
    R.latchingMatchingFactorizationOfDiagram_incoming_ι X S a
  have h2 : S.map (a := some a.obj.left) (b := none) a.obj.hom ≫
      eqToHom (stageDiagramEquivFunctors_symm_obj X G) =
      (stageComparison P j ⋙ F).map (InducedCategory.homMk
        (X := (some a.obj.left : AdjoinedStage P j)) (Y := (none : AdjoinedStage P j)) a.obj.hom) :=
    stageDiagramEquivFunctors_symm_map_in (j := j) (stageComparison P j ⋙ F) a.obj.left a.obj.hom
  have h3 : eqToHom (R.enlargedStageExtraction_obj X ⟨F, rfl⟩) =
      eqToHom (R.latchingMatchingFactorizationOfDiagram_obj X S) ≫
        eqToHom (stageDiagramEquivFunctors_symm_obj X G) := by
    rw [eqToHom_trans]
  change colimit.ι (R.latchingDiagram (j := j) X) a ≫
    (R.latchingMatchingFactorizationOfDiagram X S).incoming ≫
      eqToHom (R.enlargedStageExtraction_obj X ⟨F, rfl⟩) = _
  rw [h3, ← Category.assoc, ← Category.assoc, Category.assoc (colimit.ι _ a), h1]
  exact h2

theorem enlargedStageExtraction_outgoing_eq (F : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))] :
    eqToHom (R.enlargedStageExtraction_obj (earlierToEnlargedStage P j ⋙ F) ⟨F, rfl⟩).symm ≫
      (R.enlargedStageExtraction (earlierToEnlargedStage P j ⋙ F) ⟨F, rfl⟩).outgoing =
        R.stageOutgoing F := by
  apply limit.hom_ext
  intro b
  rw [Category.assoc, R.stageOutgoing_π]
  let X := earlierToEnlargedStage P j ⋙ F
  let G : {G : AdjoinedStage P j ⥤ D // earlierStageInclusion P j ⋙ G = X} :=
    ⟨stageComparison P j ⋙ F, rfl⟩
  let S := (stageDiagramEquivFunctors X).symm G
  have h1 : eqToHom (R.latchingMatchingFactorizationOfDiagram_obj X S).symm ≫
      (R.latchingMatchingFactorizationOfDiagram X S).outgoing ≫
        limit.π (R.stageMatchingDiagram (j := j) X) b =
      S.map (a := none) (b := some b.obj.right) b.obj.hom :=
    R.latchingMatchingFactorizationOfDiagram_outgoing_π X S b
  have h2 : eqToHom (stageDiagramEquivFunctors_symm_obj X G).symm ≫
      S.map (a := none) (b := some b.obj.right) b.obj.hom =
      (stageComparison P j ⋙ F).map (InducedCategory.homMk
        (X := (none : AdjoinedStage P j)) (Y := (some b.obj.right : AdjoinedStage P j)) b.obj.hom) :=
    stageDiagramEquivFunctors_symm_map_out (j := j) (stageComparison P j ⋙ F) b.obj.right b.obj.hom
  have h3 : eqToHom (R.enlargedStageExtraction_obj X ⟨F, rfl⟩).symm =
      eqToHom (stageDiagramEquivFunctors_symm_obj X G).symm ≫
        eqToHom (R.latchingMatchingFactorizationOfDiagram_obj X S).symm := by
    rw [eqToHom_trans]
  change eqToHom (R.enlargedStageExtraction_obj X ⟨F, rfl⟩).symm ≫
    (R.latchingMatchingFactorizationOfDiagram X S).outgoing ≫
      limit.π (R.stageMatchingDiagram (j := j) X) b = _
  rw [h3, Category.assoc, h1]
  exact h2

/-- The canonical naturality squares satisfied by the component at `j` of an extension of
a natural transformation `η : F₁|_{P} ⟶ F₂|_{P}`. -/
@[ext]
structure StageMorphismData
    {F₁ F₂ : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    (η : earlierToEnlargedStage P j ⋙ F₁ ⟶ earlierToEnlargedStage P j ⋙ F₂) where
  app : F₁.obj ⟨j, Or.inr rfl⟩ ⟶ F₂.obj ⟨j, Or.inr rfl⟩
  comm_latching : R.stageIncoming F₁ ≫ app = R.latchingColimitMap η ≫ R.stageIncoming F₂
  comm_matching : app ≫ R.stageOutgoing F₂ = R.stageOutgoing F₁ ≫ R.matchingLimitMap η

private noncomputable def factorMap {A B : J} (f : A ⟶ B) :
    R.left.MapFactorizationData R.right f :=
  (R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData f).some

private theorem earlier_factor_endo_of_stage (h : R.StageExtension P j)
    {f : j ⟶ j} (hf : f ≠ 𝟙 j) (d : R.left.MapFactorizationData R.right f) : P d.Z := by
  by_cases hz : d.Z = j
  · cases d with
    | mk Z i p fac hi hp =>
      dsimp only at hz
      subst Z
      exact False.elim (hf (by rw [← fac, h.left_endomorphism _ hi,
        h.right_endomorphism _ hp, Category.id_comp]))
  · exact h.predecessors (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)

/-- Naturality of HTT Corollary A.2.9.15: extending a natural transformation
`η : F₁|_{P} ⟶ F₂|_{P}` across a corrected Reedy stage is canonically equivalent to
giving a morphism `F₁(j) ⟶ F₂(j)` commuting with the latching and matching maps. -/
noncomputable def stageNatTransEquiv (h : R.StageExtension P j)
    (F₁ F₂ : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    (η : earlierToEnlargedStage P j ⋙ F₁ ⟶ earlierToEnlargedStage P j ⋙ F₂) :
    {α : F₁ ⟶ F₂ // Functor.whiskerLeft (earlierToEnlargedStage P j) α = η} ≃
      R.StageMorphismData (P := P) (j := j) η where
  toFun α :=
    { app := α.1.app ⟨j, Or.inr rfl⟩
      comm_latching := by
        apply colimit.hom_ext
        intro a
        rw [R.stageIncoming_ι_assoc, R.latchingColimitMap_ι_assoc, R.stageIncoming_ι]
        have hnat := α.1.naturality (ObjectProperty.homMk
          (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom)
        have hη : η.app a.obj.left = α.1.app ⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :=
          congrArg (fun τ ↦ τ.app a.obj.left) α.2.symm
        rw [hη]
        exact hnat
      comm_matching := by
        apply limit.hom_ext
        intro b
        rw [Category.assoc, R.stageOutgoing_π, Category.assoc, R.matchingLimitMap_π,
          ← Category.assoc, R.stageOutgoing_π]
        have hnat := α.1.naturality (ObjectProperty.homMk
          (X := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
            (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)
        have hη : η.app b.obj.right = α.1.app ⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :=
          congrArg (fun τ ↦ τ.app b.obj.right) α.2.symm
        rw [hη]
        exact hnat.symm }
  invFun m := by
    classical
    let appOf : ∀ x : (enlargedStageProperty P j).FullSubcategory, F₁.obj x ⟶ F₂.obj x :=
      fun x ↦
        if hx : P x.obj then
          eqToHom (congrArg F₁.obj (ObjectProperty.FullSubcategory.ext rfl)) ≫
            η.app ⟨x.obj, hx⟩ ≫
              eqToHom (congrArg F₂.obj (ObjectProperty.FullSubcategory.ext rfl))
        else
          have hxj : x.obj = j := x.property.resolve_left hx
          eqToHom (congrArg F₁.obj (ObjectProperty.FullSubcategory.ext hxj)) ≫
            m.app ≫
              eqToHom (congrArg F₂.obj (ObjectProperty.FullSubcategory.ext hxj.symm))
    have app_earlier (x : P.FullSubcategory) :
        appOf ⟨x.obj, Or.inl x.property⟩ = η.app x := by
      dsimp only [appOf]
      rw [dite_eq_left x.property, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    have app_new : appOf ⟨j, Or.inr rfl⟩ = m.app := by
      dsimp only [appOf]
      rw [dite_eq_right h.new_not_earlier, eqToHom_refl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have nat_in (x : P.FullSubcategory) (f : x.obj ⟶ j) :
        F₁.map (ObjectProperty.homMk (X := (⟨x.obj, Or.inl x.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) f) ≫ m.app =
          η.app x ≫ F₂.map (ObjectProperty.homMk (X := (⟨x.obj, Or.inl x.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
            (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) f) := by
      let d := R.factorMap f
      let z : P.FullSubcategory := ⟨d.Z, h.toFiltrationStage.factor_in_mem x.property d⟩
      let fi : (⟨x.obj, Or.inl x.property⟩ : (enlargedStageProperty P j).FullSubcategory) ⟶
          ⟨z.obj, Or.inl z.property⟩ := ObjectProperty.homMk d.i
      let fp : (⟨z.obj, Or.inl z.property⟩ : (enlargedStageProperty P j).FullSubcategory) ⟶
          ⟨j, Or.inr rfl⟩ := ObjectProperty.homMk d.p
      have hf : (ObjectProperty.homMk (X := (⟨x.obj, Or.inl x.property⟩ :
          (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) f) = fi ≫ fp :=
        ObjectProperty.hom_ext _ d.fac.symm
      rw [hf, F₁.map_comp, F₂.map_comp, Category.assoc]
      let a : R.LatchingIndex (P := P) (j := j) := ⟨CostructuredArrow.mk (Y := z) d.p, d.hp⟩
      have hp : F₁.map fp ≫ m.app = η.app z ≫ F₂.map fp := by
        have hc := congrArg (colimit.ι (R.latchingDiagram (j := j)
          (earlierToEnlargedStage P j ⋙ F₁)) a ≫ ·) m.comm_latching
        rw [R.stageIncoming_ι_assoc, R.latchingColimitMap_ι_assoc, R.stageIncoming_ι] at hc
        exact hc
      rw [hp, ← Category.assoc]
      have hi : F₁.map fi ≫ η.app z = η.app x ≫ F₂.map fi :=
        η.naturality (ObjectProperty.homMk d.i : x ⟶ z)
      rw [hi, Category.assoc]
    have nat_out (y : P.FullSubcategory) (f : j ⟶ y.obj) :
        F₁.map (ObjectProperty.homMk (X := (⟨j, Or.inr rfl⟩ :
            (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨y.obj, Or.inl y.property⟩ : (enlargedStageProperty P j).FullSubcategory)) f) ≫
            η.app y =
          m.app ≫ F₂.map (ObjectProperty.homMk (X := (⟨j, Or.inr rfl⟩ :
            (enlargedStageProperty P j).FullSubcategory))
            (Y := (⟨y.obj, Or.inl y.property⟩ : (enlargedStageProperty P j).FullSubcategory)) f) := by
      let d := R.factorMap f
      let z : P.FullSubcategory := ⟨d.Z, h.toFiltrationStage.factor_out_mem y.property d⟩
      let fi : (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory) ⟶
          ⟨z.obj, Or.inl z.property⟩ := ObjectProperty.homMk d.i
      let fp : (⟨z.obj, Or.inl z.property⟩ : (enlargedStageProperty P j).FullSubcategory) ⟶
          ⟨y.obj, Or.inl y.property⟩ := ObjectProperty.homMk d.p
      have hf : (ObjectProperty.homMk (X := (⟨j, Or.inr rfl⟩ :
          (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨y.obj, Or.inl y.property⟩ : (enlargedStageProperty P j).FullSubcategory)) f) =
            fi ≫ fp :=
        ObjectProperty.hom_ext _ d.fac.symm
      rw [hf, F₁.map_comp, F₂.map_comp, Category.assoc]
      have hp : F₁.map fp ≫ η.app y = η.app z ≫ F₂.map fp :=
        η.naturality (ObjectProperty.homMk d.p : z ⟶ y)
      rw [hp, ← Category.assoc, ← Category.assoc]
      let b : R.StageMatchingIndex (P := P) (j := j) := ⟨StructuredArrow.mk (Y := z) d.i, d.hi⟩
      have hi : F₁.map fi ≫ η.app z = m.app ≫ F₂.map fi := by
        have hc := congrArg (· ≫ limit.π (R.stageMatchingDiagram (j := j)
          (earlierToEnlargedStage P j ⋙ F₂)) b) m.comm_matching
        rw [Category.assoc, R.stageOutgoing_π, Category.assoc, R.matchingLimitMap_π,
          ← Category.assoc, R.stageOutgoing_π] at hc
        exact hc.symm
      rw [hi]
    refine ⟨{ app := appOf, naturality := ?_ }, ?_⟩
    · intro x y f
      rcases x with ⟨xo, hx⟩
      rcases y with ⟨yo, hy⟩
      rcases hx with hx | hxj <;> rcases hy with hy | hyj
      · rw [app_earlier ⟨xo, hx⟩, app_earlier ⟨yo, hy⟩]
        exact η.naturality (ObjectProperty.homMk f.hom : (⟨xo, hx⟩ : P.FullSubcategory) ⟶ ⟨yo, hy⟩)
      · cases hyj
        rw [app_earlier ⟨xo, hx⟩, app_new]
        exact nat_in ⟨xo, hx⟩ f.hom
      · cases hxj
        rw [app_new, app_earlier ⟨yo, hy⟩]
        exact nat_out ⟨yo, hy⟩ f.hom
      · cases hxj; cases hyj
        rw [app_new]
        by_cases hfid : f.hom = 𝟙 j
        · have hf : f = 𝟙 _ := ObjectProperty.hom_ext _ hfid
          subst hf
          simp
        · let d := R.factorMap f.hom
          let z : P.FullSubcategory := ⟨d.Z, R.earlier_factor_endo_of_stage h hfid d⟩
          let fi : (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory) ⟶
              ⟨z.obj, Or.inl z.property⟩ := ObjectProperty.homMk d.i
          let fp : (⟨z.obj, Or.inl z.property⟩ : (enlargedStageProperty P j).FullSubcategory) ⟶
              ⟨j, Or.inr rfl⟩ := ObjectProperty.homMk d.p
          have hf : f = fi ≫ fp := ObjectProperty.hom_ext _ d.fac.symm
          rw [hf, F₁.map_comp, F₂.map_comp, Category.assoc, nat_in z d.p,
            ← Category.assoc, nat_out z d.i, Category.assoc]
    · ext x
      exact app_earlier x
  left_inv α := by
    apply Subtype.ext
    ext x
    rcases x with ⟨xo, hx⟩
    rcases hx with hx | hxj
    · have hη := congrArg (fun τ ↦ τ.app ⟨xo, hx⟩) α.2
      change α.1.app ⟨xo, Or.inl hx⟩ = η.app ⟨xo, hx⟩ at hη
      dsimp only
      rw [dite_eq_left hx, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hη.symm
    · subst hxj
      dsimp only
      rw [dite_eq_right h.new_not_earlier, eqToHom_refl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
  right_inv m := by
    ext
    dsimp only
    rw [dite_eq_right h.new_not_earlier, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]

@[simp]
theorem stageNatTransEquiv_apply_app (h : R.StageExtension P j)
    (F₁ F₂ : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    (η : earlierToEnlargedStage P j ⋙ F₁ ⟶ earlierToEnlargedStage P j ⋙ F₂)
    (α : {α : F₁ ⟶ F₂ // Functor.whiskerLeft (earlierToEnlargedStage P j) α = η}) :
    (R.stageNatTransEquiv h F₁ F₂ η α).app = α.1.app ⟨j, Or.inr rfl⟩ := by rfl

@[simp]
theorem stageNatTransEquiv_symm_app_new (h : R.StageExtension P j)
    (F₁ F₂ : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    (η : earlierToEnlargedStage P j ⋙ F₁ ⟶ earlierToEnlargedStage P j ⋙ F₂)
    (m : R.StageMorphismData (P := P) (j := j) η) :
    ((R.stageNatTransEquiv h F₁ F₂ η).symm m).1.app ⟨j, Or.inr rfl⟩ = m.app :=
  congrArg StageMorphismData.app ((R.stageNatTransEquiv h F₁ F₂ η).apply_symm_apply m)

@[simp]
theorem stageNatTransEquiv_symm_app_earlier (h : R.StageExtension P j)
    (F₁ F₂ : (enlargedStageProperty P j).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₁))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂))]
    (η : earlierToEnlargedStage P j ⋙ F₁ ⟶ earlierToEnlargedStage P j ⋙ F₂)
    (m : R.StageMorphismData (P := P) (j := j) η) (x : P.FullSubcategory) :
    ((R.stageNatTransEquiv h F₁ F₂ η).symm m).1.app ⟨x.obj, Or.inl x.property⟩ = η.app x :=
  congrArg (fun τ ↦ τ.app x) ((R.stageNatTransEquiv h F₁ F₂ η).symm m).2

/-! ### Category of strict extensions and equivalence of categories -/

/-- The category of strict extensions of `X : P.FullSubcategory ⥤ D` to
`(enlargedStageProperty P j).FullSubcategory`, with morphisms being natural transformations
whose restriction to `P.FullSubcategory` is the identity on `X`. -/
structure StrictStageExtension (P : ObjectProperty J) (j : J) (X : P.FullSubcategory ⥤ D) where
  functor : (enlargedStageProperty P j).FullSubcategory ⥤ D
  restrict_eq : earlierToEnlargedStage P j ⋙ functor = X

/-- A morphism of strict stage extensions is a natural transformation restricting to the
identity on `X`. -/
@[ext]
structure StrictStageExtension.Hom {X : P.FullSubcategory ⥤ D}
    (E₁ E₂ : StrictStageExtension P j X) where
  hom : E₁.functor ⟶ E₂.functor
  whisker_eq :
    Functor.whiskerLeft (earlierToEnlargedStage P j) hom =
      eqToHom (E₁.restrict_eq.trans E₂.restrict_eq.symm)

instance (X : P.FullSubcategory ⥤ D) : Category (StrictStageExtension P j X) where
  Hom E₁ E₂ := StrictStageExtension.Hom E₁ E₂
  id E := ⟨𝟙 E.functor, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [f.whisker_eq, g.whisker_eq]⟩
  id_comp _ := by apply StrictStageExtension.Hom.ext; simp
  comp_id _ := by apply StrictStageExtension.Hom.ext; simp
  assoc _ _ _ := by apply StrictStageExtension.Hom.ext; simp

/-- A morphism of factorizations `L_J(X) ⟶ C ⟶ M_J(X)` is a morphism `C₁ ⟶ C₂` commuting
with both the incoming latching map and the outgoing matching map. -/
@[ext]
structure LatchingMatchingFactorization.Hom {R : ReedyCategory J} {X : P.FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (T₁ T₂ : R.LatchingMatchingFactorization (j := j) X) where
  hom : T₁.obj ⟶ T₂.obj
  comm_incoming : T₁.incoming ≫ hom = T₂.incoming
  comm_outgoing : hom ≫ T₂.outgoing = T₁.outgoing

instance {X : P.FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    Category (R.LatchingMatchingFactorization (j := j) X) where
  Hom T₁ T₂ := LatchingMatchingFactorization.Hom T₁ T₂
  id T := ⟨𝟙 T.obj, Category.comp_id _, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.comm_incoming, g.comm_incoming],
    by rw [Category.assoc, g.comm_outgoing, f.comm_outgoing]⟩
  id_comp _ := by apply LatchingMatchingFactorization.Hom.ext; simp
  comp_id _ := by apply LatchingMatchingFactorization.Hom.ext; simp
  assoc _ _ _ := by apply LatchingMatchingFactorization.Hom.ext; simp

@[simp]
theorem LatchingMatchingFactorization.id_hom {X : P.FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (T : R.LatchingMatchingFactorization (j := j) X) :
    (𝟙 T : T ⟶ T).hom = 𝟙 T.obj := rfl

@[simp]
theorem LatchingMatchingFactorization.comp_hom {X : P.FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    {T₁ T₂ T₃ : R.LatchingMatchingFactorization (j := j) X} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

theorem stageIncoming_eqToHom {X : P.FullSubcategory ⥤ D}
    {F : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (hF : earlierToEnlargedStage P j ⋙ F = X)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    R.latchingColimitMap (eqToHom hF.symm) ≫ R.stageIncoming F =
      (R.enlargedStageExtraction X ⟨F, hF⟩).incoming ≫
        eqToHom (R.enlargedStageExtraction_obj X ⟨F, hF⟩) := by
  subst hF
  simpa only [eqToHom_refl, R.latchingColimitMap_id, Category.id_comp] using
    (R.enlargedStageExtraction_incoming_eq F).symm

theorem stageOutgoing_eqToHom {X : P.FullSubcategory ⥤ D}
    {F : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (hF : earlierToEnlargedStage P j ⋙ F = X)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))] :
    R.stageOutgoing F ≫ R.matchingLimitMap (eqToHom hF) =
      eqToHom (R.enlargedStageExtraction_obj X ⟨F, hF⟩).symm ≫
        (R.enlargedStageExtraction X ⟨F, hF⟩).outgoing := by
  subst hF
  simpa only [eqToHom_refl, R.matchingLimitMap_id, Category.comp_id] using
    (R.enlargedStageExtraction_outgoing_eq F).symm

/-- The extraction functor from strict stage extensions to factorizations of the
canonical latching-to-matching map. -/
noncomputable def strictStageExtensionToFactorization (h : R.StageExtension P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    StrictStageExtension P j X ⥤ R.LatchingMatchingFactorization (j := j) X where
  obj E := R.enlargedStageExtraction X ⟨E.functor, E.restrict_eq⟩
  map {E₁ E₂} f :=
    { hom :=
        eqToHom (R.enlargedStageExtraction_obj X ⟨E₁.functor, E₁.restrict_eq⟩) ≫
          f.hom.app ⟨j, Or.inr rfl⟩ ≫
            eqToHom (R.enlargedStageExtraction_obj X ⟨E₂.functor, E₂.restrict_eq⟩).symm
      comm_incoming := by
        rcases E₁ with ⟨F₁, h1⟩
        rcases E₂ with ⟨F₂, h2⟩
        subst h1
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂)) :=
          h2.symm ▸ inferInstance
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂)) :=
          h2.symm ▸ inferInstance
        have hm : R.stageIncoming F₁ ≫ f.hom.app ⟨j, Or.inr rfl⟩ =
            R.latchingColimitMap (eqToHom h2.symm) ≫ R.stageIncoming F₂ :=
          (R.stageNatTransEquiv h F₁ F₂ (eqToHom h2.symm) ⟨f.hom, f.whisker_eq⟩).comm_latching
        have h1' := R.enlargedStageExtraction_incoming_eq F₁
        have h2' := R.stageIncoming_eqToHom h2
        rw [← Category.assoc, ← Category.assoc, h1', hm, h2',
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      comm_outgoing := by
        rcases E₁ with ⟨F₁, h1⟩
        rcases E₂ with ⟨F₂, h2⟩
        subst h1
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂)) :=
          h2.symm ▸ inferInstance
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F₂)) :=
          h2.symm ▸ inferInstance
        have hm := (R.stageNatTransEquiv h F₁ F₂ (eqToHom h2.symm) ⟨f.hom, f.whisker_eq⟩).comm_matching
        rw [R.stageNatTransEquiv_apply_app] at hm
        have h1' := R.enlargedStageExtraction_outgoing_eq F₁
        have h2' := R.stageOutgoing_eqToHom h2
        rw [Category.assoc, Category.assoc, ← h2', ← Category.assoc (f.hom.app _), hm,
          Category.assoc, ← R.matchingLimitMap_comp, eqToHom_trans, eqToHom_refl,
          R.matchingLimitMap_id, Category.comp_id, ← h1', ← Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp] }
  map_id E := by
    apply LatchingMatchingFactorization.Hom.ext
    change eqToHom _ ≫ 𝟙 (E.functor.obj ⟨j, Or.inr rfl⟩) ≫ eqToHom _ = 𝟙 _
    simp
  map_comp f g := by
    apply LatchingMatchingFactorization.Hom.ext
    change eqToHom _ ≫ (f.hom.app _ ≫ g.hom.app _) ≫ eqToHom _ =
      (eqToHom _ ≫ f.hom.app _ ≫ eqToHom _) ≫ (eqToHom _ ≫ g.hom.app _ ≫ eqToHom _)
    simp

@[simp]
theorem strictStageExtensionToFactorization_obj (h : R.StageExtension P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (E : StrictStageExtension P j X) :
    (R.strictStageExtensionToFactorization h X).obj E =
      R.enlargedStageExtraction X ⟨E.functor, E.restrict_eq⟩ := by rfl

private theorem latchingColimitMap_eqToHom_comp {X₁ X₂ X₃ : P.FullSubcategory ⥤ D}
    (e₁ : X₁ = X₂) (e₂ : X₂ = X₃)
    [HasColimit (R.latchingDiagram (j := j) X₁)]
    [HasColimit (R.latchingDiagram (j := j) X₂)]
    [HasColimit (R.latchingDiagram (j := j) X₃)] :
    R.latchingColimitMap (P := P) (j := j) (eqToHom e₁) ≫
      R.latchingColimitMap (P := P) (j := j) (eqToHom e₂) =
      R.latchingColimitMap (P := P) (j := j) (eqToHom (e₁.trans e₂)) := by
  subst e₁; subst e₂; simp

private theorem matchingLimitMap_eqToHom_comp {X₁ X₂ X₃ : P.FullSubcategory ⥤ D}
    (e₁ : X₁ = X₂) (e₂ : X₂ = X₃)
    [HasLimit (R.stageMatchingDiagram (j := j) X₁)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₂)]
    [HasLimit (R.stageMatchingDiagram (j := j) X₃)] :
    R.matchingLimitMap (P := P) (j := j) (eqToHom e₁) ≫
      R.matchingLimitMap (P := P) (j := j) (eqToHom e₂) =
      R.matchingLimitMap (P := P) (j := j) (eqToHom (e₁.trans e₂)) := by
  subst e₁; subst e₂; simp

private noncomputable def stageExtensionPreimage (h : R.StageExtension P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    {E₁ E₂ : StrictStageExtension P j X}
    (m : (R.strictStageExtensionToFactorization h X).obj E₁ ⟶
      (R.strictStageExtensionToFactorization h X).obj E₂) : E₁ ⟶ E₂ := by
  have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₁.functor)) :=
    E₁.restrict_eq.symm ▸ inferInstance
  have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₂.functor)) :=
    E₂.restrict_eq.symm ▸ inferInstance
  have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₁.functor)) :=
    E₁.restrict_eq.symm ▸ inferInstance
  have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₂.functor)) :=
    E₂.restrict_eq.symm ▸ inferInstance
  let e₁₂ : earlierToEnlargedStage P j ⋙ E₁.functor =
      earlierToEnlargedStage P j ⋙ E₂.functor :=
    E₁.restrict_eq.trans E₂.restrict_eq.symm
  let app : E₁.functor.obj ⟨j, Or.inr rfl⟩ ⟶ E₂.functor.obj ⟨j, Or.inr rfl⟩ :=
    eqToHom (R.enlargedStageExtraction_obj X ⟨E₁.functor, E₁.restrict_eq⟩).symm ≫
      m.hom ≫
        eqToHom (R.enlargedStageExtraction_obj X ⟨E₂.functor, E₂.restrict_eq⟩)
  have h1' := R.stageIncoming_eqToHom E₁.restrict_eq
  have h2' := R.stageIncoming_eqToHom E₂.restrict_eq
  have ho1 := R.stageOutgoing_eqToHom E₁.restrict_eq
  have ho2 := R.stageOutgoing_eqToHom E₂.restrict_eq
  have hmin : (R.enlargedStageExtraction X ⟨E₁.functor, E₁.restrict_eq⟩).incoming ≫ m.hom =
      (R.enlargedStageExtraction X ⟨E₂.functor, E₂.restrict_eq⟩).incoming := m.comm_incoming
  have hmout : m.hom ≫ (R.enlargedStageExtraction X ⟨E₂.functor, E₂.restrict_eq⟩).outgoing =
      (R.enlargedStageExtraction X ⟨E₁.functor, E₁.restrict_eq⟩).outgoing := m.comm_outgoing
  let data : R.StageMorphismData (P := P) (j := j) (eqToHom e₁₂) :=
    { app := app
      comm_latching := by
        have hinv1 : R.latchingColimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq) ≫
            R.latchingColimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq.symm) = 𝟙 _ := by
          rw [R.latchingColimitMap_eqToHom_comp, eqToHom_refl, R.latchingColimitMap_id]
        have hcomp : R.latchingColimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq.symm) ≫
            R.latchingColimitMap (P := P) (j := j) (eqToHom e₁₂) =
            R.latchingColimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq.symm) :=
          R.latchingColimitMap_eqToHom_comp E₁.restrict_eq.symm e₁₂
        have hgoal : R.latchingColimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq.symm) ≫
            (R.stageIncoming E₁.functor ≫ app) =
            R.latchingColimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq.symm) ≫
              (R.latchingColimitMap (P := P) (j := j) (eqToHom e₁₂) ≫ R.stageIncoming E₂.functor) := by
          rw [← Category.assoc _ (R.stageIncoming E₁.functor), h1',
            ← Category.assoc _ (R.latchingColimitMap (P := P) (j := j) (eqToHom e₁₂)), hcomp, h2']
          simp only [app, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc, hmin]
        have hgoal' := congrArg (R.latchingColimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq) ≫ ·) hgoal
        simpa only [← Category.assoc, hinv1, Category.id_comp] using hgoal'
      comm_matching := by
        have hinv2 : R.matchingLimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq) ≫
            R.matchingLimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq.symm) = 𝟙 _ := by
          rw [R.matchingLimitMap_eqToHom_comp, eqToHom_refl, R.matchingLimitMap_id]
        have hcomp : R.matchingLimitMap (P := P) (j := j) (eqToHom e₁₂) ≫
            R.matchingLimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq) =
            R.matchingLimitMap (P := P) (j := j) (eqToHom E₁.restrict_eq) :=
          R.matchingLimitMap_eqToHom_comp e₁₂ E₂.restrict_eq
        have hgoal : (app ≫ R.stageOutgoing E₂.functor) ≫
            R.matchingLimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq) =
            (R.stageOutgoing E₁.functor ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom e₁₂)) ≫
              R.matchingLimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq) := by
          rw [Category.assoc app, ho2, Category.assoc (R.stageOutgoing E₁.functor), hcomp, ho1]
          simp [app, hmout]
        have hgoal' := congrArg (· ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom E₂.restrict_eq.symm)) hgoal
        simpa only [Category.assoc, hinv2, Category.comp_id] using hgoal' }
  let α := (R.stageNatTransEquiv h E₁.functor E₂.functor (eqToHom e₁₂)).symm data
  exact ⟨α.1, α.2⟩

/-- Corrected HTT Corollary A.2.9.15 as a genuine equivalence of categories: the category
of strict extensions of `X` to `(enlargedStageProperty P j).FullSubcategory` is equivalent
to the bi-comma category of factorizations `L_J(X) ⟶ C ⟶ M_J(X)`. -/
noncomputable def stageExtensionCatEquivalence (h : R.StageExtension P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    StrictStageExtension P j X ≌ R.LatchingMatchingFactorization (j := j) X := by
  let F := R.strictStageExtensionToFactorization h X
  have hFF : F.FullyFaithful :=
    { preimage := fun m ↦ R.stageExtensionPreimage h X m
      map_preimage := fun {E₁ E₂} m ↦ by
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₁.functor)) :=
          E₁.restrict_eq.symm ▸ inferInstance
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₂.functor)) :=
          E₂.restrict_eq.symm ▸ inferInstance
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₁.functor)) :=
          E₁.restrict_eq.symm ▸ inferInstance
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₂.functor)) :=
          E₂.restrict_eq.symm ▸ inferInstance
        apply LatchingMatchingFactorization.Hom.ext
        change eqToHom _ ≫ (R.stageExtensionPreimage h X m).hom.app ⟨j, Or.inr rfl⟩ ≫ eqToHom _ = m.hom
        unfold stageExtensionPreimage
        rw [R.stageNatTransEquiv_symm_app_new]
        simp
      preimage_map := fun {E₁ E₂} f ↦ by
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₁.functor)) :=
          E₁.restrict_eq.symm ▸ inferInstance
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₂.functor)) :=
          E₂.restrict_eq.symm ▸ inferInstance
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₁.functor)) :=
          E₁.restrict_eq.symm ▸ inferInstance
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E₂.functor)) :=
          E₂.restrict_eq.symm ▸ inferInstance
        apply StrictStageExtension.Hom.ext
        let e₁₂ := E₁.restrict_eq.trans E₂.restrict_eq.symm
        have hEq : (R.stageNatTransEquiv h E₁.functor E₂.functor (eqToHom e₁₂)).symm
            (R.stageNatTransEquiv h E₁.functor E₂.functor (eqToHom e₁₂) ⟨f.hom, f.whisker_eq⟩) =
            ⟨f.hom, f.whisker_eq⟩ :=
          (R.stageNatTransEquiv h E₁.functor E₂.functor (eqToHom e₁₂)).left_inv ⟨f.hom, f.whisker_eq⟩
        unfold stageExtensionPreimage
        dsimp only
        refine congrArg Subtype.val ((congrArg
          (R.stageNatTransEquiv h E₁.functor E₂.functor (eqToHom e₁₂)).symm ?_).trans hEq)
        ext
        change eqToHom _ ≫ (eqToHom _ ≫ f.hom.app ⟨j, Or.inr rfl⟩ ≫ eqToHom _) ≫ eqToHom _ =
          f.hom.app ⟨j, Or.inr rfl⟩
        simp }
  haveI : F.Full := hFF.full
  haveI : F.Faithful := hFF.faithful
  haveI : F.EssSurj :=
    ⟨fun T ↦ by
      let G := (R.enlargedStageFunctorEquivLatchingMatching h X).symm T
      refine ⟨⟨G.1, G.2⟩, ⟨eqToIso ?_⟩⟩
      exact (R.enlargedStageExtraction_eq_equiv h X G).trans
        ((R.enlargedStageFunctorEquivLatchingMatching h X).apply_symm_apply T)⟩
  haveI : F.IsEquivalence := {}
  exact F.asEquivalence

@[simp]
theorem stageExtensionCatEquivalence_functor (h : R.StageExtension P j)
    (X : P.FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    (R.stageExtensionCatEquivalence h X).functor =
      R.strictStageExtensionToFactorization h X := by rfl

/-! ### Direct `GoodFiltration` API for HTT Corollary A.2.9.15 -/

namespace GoodFiltration

variable {R}

/-- Strict extensions of `X : (F.earlier β).FullSubcategory ⥤ D` to `(F.atStage β).FullSubcategory`
in a good filtration `F : GoodFiltration R`. -/
structure StageExtensionObj (F : GoodFiltration R) (β : Set.Iio F.length)
    (X : (F.earlier β).FullSubcategory ⥤ D) where
  functor : (F.atStage β).FullSubcategory ⥤ D
  restrict_eq : F.earlierToAtStage β ⋙ functor = X

@[ext]
structure StageExtensionObj.Hom {F : GoodFiltration R} {β : Set.Iio F.length}
    {X : (F.earlier β).FullSubcategory ⥤ D}
    (E₁ E₂ : F.StageExtensionObj β X) where
  hom : E₁.functor ⟶ E₂.functor
  whisker_eq :
    Functor.whiskerLeft (F.earlierToAtStage β) hom =
      eqToHom (E₁.restrict_eq.trans E₂.restrict_eq.symm)

instance (F : GoodFiltration R) (β : Set.Iio F.length)
    (X : (F.earlier β).FullSubcategory ⥤ D) : Category (F.StageExtensionObj β X) where
  Hom E₁ E₂ := StageExtensionObj.Hom E₁ E₂
  id E := ⟨𝟙 E.functor, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [f.whisker_eq, g.whisker_eq]⟩
  id_comp _ := by apply StageExtensionObj.Hom.ext; simp
  comp_id _ := by apply StageExtensionObj.Hom.ext; simp
  assoc _ _ _ := by apply StageExtensionObj.Hom.ext; simp

/-- Strict extensions on `(F.atStage β).FullSubcategory` are isomorphic to
`StrictStageExtension (F.earlier β) (F.adjoined β) X`. -/
def stageExtensionObjEquivStrict (F : GoodFiltration R) (β : Set.Iio F.length)
    (X : (F.earlier β).FullSubcategory ⥤ D) :
    F.StageExtensionObj β X ≌ StrictStageExtension (F.earlier β) (F.adjoined β) X where
  functor :=
    { obj E := ⟨(F.atStageEquivEnlarged β).inverse ⋙ E.functor, E.restrict_eq⟩
      map f := ⟨Functor.whiskerLeft (F.atStageEquivEnlarged β).inverse f.hom, f.whisker_eq⟩
      map_id _ := by apply StrictStageExtension.Hom.ext; rfl
      map_comp _ _ := by apply StrictStageExtension.Hom.ext; rfl }
  inverse :=
    { obj E := ⟨(F.atStageEquivEnlarged β).functor ⋙ E.functor, E.restrict_eq⟩
      map f := ⟨Functor.whiskerLeft (F.atStageEquivEnlarged β).functor f.hom, f.whisker_eq⟩
      map_id _ := by apply StageExtensionObj.Hom.ext; rfl
      map_comp _ _ := by apply StageExtensionObj.Hom.ext; rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

/-- Factorizations of the Notation A.2.9.7 latching-to-matching map `L_J(X) ⟶ M_J(X)` at
stage `β` of a good filtration `F : GoodFiltration R`. -/
@[ext]
structure NotationFactorization (F : GoodFiltration R) (β : Set.Iio F.length)
    (X : (F.earlier β).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)] where
  obj : D
  incoming : colimit (R.notationLatchingDiagram (F.filtrationStage β) X) ⟶ obj
  outgoing : obj ⟶ limit (R.notationMatchingDiagram (F.filtrationStage β) X)
  fac : incoming ≫ outgoing = R.notationLatchingToMatching (F.filtrationStage β) X

@[ext]
structure NotationFactorization.Hom {F : GoodFiltration R} {β : Set.Iio F.length}
    {X : (F.earlier β).FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)]
    (T₁ T₂ : F.NotationFactorization β X) where
  hom : T₁.obj ⟶ T₂.obj
  comm_incoming : T₁.incoming ≫ hom = T₂.incoming
  comm_outgoing : hom ≫ T₂.outgoing = T₁.outgoing

instance {F : GoodFiltration R} {β : Set.Iio F.length}
    {X : (F.earlier β).FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)] :
    Category (F.NotationFactorization β X) where
  Hom T₁ T₂ := NotationFactorization.Hom T₁ T₂
  id T := ⟨𝟙 T.obj, Category.comp_id _, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.comm_incoming, g.comm_incoming],
    by rw [Category.assoc, g.comm_outgoing, f.comm_outgoing]⟩
  id_comp _ := by apply NotationFactorization.Hom.ext; simp
  comp_id _ := by apply NotationFactorization.Hom.ext; simp
  assoc _ _ _ := by apply NotationFactorization.Hom.ext; simp

@[simp]
theorem NotationFactorization.id_hom {F : GoodFiltration R} {β : Set.Iio F.length}
    {X : (F.earlier β).FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)]
    (T : F.NotationFactorization β X) :
    (𝟙 T : T ⟶ T).hom = 𝟙 T.obj := rfl

@[simp]
theorem NotationFactorization.comp_hom {F : GoodFiltration R} {β : Set.Iio F.length}
    {X : (F.earlier β).FullSubcategory ⥤ D}
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)]
    {T₁ T₂ T₃ : F.NotationFactorization β X} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Reindexing factorizations along the canonical isomorphisms between the stage latching/matching
objects and the Notation A.2.9.7 latching/matching objects. -/
noncomputable def factorizationEquivNotation (F : GoodFiltration R) (β : Set.Iio F.length)
    (X : (F.earlier β).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)] :
    R.LatchingMatchingFactorization (j := F.adjoined β) X ≌ F.NotationFactorization β X where
  functor :=
    { obj T :=
        { obj := T.obj
          incoming := (R.notationLatchingIso (F.filtrationStage β) X).hom ≫ T.incoming
          outgoing := T.outgoing ≫ (R.notationMatchingIso (F.filtrationStage β) X).inv
          fac := by
            rw [Category.assoc, ← Category.assoc T.incoming, T.fac]
            rfl }
      map m :=
        { hom := m.hom
          comm_incoming := by dsimp only; rw [Category.assoc, m.comm_incoming]
          comm_outgoing := by dsimp only; rw [← Category.assoc, m.comm_outgoing] }
      map_id _ := by apply NotationFactorization.Hom.ext; rfl
      map_comp _ _ := by apply NotationFactorization.Hom.ext; rfl }
  inverse :=
    { obj T :=
        { obj := T.obj
          incoming := (R.notationLatchingIso (F.filtrationStage β) X).inv ≫ T.incoming
          outgoing := T.outgoing ≫ (R.notationMatchingIso (F.filtrationStage β) X).hom
          fac := by
            rw [Category.assoc, ← Category.assoc T.incoming, T.fac,
              notationLatchingToMatching, ← Category.assoc, Iso.inv_hom_id_assoc,
              Category.assoc, Iso.inv_hom_id, Category.comp_id] }
      map m :=
        { hom := m.hom
          comm_incoming := by dsimp only; rw [Category.assoc, m.comm_incoming]
          comm_outgoing := by dsimp only; rw [← Category.assoc, m.comm_outgoing] }
      map_id _ := by apply LatchingMatchingFactorization.Hom.ext; rfl
      map_comp _ _ := by apply LatchingMatchingFactorization.Hom.ext; rfl }
  unitIso := NatIso.ofComponents (fun T ↦
    { hom := ⟨𝟙 T.obj, by simp, by simp⟩
      inv := ⟨𝟙 T.obj, by simp, by simp⟩
      hom_inv_id := by apply LatchingMatchingFactorization.Hom.ext; simp
      inv_hom_id := by apply LatchingMatchingFactorization.Hom.ext; simp })
    (by intro _ _ _; apply LatchingMatchingFactorization.Hom.ext; simp)
  counitIso := NatIso.ofComponents (fun T ↦
    { hom := ⟨𝟙 T.obj, by simp, by simp⟩
      inv := ⟨𝟙 T.obj, by simp, by simp⟩
      hom_inv_id := by apply NotationFactorization.Hom.ext; simp
      inv_hom_id := by apply NotationFactorization.Hom.ext; simp })
    (by intro _ _ _; apply NotationFactorization.Hom.ext; simp)
  functor_unitIso_comp _ := by apply NotationFactorization.Hom.ext; simp

/-- Corrected HTT Corollary A.2.9.15 directly on a `GoodFiltration`:
the category of strict extensions of `X : (F.earlier β).FullSubcategory ⥤ D` to
`(F.atStage β).FullSubcategory` is equivalent to the bi-comma category of factorizations
of the Notation A.2.9.7 canonical map `L_J(X) ⟶ M_J(X)`. -/
noncomputable def stageExtensionCatEquivalence (F : GoodFiltration R) (β : Set.Iio F.length)
    (hLeft : ∀ f : F.adjoined β ⟶ F.adjoined β, R.left f → f = 𝟙 _)
    (hRight : ∀ f : F.adjoined β ⟶ F.adjoined β, R.right f → f = 𝟙 _)
    (X : (F.earlier β).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)] :
    F.StageExtensionObj β X ≌ F.NotationFactorization β X :=
  (F.stageExtensionObjEquivStrict β X).trans
    ((R.stageExtensionCatEquivalence (F.stageExtension β hLeft hRight) X).trans
      (F.factorizationEquivNotation β X))

/-- Object-level bijection for HTT Corollary A.2.9.15 directly on a `GoodFiltration`
and the Notation A.2.9.7 latching and matching objects. -/
noncomputable def stageExtensionEquiv (F : GoodFiltration R) (β : Set.Iio F.length)
    (hLeft : ∀ f : F.adjoined β ⟶ F.adjoined β, R.left f → f = 𝟙 _)
    (hRight : ∀ f : F.adjoined β ⟶ F.adjoined β, R.right f → f = 𝟙 _)
    (X : (F.earlier β).FullSubcategory ⥤ D)
    [HasColimit (R.latchingDiagram (j := F.adjoined β) X)]
    [HasColimit (R.notationLatchingDiagram (F.filtrationStage β) X)]
    [HasLimit (R.stageMatchingDiagram (j := F.adjoined β) X)]
    [HasLimit (R.notationMatchingDiagram (F.filtrationStage β) X)] :
    {G : (F.atStage β).FullSubcategory ⥤ D // F.earlierToAtStage β ⋙ G = X} ≃
      F.NotationFactorization β X :=
  let e1 : {G : (F.atStage β).FullSubcategory ⥤ D // F.earlierToAtStage β ⋙ G = X} ≃
      {G : (enlargedStageProperty (F.earlier β) (F.adjoined β)).FullSubcategory ⥤ D //
        earlierToEnlargedStage (F.earlier β) (F.adjoined β) ⋙ G = X} :=
    { toFun G := ⟨(F.atStageEquivEnlarged β).inverse ⋙ G.1, G.2⟩
      invFun G := ⟨(F.atStageEquivEnlarged β).functor ⋙ G.1, G.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let e2 := R.enlargedStageFunctorEquivLatchingMatching (F.stageExtension β hLeft hRight) X
  let e3 : R.LatchingMatchingFactorization (j := F.adjoined β) X ≃ F.NotationFactorization β X :=
    { toFun := (F.factorizationEquivNotation β X).functor.obj
      invFun := (F.factorizationEquivNotation β X).inverse.obj
      left_inv T := by
        ext
        · rfl
        · simp [factorizationEquivNotation]
        · simp [factorizationEquivNotation]
      right_inv T := by
        ext
        · rfl
        · simp [factorizationEquivNotation]
        · simp [factorizationEquivNotation] }
  e1.trans (e2.trans e3)

end GoodFiltration

/-! ## Stage lifting and stage factorization equivalences (HTT Proposition A.2.9.19 bridge) -/

section StageLiftingAndFactorization

variable (h : R.StageExtension P j)

/-- The relative latching map `L_J(B) ⨿_{L_J(A)} A(J) ⟶ B(J)` at the adjoined object `j`. -/
noncomputable def stageRelativeLatchingMap
    {A B : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : A ⟶ B)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))] :
    pushout (R.stageIncoming A)
      (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f)) ⟶
      B.obj ⟨j, Or.inr rfl⟩ :=
  pushout.desc (f.app ⟨j, Or.inr rfl⟩) (R.stageIncoming B) (by
    apply colimit.hom_ext
    intro a
    rw [R.stageIncoming_ι_assoc, R.latchingColimitMap_ι_assoc, R.stageIncoming_ι]
    exact f.naturality (ObjectProperty.homMk
      (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
        (enlargedStageProperty P j).FullSubcategory))
      (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom))

@[reassoc (attr := simp)]
theorem stageRelativeLatchingMap_inl
    {A B : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : A ⟶ B)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))] :
    pushout.inl (R.stageIncoming A)
        (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f)) ≫
      R.stageRelativeLatchingMap f = f.app ⟨j, Or.inr rfl⟩ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem stageRelativeLatchingMap_inr
    {A B : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : A ⟶ B)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))] :
    pushout.inr (R.stageIncoming A)
        (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f)) ≫
      R.stageRelativeLatchingMap f = R.stageIncoming B :=
  pushout.inr_desc _ _ _

/-- The relative matching map `X(J) ⟶ Y(J) ×_{M_J(Y)} M_J(X)` at the adjoined object `j`. -/
noncomputable def stageRelativeMatchingMap
    {X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D} (g : X ⟶ Y)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    X.obj ⟨j, Or.inr rfl⟩ ⟶
      pullback (R.stageOutgoing Y)
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g)) :=
  pullback.lift (g.app ⟨j, Or.inr rfl⟩) (R.stageOutgoing X) (by
    apply limit.hom_ext
    intro b
    rw [Category.assoc, R.stageOutgoing_π, Category.assoc, R.matchingLimitMap_π,
      ← Category.assoc, R.stageOutgoing_π]
    exact (g.naturality (ObjectProperty.homMk
      (X := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory))
      (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
        (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)).symm)

@[reassoc (attr := simp)]
theorem stageRelativeMatchingMap_fst
    {X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D} (g : X ⟶ Y)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    R.stageRelativeMatchingMap g ≫
      pullback.fst (R.stageOutgoing Y)
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g)) =
      g.app ⟨j, Or.inr rfl⟩ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem stageRelativeMatchingMap_snd
    {X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D} (g : X ⟶ Y)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    R.stageRelativeMatchingMap g ≫
      pullback.snd (R.stageOutgoing Y)
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g)) =
      R.stageOutgoing X :=
  pullback.lift_snd _ _ _

/-- The top horizontal map `L_J(B) ⨿_{L_J(A)} A(J) ⟶ X(J)` of the stage lifting square
induced by a partial lift `h_lt : B|_{P} ⟶ X|_{P}`. -/
noncomputable def stageLiftTop
    {A B X : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (f : A ⟶ B) (top : A ⟶ X)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_top : Functor.whiskerLeft (earlierToEnlargedStage P j) f ≫ h_lt =
      Functor.whiskerLeft (earlierToEnlargedStage P j) top)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))] :
    pushout (R.stageIncoming A)
      (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f)) ⟶
      X.obj ⟨j, Or.inr rfl⟩ :=
  pushout.desc (top.app ⟨j, Or.inr rfl⟩) (R.latchingColimitMap h_lt ≫ R.stageIncoming X) (by
    rw [← Category.assoc, ← R.latchingColimitMap_comp, h_top]
    apply colimit.hom_ext
    intro a
    rw [R.stageIncoming_ι_assoc, R.latchingColimitMap_ι_assoc, R.stageIncoming_ι]
    exact top.naturality (ObjectProperty.homMk
      (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
        (enlargedStageProperty P j).FullSubcategory))
      (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom))

@[reassoc (attr := simp)]
theorem stageLiftTop_inl
    {A B X : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (f : A ⟶ B) (top : A ⟶ X)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_top : Functor.whiskerLeft (earlierToEnlargedStage P j) f ≫ h_lt =
      Functor.whiskerLeft (earlierToEnlargedStage P j) top)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))] :
    pushout.inl (R.stageIncoming A)
        (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f)) ≫
      R.stageLiftTop f top h_lt h_top = top.app ⟨j, Or.inr rfl⟩ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem stageLiftTop_inr
    {A B X : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (f : A ⟶ B) (top : A ⟶ X)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_top : Functor.whiskerLeft (earlierToEnlargedStage P j) f ≫ h_lt =
      Functor.whiskerLeft (earlierToEnlargedStage P j) top)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))] :
    pushout.inr (R.stageIncoming A)
        (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f)) ≫
      R.stageLiftTop f top h_lt h_top = R.latchingColimitMap h_lt ≫ R.stageIncoming X :=
  pushout.inr_desc _ _ _

/-- The bottom horizontal map `B(J) ⟶ Y(J) ×_{M_J(Y)} M_J(X)` of the stage lifting square
induced by a partial lift `h_lt : B|_{P} ⟶ X|_{P}`. -/
noncomputable def stageLiftBottom
    {B X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (g : X ⟶ Y) (bottom : B ⟶ Y)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_bot : h_lt ≫ Functor.whiskerLeft (earlierToEnlargedStage P j) g =
      Functor.whiskerLeft (earlierToEnlargedStage P j) bottom)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    B.obj ⟨j, Or.inr rfl⟩ ⟶
      pullback (R.stageOutgoing Y)
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g)) :=
  pullback.lift (bottom.app ⟨j, Or.inr rfl⟩) (R.stageOutgoing B ≫ R.matchingLimitMap h_lt) (by
    rw [Category.assoc, ← R.matchingLimitMap_comp, h_bot]
    apply limit.hom_ext
    intro b
    rw [Category.assoc, R.stageOutgoing_π, Category.assoc, R.matchingLimitMap_π,
      ← Category.assoc, R.stageOutgoing_π]
    exact (bottom.naturality (ObjectProperty.homMk
      (X := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory))
      (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
        (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)).symm)

@[reassoc (attr := simp)]
theorem stageLiftBottom_fst
    {B X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (g : X ⟶ Y) (bottom : B ⟶ Y)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_bot : h_lt ≫ Functor.whiskerLeft (earlierToEnlargedStage P j) g =
      Functor.whiskerLeft (earlierToEnlargedStage P j) bottom)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    R.stageLiftBottom g bottom h_lt h_bot ≫
      pullback.fst (R.stageOutgoing Y)
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g)) =
      bottom.app ⟨j, Or.inr rfl⟩ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem stageLiftBottom_snd
    {B X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (g : X ⟶ Y) (bottom : B ⟶ Y)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_bot : h_lt ≫ Functor.whiskerLeft (earlierToEnlargedStage P j) g =
      Functor.whiskerLeft (earlierToEnlargedStage P j) bottom)
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    R.stageLiftBottom g bottom h_lt h_bot ≫
      pullback.snd (R.stageOutgoing Y)
        (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g)) =
      R.stageOutgoing B ≫ R.matchingLimitMap h_lt :=
  pullback.lift_snd _ _ _

/-- The stage lifting square of HTT Proposition A.2.9.19 (p. 844) commutes. -/
theorem stageLiftSquare
    {A B X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (f : A ⟶ B) (g : X ⟶ Y) (top : A ⟶ X) (bottom : B ⟶ Y)
    (sq : top ≫ g = f ≫ bottom)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_top : Functor.whiskerLeft (earlierToEnlargedStage P j) f ≫ h_lt =
      Functor.whiskerLeft (earlierToEnlargedStage P j) top)
    (h_bot : h_lt ≫ Functor.whiskerLeft (earlierToEnlargedStage P j) g =
      Functor.whiskerLeft (earlierToEnlargedStage P j) bottom)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    CommSq (R.stageLiftTop f top h_lt h_top)
      (R.stageRelativeLatchingMap f)
      (R.stageRelativeMatchingMap g)
      (R.stageLiftBottom g bottom h_lt h_bot) where
  w := by
    apply pushout.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, stageLiftTop, stageRelativeMatchingMap, stageRelativeLatchingMap,
          stageLiftBottom, pushout.inl_desc_assoc, pullback.lift_fst]
        exact congrArg (fun τ ↦ τ.app ⟨j, Or.inr rfl⟩) sq
      · simp only [Category.assoc, stageLiftTop, stageRelativeMatchingMap, stageRelativeLatchingMap,
          stageLiftBottom, pushout.inl_desc_assoc, pullback.lift_snd]
        apply limit.hom_ext
        intro b
        rw [Category.assoc, R.stageOutgoing_π, Category.assoc (f.app _),
          Category.assoc (R.stageOutgoing B), R.matchingLimitMap_π, R.stageOutgoing_π_assoc]
        have h1 := top.naturality (ObjectProperty.homMk
          (X := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
            (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)
        have h2 := f.naturality (ObjectProperty.homMk
          (X := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
            (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)
        have h3 : f.app ⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ ≫ h_lt.app b.obj.right =
            top.app ⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :=
          congrArg (fun τ ↦ τ.app b.obj.right) h_top
        rw [← h3, ← Category.assoc, h2, Category.assoc] at h1
        exact h1.symm
    · apply pullback.hom_ext
      · simp only [Category.assoc, stageLiftTop, stageRelativeMatchingMap, stageRelativeLatchingMap,
          stageLiftBottom, pushout.inr_desc_assoc, pullback.lift_fst]
        apply colimit.hom_ext
        intro a
        rw [R.latchingColimitMap_ι_assoc, R.stageIncoming_ι_assoc, R.stageIncoming_ι_assoc]
        have h1 := g.naturality (ObjectProperty.homMk
          (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom)
        have h2 := bottom.naturality (ObjectProperty.homMk
          (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom)
        have h3 : h_lt.app a.obj.left ≫ g.app ⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ =
            bottom.app ⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :=
          congrArg (fun τ ↦ τ.app a.obj.left) h_bot
        rw [h1, ← Category.assoc, h3]
        exact h2.symm
      · simp only [Category.assoc, stageLiftTop, stageRelativeMatchingMap, stageRelativeLatchingMap,
          stageLiftBottom, pushout.inr_desc_assoc, pullback.lift_snd]
        rw [R.stageIncoming_comp_stageOutgoing, ← Category.assoc, R.stageIncoming_comp_stageOutgoing]
        exact R.latchingToMatching_naturality h_lt

/-- Stage lifting equivalence (HTT Corollary A.2.9.15 applied as in Proposition A.2.9.19, p. 844):
extending a partial lift `h_lt : B|_{P} ⟶ X|_{P}` to a lift `l : B ⟶ X` on the enlarged
stage corresponds bijectively to solving the relative latching-vs-matching lifting problem
at the adjoined object `j`. -/
noncomputable def stageLiftEquiv
    {A B X Y : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (f : A ⟶ B) (g : X ⟶ Y) (top : A ⟶ X) (bottom : B ⟶ Y)
    (sq : top ≫ g = f ≫ bottom)
    (h_lt : earlierToEnlargedStage P j ⋙ B ⟶ earlierToEnlargedStage P j ⋙ X)
    (h_top : Functor.whiskerLeft (earlierToEnlargedStage P j) f ≫ h_lt =
      Functor.whiskerLeft (earlierToEnlargedStage P j) top)
    (h_bot : h_lt ≫ Functor.whiskerLeft (earlierToEnlargedStage P j) g =
      Functor.whiskerLeft (earlierToEnlargedStage P j) bottom)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ A))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ B))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y))]
    [HasPushout (R.stageIncoming A) (R.latchingColimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) f))]
    [HasPullback (R.stageOutgoing Y) (R.matchingLimitMap (Functor.whiskerLeft (earlierToEnlargedStage P j) g))] :
    {l : B ⟶ X //
      Functor.whiskerLeft (earlierToEnlargedStage P j) l = h_lt ∧
      f ≫ l = top ∧ l ≫ g = bottom} ≃
    (R.stageLiftSquare f g top bottom sq h_lt h_top h_bot).LiftStruct where
  toFun l :=
    let m := R.stageNatTransEquiv h B X h_lt ⟨l.1, l.2.1⟩
    { l := l.1.app ⟨j, Or.inr rfl⟩
      fac_left := by
        apply pushout.hom_ext
        · simp only [stageRelativeLatchingMap, stageLiftTop, pushout.inl_desc_assoc, pushout.inl_desc]
          exact congrArg (fun τ ↦ τ.app ⟨j, Or.inr rfl⟩) l.2.2.1
        · simp only [stageRelativeLatchingMap, stageLiftTop, pushout.inr_desc_assoc, pushout.inr_desc]
          exact m.comm_latching
      fac_right := by
        apply pullback.hom_ext
        · simp only [Category.assoc, stageRelativeMatchingMap, stageLiftBottom, pullback.lift_fst]
          exact congrArg (fun τ ↦ τ.app ⟨j, Or.inr rfl⟩) l.2.2.2
        · simp only [Category.assoc, stageRelativeMatchingMap, stageLiftBottom, pullback.lift_snd]
          exact m.comm_matching }
  invFun d :=
    let m : R.StageMorphismData (P := P) (j := j) h_lt :=
      { app := d.l
        comm_latching := by
          have := pushout.inr _ _ ≫= d.fac_left
          simpa only [stageRelativeLatchingMap, stageLiftTop, pushout.inr_desc_assoc,
            pushout.inr_desc] using this
        comm_matching := by
          have := d.fac_right =≫ pullback.snd _ _
          simpa only [Category.assoc, stageRelativeMatchingMap, stageLiftBottom,
            pullback.lift_snd] using this }
    let l := (R.stageNatTransEquiv h B X h_lt).symm m
    ⟨l.1, l.2,
      by
        ext x
        rcases x with ⟨xo, hx⟩
        rcases hx with hx | hxj
        · change f.app ⟨xo, Or.inl hx⟩ ≫ l.1.app ⟨xo, Or.inl hx⟩ = top.app ⟨xo, Or.inl hx⟩
          rw [R.stageNatTransEquiv_symm_app_earlier h B X h_lt m ⟨xo, hx⟩]
          exact congrArg (fun τ ↦ τ.app ⟨xo, hx⟩) h_top
        · cases hxj
          change f.app ⟨j, Or.inr rfl⟩ ≫ l.1.app ⟨j, Or.inr rfl⟩ = top.app ⟨j, Or.inr rfl⟩
          rw [R.stageNatTransEquiv_symm_app_new h B X h_lt m]
          have := pushout.inl _ _ ≫= d.fac_left
          simpa only [stageRelativeLatchingMap, stageLiftTop, pushout.inl_desc_assoc,
            pushout.inl_desc] using this,
      by
        ext x
        rcases x with ⟨xo, hx⟩
        rcases hx with hx | hxj
        · change l.1.app ⟨xo, Or.inl hx⟩ ≫ g.app ⟨xo, Or.inl hx⟩ = bottom.app ⟨xo, Or.inl hx⟩
          rw [R.stageNatTransEquiv_symm_app_earlier h B X h_lt m ⟨xo, hx⟩]
          exact congrArg (fun τ ↦ τ.app ⟨xo, hx⟩) h_bot
        · cases hxj
          change l.1.app ⟨j, Or.inr rfl⟩ ≫ g.app ⟨j, Or.inr rfl⟩ = bottom.app ⟨j, Or.inr rfl⟩
          rw [R.stageNatTransEquiv_symm_app_new h B X h_lt m]
          have := d.fac_right =≫ pullback.fst _ _
          simpa only [Category.assoc, stageRelativeMatchingMap, stageLiftBottom,
            pullback.lift_fst] using this⟩
  left_inv l := by
    apply Subtype.ext
    have hEq := (R.stageNatTransEquiv h B X h_lt).left_inv ⟨l.1, l.2.1⟩
    let m₀ := R.stageNatTransEquiv h B X h_lt ⟨l.1, l.2.1⟩
    have hData :
        (⟨l.1.app ⟨j, Or.inr rfl⟩, m₀.comm_latching, m₀.comm_matching⟩ :
          R.StageMorphismData (P := P) (j := j) h_lt) = m₀ := by
      ext
      rfl
    change ((R.stageNatTransEquiv h B X h_lt).symm _).1 = l.1
    refine congrArg Subtype.val ((congrArg (R.stageNatTransEquiv h B X h_lt).symm ?_).trans hEq)
    ext
    rfl
  right_inv d := by
    apply CommSq.LiftStruct.ext
    exact R.stageNatTransEquiv_symm_app_new h B X h_lt _

/-- The canonical comparison map `L_J(Y₀) ⨿_{L_J(X)} X(J) ⟶ M_J(Y₀) ×_{M_J(Z)} Z(J)`
of HTT Proposition A.2.9.19 (p. 843) for extending a factorization across one stage. -/
noncomputable def stageFactorizationMap
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] :
    pushout (R.stageIncoming X) (R.latchingColimitMap f₁) ⟶
      pullback (R.stageOutgoing Z) (R.matchingLimitMap f₂) :=
  pushout.desc
    (pullback.lift (f.app ⟨j, Or.inr rfl⟩) (R.stageOutgoing X ≫ R.matchingLimitMap f₁) (by
      rw [Category.assoc, ← R.matchingLimitMap_comp, hfac]
      apply limit.hom_ext
      intro b
      rw [Category.assoc, R.stageOutgoing_π, Category.assoc, R.matchingLimitMap_π,
        ← Category.assoc, R.stageOutgoing_π]
      exact (f.naturality (ObjectProperty.homMk
        (X := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory))
        (Y := (⟨b.obj.right.obj, Or.inl b.obj.right.property⟩ :
          (enlargedStageProperty P j).FullSubcategory)) b.obj.hom)).symm))
    (pullback.lift (R.latchingColimitMap f₂ ≫ R.stageIncoming Z) (R.latchingToMatching (j := j) Y₀)
      (by
        rw [Category.assoc, R.stageIncoming_comp_stageOutgoing]
        exact R.latchingToMatching_naturality f₂))
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, ← R.latchingColimitMap_comp, hfac]
        apply colimit.hom_ext
        intro a
        rw [R.stageIncoming_ι_assoc, R.latchingColimitMap_ι_assoc, R.stageIncoming_ι]
        exact f.naturality (ObjectProperty.homMk
          (X := (⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ :
            (enlargedStageProperty P j).FullSubcategory))
          (Y := (⟨j, Or.inr rfl⟩ : (enlargedStageProperty P j).FullSubcategory)) a.obj.hom)
      · simp only [Category.assoc, pullback.lift_snd]
        rw [← Category.assoc, R.stageIncoming_comp_stageOutgoing]
        exact (R.latchingToMatching_naturality f₁).symm)

@[simp]
theorem stageFactorizationMap_inl_fst
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] :
    pushout.inl (R.stageIncoming X) (R.latchingColimitMap f₁) ≫
      R.stageFactorizationMap f f₁ f₂ hfac ≫
        pullback.fst (R.stageOutgoing Z) (R.matchingLimitMap f₂) = f.app ⟨j, Or.inr rfl⟩ := by
  simp [stageFactorizationMap]

@[simp]
theorem stageFactorizationMap_inl_snd
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] :
    pushout.inl (R.stageIncoming X) (R.latchingColimitMap f₁) ≫
      R.stageFactorizationMap f f₁ f₂ hfac ≫
        pullback.snd (R.stageOutgoing Z) (R.matchingLimitMap f₂) =
      R.stageOutgoing X ≫ R.matchingLimitMap f₁ := by
  simp [stageFactorizationMap]

@[simp]
theorem stageFactorizationMap_inr_fst
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] :
    pushout.inr (R.stageIncoming X) (R.latchingColimitMap f₁) ≫
      R.stageFactorizationMap f f₁ f₂ hfac ≫
        pullback.fst (R.stageOutgoing Z) (R.matchingLimitMap f₂) =
      R.latchingColimitMap f₂ ≫ R.stageIncoming Z := by
  simp [stageFactorizationMap]

@[simp]
theorem stageFactorizationMap_inr_snd
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] :
    pushout.inr (R.stageIncoming X) (R.latchingColimitMap f₁) ≫
      R.stageFactorizationMap f f₁ f₂ hfac ≫
        pullback.snd (R.stageOutgoing Z) (R.matchingLimitMap f₂) =
      R.latchingToMatching (j := j) Y₀ := by
  simp [stageFactorizationMap]

/-- A factorization of `stageFactorizationMap` through an object `C` in `D`. -/
@[ext]
structure StageFactorizationData
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] where
  obj : D
  leftMap : pushout (R.stageIncoming X) (R.latchingColimitMap f₁) ⟶ obj
  rightMap : obj ⟶ pullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)
  fac : leftMap ≫ rightMap = R.stageFactorizationMap f f₁ f₂ hfac

/-- An extension of a factorization `X|_{P} ⟶ Y₀ ⟶ Z|_{P}` of `f|_{P}` across the stage
`enlargedStageProperty P j`. -/
@[ext]
structure StageFactorizationExtension
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z) where
  mid : (enlargedStageProperty P j).FullSubcategory ⥤ D
  mid_restrict : earlierToEnlargedStage P j ⋙ mid = Y₀
  g₁ : X ⟶ mid
  g₂ : mid ⟶ Z
  g₁_restrict : Functor.whiskerLeft (earlierToEnlargedStage P j) g₁ =
    f₁ ≫ eqToHom mid_restrict.symm
  g₂_restrict : Functor.whiskerLeft (earlierToEnlargedStage P j) g₂ =
    eqToHom mid_restrict ≫ f₂
  comp_eq : g₁ ≫ g₂ = f

private theorem natTrans_heq_right {C' D' : Type*} [Category C'] [Category D']
    {A B₁ B₂ : C' ⥤ D'} (hB : B₁ = B₂) (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂)
    (h : ∀ x, f₁.app x ≫ eqToHom (congrArg (fun F ↦ F.obj x) hB) = f₂.app x) :
    HEq f₁ f₂ := by
  subst hB
  refine heq_of_eq ?_
  ext x
  simpa using h x

private theorem natTrans_heq_left {C' D' : Type*} [Category C'] [Category D']
    {A₁ A₂ B : C' ⥤ D'} (hA : A₁ = A₂) (f₁ : A₁ ⟶ B) (f₂ : A₂ ⟶ B)
    (h : ∀ x, eqToHom (congrArg (fun F ↦ F.obj x) hA.symm) ≫ f₁.app x = f₂.app x) :
    HEq f₁ f₂ := by
  subst hA
  refine heq_of_eq ?_
  ext x
  simpa using h x

private theorem hom_heq_right {C' : Type*} [Category C'] {A B₁ B₂ : C'}
    (hB : B₁ = B₂) (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂)
    (h : f₁ ≫ eqToHom hB = f₂) : HEq f₁ f₂ := by
  subst hB
  simpa using h

private theorem hom_heq_left {C' : Type*} [Category C'] {A₁ A₂ B : C'}
    (hA : A₁ = A₂) (f₁ : A₁ ⟶ B) (f₂ : A₂ ⟶ B)
    (h : eqToHom hA.symm ≫ f₁ = f₂) : HEq f₁ f₂ := by
  subst hA
  simpa using h

private theorem stageIncoming_of_extraction_eq {X : P.FullSubcategory ⥤ D}
    {F : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (hF : earlierToEnlargedStage P j ⋙ F = X)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    {T : R.LatchingMatchingFactorization (j := j) X}
    (hT : R.enlargedStageExtraction X ⟨F, hF⟩ = T) :
    R.latchingColimitMap (P := P) (j := j) (eqToHom hF.symm) ≫ R.stageIncoming F =
      T.incoming ≫ eqToHom ((congrArg LatchingMatchingFactorization.obj hT).symm.trans
        (R.enlargedStageExtraction_obj X ⟨F, hF⟩)) := by
  cases hT
  simpa using R.stageIncoming_eqToHom hF

private theorem stageOutgoing_of_extraction_eq {X : P.FullSubcategory ⥤ D}
    {F : (enlargedStageProperty P j).FullSubcategory ⥤ D}
    (hF : earlierToEnlargedStage P j ⋙ F = X)
    [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ F))]
    {T : R.LatchingMatchingFactorization (j := j) X}
    (hT : R.enlargedStageExtraction X ⟨F, hF⟩ = T) :
    R.stageOutgoing F ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom hF) =
      eqToHom ((R.enlargedStageExtraction_obj X ⟨F, hF⟩).symm.trans
        (congrArg LatchingMatchingFactorization.obj hT)) ≫ T.outgoing := by
  cases hT
  simpa using R.stageOutgoing_eqToHom hF

private noncomputable def stageFactorizationToData
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (E : StageFactorizationExtension (P := P) (j := j) f f₁ f₂) :
    R.StageFactorizationData (P := P) (j := j) f f₁ f₂ hfac := by
  have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E.mid)) :=
    E.mid_restrict.symm ▸ inferInstance
  have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E.mid)) :=
    E.mid_restrict.symm ▸ inferInstance
  let T := R.enlargedStageExtraction Y₀ ⟨E.mid, E.mid_restrict⟩
  let m₁ := R.stageNatTransEquiv h X E.mid (f₁ ≫ eqToHom E.mid_restrict.symm)
    ⟨E.g₁, E.g₁_restrict⟩
  let m₂ := R.stageNatTransEquiv h E.mid Z (eqToHom E.mid_restrict ≫ f₂)
    ⟨E.g₂, E.g₂_restrict⟩
  let u : pushout (R.stageIncoming X) (R.latchingColimitMap f₁) ⟶ T.obj :=
    pushout.desc
      (E.g₁.app ⟨j, Or.inr rfl⟩ ≫
        eqToHom (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm)
      T.incoming
      (by
        have hm : R.stageIncoming X ≫ E.g₁.app ⟨j, Or.inr rfl⟩ =
            R.latchingColimitMap (f₁ ≫ eqToHom E.mid_restrict.symm) ≫ R.stageIncoming E.mid :=
          m₁.comm_latching
        rw [R.latchingColimitMap_comp, Category.assoc, R.stageIncoming_eqToHom E.mid_restrict] at hm
        rw [← Category.assoc, hm, Category.assoc, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id])
  let v : T.obj ⟶ pullback (R.stageOutgoing Z) (R.matchingLimitMap f₂) :=
    pullback.lift
      (eqToHom (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩) ≫
        E.g₂.app ⟨j, Or.inr rfl⟩)
      T.outgoing
      (by
        have hm : E.g₂.app ⟨j, Or.inr rfl⟩ ≫ R.stageOutgoing Z =
            R.stageOutgoing E.mid ≫ R.matchingLimitMap (eqToHom E.mid_restrict ≫ f₂) :=
          m₂.comm_matching
        rw [R.matchingLimitMap_comp, ← Category.assoc, R.stageOutgoing_eqToHom E.mid_restrict] at hm
        rw [Category.assoc, hm, ← Category.assoc, ← Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp])
  exact
    { obj := T.obj
      leftMap := u
      rightMap := v
      fac := by
        apply pushout.hom_ext
        · apply pullback.hom_ext
          · simp only [u, v, stageFactorizationMap, pushout.inl_desc_assoc,
              Category.assoc, pullback.lift_fst, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp]
            exact congrArg (fun τ ↦ τ.app ⟨j, Or.inr rfl⟩) E.comp_eq
          · simp only [u, v, stageFactorizationMap, pushout.inl_desc_assoc,
              Category.assoc, pullback.lift_snd]
            have hm : E.g₁.app ⟨j, Or.inr rfl⟩ ≫ R.stageOutgoing E.mid =
                R.stageOutgoing X ≫ R.matchingLimitMap (f₁ ≫ eqToHom E.mid_restrict.symm) :=
              m₁.comm_matching
            rw [R.matchingLimitMap_comp] at hm
            have ho := R.stageOutgoing_eqToHom E.mid_restrict
            have hinv : R.matchingLimitMap (P := P) (j := j) (eqToHom E.mid_restrict.symm) ≫
                R.matchingLimitMap (P := P) (j := j) (eqToHom E.mid_restrict) = 𝟙 _ := by
              rw [R.matchingLimitMap_eqToHom_comp, eqToHom_refl, R.matchingLimitMap_id]
            rw [← ho, ← Category.assoc, hm, Category.assoc, Category.assoc, hinv,
              Category.comp_id]
        · apply pullback.hom_ext
          · simp only [u, v, stageFactorizationMap, pushout.inr_desc_assoc,
              Category.assoc, pullback.lift_fst]
            have hm : R.stageIncoming E.mid ≫ E.g₂.app ⟨j, Or.inr rfl⟩ =
                R.latchingColimitMap (eqToHom E.mid_restrict ≫ f₂) ≫ R.stageIncoming Z :=
              m₂.comm_latching
            rw [R.latchingColimitMap_comp] at hm
            have hi := R.stageIncoming_eqToHom E.mid_restrict
            have hinv : R.latchingColimitMap (P := P) (j := j) (eqToHom E.mid_restrict.symm) ≫
                R.latchingColimitMap (P := P) (j := j) (eqToHom E.mid_restrict) = 𝟙 _ := by
              rw [R.latchingColimitMap_eqToHom_comp, eqToHom_refl, R.latchingColimitMap_id]
            rw [← Category.assoc, ← hi, Category.assoc, hm, ← Category.assoc,
              ← Category.assoc _ (R.latchingColimitMap (eqToHom E.mid_restrict)), hinv,
              Category.id_comp]
          · simp only [u, v, stageFactorizationMap, pushout.inr_desc_assoc,
              Category.assoc, pullback.lift_snd]
            exact T.fac }

private noncomputable def stageFactorizationOfData
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (K : R.StageFactorizationData (P := P) (j := j) f f₁ f₂ hfac) :
    StageFactorizationExtension (P := P) (j := j) f f₁ f₂ := by
  let T : R.LatchingMatchingFactorization (j := j) Y₀ :=
    { obj := K.obj
      incoming := pushout.inr _ _ ≫ K.leftMap
      outgoing := K.rightMap ≫ pullback.snd _ _
      fac := by
        rw [Category.assoc, ← Category.assoc K.leftMap, K.fac]
        simp [stageFactorizationMap] }
  let Y := (R.enlargedStageFunctorEquivLatchingMatching h Y₀).symm T
  have hY_T : R.enlargedStageExtraction Y₀ Y = T :=
    (R.enlargedStageExtraction_eq_equiv h Y₀ Y).trans
      ((R.enlargedStageFunctorEquivLatchingMatching h Y₀).apply_symm_apply T)
  have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y.1)) :=
    Y.2.symm ▸ inferInstance
  have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Y.1)) :=
    Y.2.symm ▸ inferInstance
  have hYobj : Y.1.obj ⟨j, Or.inr rfl⟩ = K.obj :=
    (R.enlargedStageExtraction_obj Y₀ Y).symm.trans (congrArg LatchingMatchingFactorization.obj hY_T)
  have hin : R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2.symm) ≫ R.stageIncoming Y.1 =
      (pushout.inr _ _ ≫ K.leftMap) ≫ eqToHom hYobj.symm :=
    R.stageIncoming_of_extraction_eq Y.2 hY_T
  have hout : R.stageOutgoing Y.1 ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2) =
      eqToHom hYobj ≫ (K.rightMap ≫ pullback.snd _ _) :=
    R.stageOutgoing_of_extraction_eq Y.2 hY_T
  let m₁ : R.StageMorphismData (P := P) (j := j) (f₁ ≫ eqToHom Y.2.symm) :=
    { app := (pushout.inl _ _ ≫ K.leftMap) ≫ eqToHom hYobj.symm
      comm_latching := by
        rw [R.latchingColimitMap_comp, Category.assoc (R.latchingColimitMap f₁), hin,
          ← Category.assoc (R.latchingColimitMap f₁), ← Category.assoc (R.stageIncoming X),
          ← Category.assoc (R.stageIncoming X), pushout.condition]
        simp only [Category.assoc]
      comm_matching := by
        have hinv : R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2) ≫
            R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2.symm) = 𝟙 _ := by
          rw [R.matchingLimitMap_eqToHom_comp, eqToHom_refl, R.matchingLimitMap_id]
        have hinv' : R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2.symm) ≫
            R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2) = 𝟙 _ := by
          rw [R.matchingLimitMap_eqToHom_comp, eqToHom_refl, R.matchingLimitMap_id]
        have hgoal : (((pushout.inl _ _ ≫ K.leftMap) ≫ eqToHom hYobj.symm) ≫ R.stageOutgoing Y.1) ≫
            R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2) =
            (R.stageOutgoing X ≫ R.matchingLimitMap (f₁ ≫ eqToHom Y.2.symm)) ≫
              R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2) := by
          rw [Category.assoc, Category.assoc, hout, R.matchingLimitMap_comp,
            Category.assoc (R.stageOutgoing X), Category.assoc (R.matchingLimitMap f₁),
            hinv', Category.comp_id, ← Category.assoc (eqToHom _), eqToHom_trans,
            eqToHom_refl, Category.id_comp, Category.assoc, ← Category.assoc K.leftMap, K.fac]
          simp [stageFactorizationMap]
        have hgoal' := congrArg (· ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom Y.2.symm)) hgoal
        simpa only [Category.assoc, hinv, Category.comp_id] using hgoal' }
  let m₂ : R.StageMorphismData (P := P) (j := j) (eqToHom Y.2 ≫ f₂) :=
    { app := eqToHom hYobj ≫ (K.rightMap ≫ pullback.fst _ _)
      comm_latching := by
        have hinv : R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2) ≫
            R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2.symm) = 𝟙 _ := by
          rw [R.latchingColimitMap_eqToHom_comp, eqToHom_refl, R.latchingColimitMap_id]
        have hinv' : R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2.symm) ≫
            R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2) = 𝟙 _ := by
          rw [R.latchingColimitMap_eqToHom_comp, eqToHom_refl, R.latchingColimitMap_id]
        have hgoal : R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2.symm) ≫
            (R.stageIncoming Y.1 ≫ eqToHom hYobj ≫ K.rightMap ≫ pullback.fst _ _) =
            R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2.symm) ≫
              (R.latchingColimitMap (eqToHom Y.2 ≫ f₂) ≫ R.stageIncoming Z) := by
          rw [← Category.assoc _ (R.stageIncoming Y.1), hin, R.latchingColimitMap_comp,
            ← Category.assoc _ (R.latchingColimitMap (eqToHom Y.2) ≫ R.latchingColimitMap f₂),
            ← Category.assoc _ (R.latchingColimitMap (eqToHom Y.2)), hinv', Category.id_comp,
            Category.assoc, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
            eqToHom_refl, Category.id_comp, ← Category.assoc K.leftMap, K.fac]
          simp [stageFactorizationMap]
        have hgoal' := congrArg (R.latchingColimitMap (P := P) (j := j) (eqToHom Y.2) ≫ ·) hgoal
        simpa only [← Category.assoc, hinv, Category.id_comp] using hgoal'
      comm_matching := by
        rw [R.matchingLimitMap_comp, ← Category.assoc (R.stageOutgoing Y.1), hout,
          Category.assoc, Category.assoc, Category.assoc, pullback.condition, Category.assoc] }
  let g₁ := (R.stageNatTransEquiv h X Y.1 (f₁ ≫ eqToHom Y.2.symm)).symm m₁
  let g₂ := (R.stageNatTransEquiv h Y.1 Z (eqToHom Y.2 ≫ f₂)).symm m₂
  exact
    { mid := Y.1
      mid_restrict := Y.2
      g₁ := g₁.1
      g₂ := g₂.1
      g₁_restrict := g₁.2
      g₂_restrict := g₂.2
      comp_eq := by
        ext x
        rcases x with ⟨xo, hx⟩
        rcases hx with hx | hxj
        · change g₁.1.app ⟨xo, Or.inl hx⟩ ≫ g₂.1.app ⟨xo, Or.inl hx⟩ = f.app ⟨xo, Or.inl hx⟩
          rw [R.stageNatTransEquiv_symm_app_earlier h X Y.1 _ m₁ ⟨xo, hx⟩,
            R.stageNatTransEquiv_symm_app_earlier h Y.1 Z _ m₂ ⟨xo, hx⟩]
          have h1 : f₁.app ⟨xo, hx⟩ ≫ f₂.app ⟨xo, hx⟩ = f.app ⟨xo, Or.inl hx⟩ :=
            congrArg (fun τ ↦ τ.app ⟨xo, hx⟩) hfac
          simpa [Category.assoc] using h1
        · cases hxj
          change g₁.1.app ⟨j, Or.inr rfl⟩ ≫ g₂.1.app ⟨j, Or.inr rfl⟩ = f.app ⟨j, Or.inr rfl⟩
          rw [R.stageNatTransEquiv_symm_app_new h X Y.1 _ m₁,
            R.stageNatTransEquiv_symm_app_new h Y.1 Z _ m₂]
          dsimp only [m₁, m₂]
          rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.assoc, ← Category.assoc K.leftMap, K.fac]
          simp [stageFactorizationMap] }

private theorem stageFactorizationToData_obj
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (E : StageFactorizationExtension (P := P) (j := j) f f₁ f₂) :
    (R.stageFactorizationToData h f f₁ f₂ hfac E).obj =
      (R.enlargedStageExtraction Y₀ ⟨E.mid, E.mid_restrict⟩).obj := rfl

private theorem stageFactorizationToData_inl_leftMap
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (E : StageFactorizationExtension (P := P) (j := j) f f₁ f₂) :
    pushout.inl (R.stageIncoming X) (R.latchingColimitMap f₁) ≫
      (R.stageFactorizationToData h f f₁ f₂ hfac E).leftMap =
        E.g₁.app ⟨j, Or.inr rfl⟩ ≫
          eqToHom (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm :=
  pushout.inl_desc _ _ _

private theorem stageFactorizationToData_inr_leftMap
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (E : StageFactorizationExtension (P := P) (j := j) f f₁ f₂) :
    pushout.inr (R.stageIncoming X) (R.latchingColimitMap f₁) ≫
      (R.stageFactorizationToData h f f₁ f₂ hfac E).leftMap =
        (R.enlargedStageExtraction Y₀ ⟨E.mid, E.mid_restrict⟩).incoming :=
  pushout.inr_desc _ _ _

private theorem stageFactorizationToData_rightMap_fst
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (E : StageFactorizationExtension (P := P) (j := j) f f₁ f₂) :
    (R.stageFactorizationToData h f f₁ f₂ hfac E).rightMap ≫
      pullback.fst (R.stageOutgoing Z) (R.matchingLimitMap f₂) =
        eqToHom (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩) ≫
          E.g₂.app ⟨j, Or.inr rfl⟩ :=
  pullback.lift_fst _ _ _

private theorem stageFactorizationToData_rightMap_snd
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (E : StageFactorizationExtension (P := P) (j := j) f f₁ f₂) :
    (R.stageFactorizationToData h f f₁ f₂ hfac E).rightMap ≫
      pullback.snd (R.stageOutgoing Z) (R.matchingLimitMap f₂) =
        (R.enlargedStageExtraction Y₀ ⟨E.mid, E.mid_restrict⟩).outgoing :=
  pullback.lift_snd _ _ _

private theorem stageFactorizationOfData_g₁_app_new
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (K : R.StageFactorizationData (P := P) (j := j) f f₁ f₂ hfac)
    (hObj : (R.stageFactorizationOfData h f f₁ f₂ hfac K).mid.obj ⟨j, Or.inr rfl⟩ = K.obj) :
    (R.stageFactorizationOfData h f f₁ f₂ hfac K).g₁.app ⟨j, Or.inr rfl⟩ ≫ eqToHom hObj =
      pushout.inl (R.stageIncoming X) (R.latchingColimitMap f₁) ≫ K.leftMap := by
  unfold stageFactorizationOfData
  dsimp only
  rw [R.stageNatTransEquiv_symm_app_new]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem stageFactorizationOfData_g₂_app_new
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)]
    (K : R.StageFactorizationData (P := P) (j := j) f f₁ f₂ hfac)
    (hObj : (R.stageFactorizationOfData h f f₁ f₂ hfac K).mid.obj ⟨j, Or.inr rfl⟩ = K.obj) :
    eqToHom hObj.symm ≫ (R.stageFactorizationOfData h f f₁ f₂ hfac K).g₂.app ⟨j, Or.inr rfl⟩ =
      K.rightMap ≫ pullback.fst (R.stageOutgoing Z) (R.matchingLimitMap f₂) := by
  unfold stageFactorizationOfData
  dsimp only
  rw [R.stageNatTransEquiv_symm_app_new]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Stage factorization equivalence (HTT Corollary A.2.9.15 applied as in Proposition A.2.9.19,
p. 843): extending a factorization `X|_{P} ⟶ Y₀ ⟶ Z|_{P}` of `f|_{P}` across a corrected
Reedy stage corresponds bijectively to factoring the canonical map
`L_J(Y₀) ⨿_{L_J(X)} X(J) ⟶ M_J(Y₀) ×_{M_J(Z)} Z(J)`. -/
noncomputable def stageFactorizationEquiv
    {X Z : (enlargedStageProperty P j).FullSubcategory ⥤ D} (f : X ⟶ Z)
    {Y₀ : P.FullSubcategory ⥤ D}
    (f₁ : earlierToEnlargedStage P j ⋙ X ⟶ Y₀)
    (f₂ : Y₀ ⟶ earlierToEnlargedStage P j ⋙ Z)
    (hfac : f₁ ≫ f₂ = Functor.whiskerLeft (earlierToEnlargedStage P j) f)
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasColimit (R.latchingDiagram (j := j) Y₀)]
    [HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ X))]
    [HasLimit (R.stageMatchingDiagram (j := j) Y₀)]
    [HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ Z))]
    [HasPushout (R.stageIncoming X) (R.latchingColimitMap f₁)]
    [HasPullback (R.stageOutgoing Z) (R.matchingLimitMap f₂)] :
    StageFactorizationExtension (P := P) (j := j) f f₁ f₂ ≃
      R.StageFactorizationData (P := P) (j := j) f f₁ f₂ hfac where
  toFun := R.stageFactorizationToData h f f₁ f₂ hfac
  invFun := R.stageFactorizationOfData h f f₁ f₂ hfac
  left_inv E := by
    let K := R.stageFactorizationToData h f f₁ f₂ hfac E
    have hT : (⟨K.obj, pushout.inr _ _ ≫ K.leftMap, K.rightMap ≫ pullback.snd _ _,
        by rw [Category.assoc, ← Category.assoc K.leftMap, K.fac]; simp [stageFactorizationMap]⟩ :
        R.LatchingMatchingFactorization (j := j) Y₀) =
        R.enlargedStageFunctorEquivLatchingMatching h Y₀ ⟨E.mid, E.mid_restrict⟩ := by
      rw [← R.enlargedStageExtraction_eq_equiv h Y₀ ⟨E.mid, E.mid_restrict⟩]
      refine LatchingMatchingFactorization.ext (R.stageFactorizationToData_obj h f f₁ f₂ hfac E) ?_ ?_
      · exact heq_of_eq (R.stageFactorizationToData_inr_leftMap h f f₁ f₂ hfac E)
      · exact heq_of_eq (R.stageFactorizationToData_rightMap_snd h f f₁ f₂ hfac E)
    have hY : (R.enlargedStageFunctorEquivLatchingMatching h Y₀).symm
        ⟨K.obj, pushout.inr _ _ ≫ K.leftMap, K.rightMap ≫ pullback.snd _ _,
          by rw [Category.assoc, ← Category.assoc K.leftMap, K.fac]; simp [stageFactorizationMap]⟩ =
        ⟨E.mid, E.mid_restrict⟩ := by
      rw [hT]
      exact (R.enlargedStageFunctorEquivLatchingMatching h Y₀).left_inv ⟨E.mid, E.mid_restrict⟩
    have hMid : (R.stageFactorizationOfData h f f₁ f₂ hfac K).mid = E.mid :=
      congrArg Subtype.val hY
    refine StageFactorizationExtension.ext hMid ?_ ?_
    · refine natTrans_heq_right hMid _ _ fun x ↦ ?_
      rcases x with ⟨xo, hx⟩
      rcases hx with hx | hxj
      · have h1 := congrArg (fun τ ↦ τ.app ⟨xo, hx⟩)
          (R.stageFactorizationOfData h f f₁ f₂ hfac K).g₁_restrict
        have h2 := congrArg (fun τ ↦ τ.app ⟨xo, hx⟩) E.g₁_restrict
        simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h1 h2
        change (R.stageFactorizationOfData h f f₁ f₂ hfac K).g₁.app
          ((earlierToEnlargedStage P j).obj ⟨xo, hx⟩) ≫ eqToHom _ =
          E.g₁.app ((earlierToEnlargedStage P j).obj ⟨xo, hx⟩)
        rw [h1, h2, Category.assoc, eqToHom_trans]
      · cases hxj
        have hObj : (R.stageFactorizationOfData h f f₁ f₂ hfac K).mid.obj ⟨j, Or.inr rfl⟩ = K.obj :=
          (congrArg (fun F ↦ F.obj ⟨j, Or.inr rfl⟩) hMid).trans
            (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm
        have hg := R.stageFactorizationOfData_g₁_app_new h f f₁ f₂ hfac K hObj
        have hK := R.stageFactorizationToData_inl_leftMap h f f₁ f₂ hfac E
        have hEq := congrArg (· ≫ eqToHom (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩))
          (hg.trans hK)
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hEq
    · refine natTrans_heq_left hMid _ _ fun x ↦ ?_
      rcases x with ⟨xo, hx⟩
      rcases hx with hx | hxj
      · have h1 := congrArg (fun τ ↦ τ.app ⟨xo, hx⟩)
          (R.stageFactorizationOfData h f f₁ f₂ hfac K).g₂_restrict
        have h2 := congrArg (fun τ ↦ τ.app ⟨xo, hx⟩) E.g₂_restrict
        simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h1 h2
        change eqToHom _ ≫ (R.stageFactorizationOfData h f f₁ f₂ hfac K).g₂.app
          ((earlierToEnlargedStage P j).obj ⟨xo, hx⟩) =
          E.g₂.app ((earlierToEnlargedStage P j).obj ⟨xo, hx⟩)
        rw [h1, h2, ← Category.assoc, eqToHom_trans]
      · cases hxj
        have hObj : (R.stageFactorizationOfData h f f₁ f₂ hfac K).mid.obj ⟨j, Or.inr rfl⟩ = K.obj :=
          (congrArg (fun F ↦ F.obj ⟨j, Or.inr rfl⟩) hMid).trans
            (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm
        have hg := R.stageFactorizationOfData_g₂_app_new h f f₁ f₂ hfac K hObj
        have hK := R.stageFactorizationToData_rightMap_fst h f f₁ f₂ hfac E
        have hEq := congrArg (eqToHom (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm ≫ ·)
          (hg.trans hK)
        simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using hEq
  right_inv K := by
    let T : R.LatchingMatchingFactorization (j := j) Y₀ :=
      { obj := K.obj
        incoming := pushout.inr _ _ ≫ K.leftMap
        outgoing := K.rightMap ≫ pullback.snd _ _
        fac := by
          rw [Category.assoc, ← Category.assoc K.leftMap, K.fac]
          simp [stageFactorizationMap] }
    let E := R.stageFactorizationOfData h f f₁ f₂ hfac K
    have hY_T : R.enlargedStageExtraction Y₀ ⟨E.mid, E.mid_restrict⟩ = T :=
      (R.enlargedStageExtraction_eq_equiv h Y₀ ⟨E.mid, E.mid_restrict⟩).trans
        ((R.enlargedStageFunctorEquivLatchingMatching h Y₀).apply_symm_apply T)
    have hobj : (R.stageFactorizationToData h f f₁ f₂ hfac E).obj = K.obj :=
      (R.stageFactorizationToData_obj h f f₁ f₂ hfac E).trans
        (congrArg LatchingMatchingFactorization.obj hY_T)
    have hEobj : E.mid.obj ⟨j, Or.inr rfl⟩ = K.obj :=
      (R.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm.trans hobj
    refine StageFactorizationData.ext hobj ?_ ?_
    · refine hom_heq_right hobj _ _ ?_
      apply pushout.hom_ext
      · rw [← Category.assoc (pushout.inl _ _),
          R.stageFactorizationToData_inl_leftMap h f f₁ f₂ hfac E, Category.assoc, eqToHom_trans]
        exact R.stageFactorizationOfData_g₁_app_new h f f₁ f₂ hfac K hEobj
      · rw [← Category.assoc (pushout.inr _ _),
          R.stageFactorizationToData_inr_leftMap h f f₁ f₂ hfac E]
        have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E.mid)) :=
          E.mid_restrict.symm ▸ inferInstance
        have h1 := R.stageIncoming_eqToHom E.mid_restrict
        have h2 := R.stageIncoming_of_extraction_eq E.mid_restrict hY_T
        have h3 := h1.symm.trans h2
        have h4 := congrArg (· ≫ eqToHom hEobj) h3
        simpa [T, Category.assoc] using h4
    · refine hom_heq_left hobj _ _ ?_
      apply pullback.hom_ext
      · rw [Category.assoc, R.stageFactorizationToData_rightMap_fst h f f₁ f₂ hfac E,
          ← Category.assoc, eqToHom_trans]
        exact R.stageFactorizationOfData_g₂_app_new h f f₁ f₂ hfac K hEobj
      · rw [Category.assoc, R.stageFactorizationToData_rightMap_snd h f f₁ f₂ hfac E]
        have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E.mid)) :=
          E.mid_restrict.symm ▸ inferInstance
        have h1 := R.stageOutgoing_eqToHom E.mid_restrict
        have h2 := R.stageOutgoing_of_extraction_eq E.mid_restrict hY_T
        have h3 := h1.symm.trans h2
        have h4 := congrArg (eqToHom hEobj.symm ≫ ·) h3
        simpa [T, ← Category.assoc] using h4

end StageLiftingAndFactorization

end Naturality

/-! ## Exact necessity and sufficiency of the Hub #2852 endomorphism condition -/

section ExactNecessity

set_option backward.isDefEq.respectTransparency false

variable (R : ReedyCategory J) {P : ObjectProperty J} {j : J}

private theorem factorization_eq_of_reedy {A B : J} {f : A ⟶ B}
    (a b : R.left.MapFactorizationData R.right f) : a = b := by
  let sq₁ : CommSq b.i a.i b.p a.p := ⟨by rw [a.fac, b.fac]⟩
  let sq₂ : CommSq a.i b.i a.p b.p := ⟨by rw [a.fac, b.fac]⟩
  obtain ⟨i, hi, _⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff a.i).1 a.hi b.p b.hp) sq₁
  obtain ⟨p, hp, _⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff b.i).1 b.hi a.p a.hp) sq₂
  let sqA : CommSq a.i a.i a.p a.p := ⟨rfl⟩
  let sqB : CommSq b.i b.i b.p b.p := ⟨rfl⟩
  obtain ⟨_, _, huA⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff a.i).1 a.hi a.p a.hp) sqA
  obtain ⟨_, _, huB⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff b.i).1 b.hi b.p b.hp) sqB
  have idA : i ≫ p = 𝟙 a.Z := (huA _
    ⟨by rw [← Category.assoc, hi.1, hp.1], by rw [Category.assoc, hp.2, hi.2]⟩).trans
      (huA _ ⟨Category.comp_id _, Category.id_comp _⟩).symm
  have idB : p ≫ i = 𝟙 b.Z := (huB _
    ⟨by rw [← Category.assoc, hp.1, hi.1], by rw [Category.assoc, hi.2, hp.2]⟩).trans
      (huB _ ⟨Category.comp_id _, Category.id_comp _⟩).symm
  let : IsIso i := ⟨p, idA, idB⟩
  obtain ⟨e, he⟩ := R.iso_eqToHom i
  cases a with
  | mk aZ ai ap af al ar =>
    cases b with
    | mk bZ bi bp bf bl br =>
      dsimp only at e hi he
      subst bZ
      rw [he, eqToHom_refl, Category.comp_id, Category.id_comp] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rfl

private theorem left_id_mem (X : J) : R.left (𝟙 X) := by
  apply (R.factorizationSystem.left_iff _).2
  intro _ _ p _
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ⟨f, ⟨Category.id_comp _, ?_⟩, ?_⟩
  · simpa only [Category.id_comp] using sq.w
  · intro d hd
    simpa only [Category.id_comp] using hd.1

private theorem left_comp_mem {A B C : J} {i : A ⟶ B} {k : B ⟶ C}
    (hi : R.left i) (hk : R.left k) : R.left (i ≫ k) := by
  apply (R.factorizationSystem.left_iff _).2
  intro _ _ p hp
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ?_
  let sq₁ : CommSq f i p (k ≫ g) := ⟨by rw [sq.w, Category.assoc]⟩
  obtain ⟨l, hl, hul⟩ := hasUniqueLiftingProperty_iff.1 ((R.factorizationSystem.left_iff i).1 hi p hp) sq₁
  let sq₂ : CommSq l k p g := ⟨hl.2⟩
  obtain ⟨m, hm, hum⟩ := hasUniqueLiftingProperty_iff.1 ((R.factorizationSystem.left_iff k).1 hk p hp) sq₂
  refine ⟨m, ⟨by rw [Category.assoc, hm.1, hl.1], hm.2⟩, ?_⟩
  intro d hd
  have hl' : k ≫ d = l := hul _ ⟨by rw [← Category.assoc, hd.1], by rw [Category.assoc, hd.2]⟩
  exact hum d ⟨hl', hd.2⟩

/-- In any filtration stage, if a composite `u ≫ v : j ⟶ j` factors through `P`, then its
unique `(left, right)`-factorization has middle object in `P`. -/
theorem factorizationMiddle_mem_of_factors_through_earlier (h : R.FiltrationStage P j)
    {a : P.FullSubcategory} (u : j ⟶ a.obj) (v : a.obj ⟶ j)
    (d : R.left.MapFactorizationData R.right (u ≫ v)) : P d.Z := by
  let du := R.factorMap u
  let dv := R.factorMap v
  have hmu : P du.Z := h.factor_out_mem a.property du
  have hmv : P dv.Z := h.factor_in_mem a.property dv
  let dm := R.factorMap (du.p ≫ dv.i)
  have hmm : P dm.Z := R.factorizationMiddle_mem P h.earlier dm hmv
  let d' : R.left.MapFactorizationData R.right (u ≫ v) :=
    ⟨dm.Z, du.i ≫ dm.i, dm.p ≫ dv.p, by
      rw [Category.assoc, ← Category.assoc dm.i, dm.fac, Category.assoc du.p,
        dv.fac, ← Category.assoc, du.fac],
      R.left_comp_mem du.hi dm.hi, R.right.comp_mem _ _ dm.hp dv.hp⟩
  have hEq : d = d' := R.factorization_eq_of_reedy d d'
  exact hEq ▸ hmm

/-- The identity endomorphism of the adjoined object `j` never factors through `P`. -/
theorem id_not_factors_through_earlier (h : R.FiltrationStage P j) :
    ¬ ∃ (a : P.FullSubcategory) (u : j ⟶ a.obj) (v : a.obj ⟶ j), u ≫ v = 𝟙 j := by
  rintro ⟨a, u, v, huv⟩
  let d : R.left.MapFactorizationData R.right (u ≫ v) :=
    ⟨j, 𝟙 j, 𝟙 j, (Category.id_comp _).trans huv.symm, R.left_id_mem j, R.right.id_mem j⟩
  exact h.new_not_earlier (R.factorizationMiddle_mem_of_factors_through_earlier h u v d)

/-- Exact characterization of the Hub #2852 endomorphism condition at a filtration stage:
every distinguished left and right endomorphism of `j` is the identity if and only if
every nonidentity endomorphism of `j` factors through the earlier stage `P`. -/
theorem endo_eq_id_iff_factors_through_earlier (h : R.FiltrationStage P j) :
    ((∀ f : j ⟶ j, R.left f → f = 𝟙 j) ∧ (∀ f : j ⟶ j, R.right f → f = 𝟙 j)) ↔
      ∀ f : j ⟶ j, f ≠ 𝟙 j → ∃ (a : P.FullSubcategory) (u : j ⟶ a.obj) (v : a.obj ⟶ j),
        u ≫ v = f := by
  constructor
  · rintro ⟨hL, hR⟩ f hf
    let d := R.factorMap f
    have hZ : P d.Z := by
      by_cases hz : d.Z = j
      · generalize hd : d = d' at hz ⊢
        cases d' with
        | mk Z i p fac hi hp =>
          dsimp only at hz
          subst Z
          exact False.elim (hf (by rw [← fac, hL _ hi, hR _ hp, Category.id_comp]))
      · exact h.predecessors (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)
    exact ⟨⟨d.Z, hZ⟩, d.i, d.p, d.fac⟩
  · intro hFac
    constructor
    · intro f hf
      by_contra hne
      obtain ⟨a, u, v, huv⟩ := hFac f hne
      let d : R.left.MapFactorizationData R.right (u ≫ v) :=
        ⟨j, f, 𝟙 j, (Category.comp_id f).trans huv.symm, hf, R.right.id_mem j⟩
      exact h.new_not_earlier (R.factorizationMiddle_mem_of_factors_through_earlier h u v d)
    · intro f hf
      by_contra hne
      obtain ⟨a, u, v, huv⟩ := hFac f hne
      let d : R.left.MapFactorizationData R.right (u ≫ v) :=
        ⟨j, 𝟙 j, f, (Category.id_comp f).trans huv.symm, R.left_id_mem j, hf⟩
      exact h.new_not_earlier (R.factorizationMiddle_mem_of_factors_through_earlier h u v d)

private noncomputable def stageActionFunctor (P : ObjectProperty J) (j : J)
    (Q : Type (max u v)) (zero : Q) (act : (j ⟶ j) → Q → Q)
    (act_id : ∀ q, act (𝟙 j) q = q)
    (act_comp : ∀ f g q, act (f ≫ g) q = act g (act f q))
    (act_zero : ∀ f, act f zero = zero)
    (act_factors : ∀ {a : P.FullSubcategory} (u : j ⟶ a.obj) (v : a.obj ⟶ j) q,
      act (u ≫ v) q = zero) :
    (enlargedStageProperty P j).FullSubcategory ⥤ Type (max u v) := by
  classical
  let obj : (enlargedStageProperty P j).FullSubcategory → Type (max u v) :=
    fun x ↦ if P x.obj then PUnit.{max u v + 1} else Q
  have obj_pos : ∀ {x : (enlargedStageProperty P j).FullSubcategory}, P x.obj →
      obj x = PUnit.{max u v + 1} := fun hx ↦ ite_eq_left hx
  have obj_neg : ∀ {x : (enlargedStageProperty P j).FullSubcategory}, ¬ P x.obj →
      obj x = Q := fun hx ↦ ite_eq_right hx
  refine
    { obj := obj
      map := fun {a b} f ↦
        if ha : P a.obj then
          if hb : P b.obj then
            eqToHom (obj_pos ha) ≫ TypeCat.ofHom (fun _ ↦ PUnit.unit) ≫ eqToHom (obj_pos hb).symm
          else
            eqToHom (obj_pos ha) ≫ TypeCat.ofHom (fun _ ↦ zero) ≫ eqToHom (obj_neg hb).symm
        else
          if hb : P b.obj then
            eqToHom (obj_neg ha) ≫ TypeCat.ofHom (fun _ ↦ PUnit.unit) ≫ eqToHom (obj_pos hb).symm
          else
            have haj : a.obj = j := a.property.resolve_left ha
            have hbj : b.obj = j := b.property.resolve_left hb
            let f' : j ⟶ j := eqToHom haj.symm ≫ f.hom ≫ eqToHom hbj
            eqToHom (obj_neg ha) ≫ TypeCat.ofHom (act f') ≫ eqToHom (obj_neg hb).symm
      map_id := fun a ↦ by
        by_cases ha : P a.obj
        · simp only [dite_eq_left ha]
          have heq : TypeCat.ofHom (fun _ : PUnit.{max u v + 1} ↦ PUnit.unit) = 𝟙 PUnit := rfl
          rw [heq, Category.id_comp, eqToHom_trans, eqToHom_refl]
        · simp only [dite_eq_right ha]
          have haj : a.obj = j := a.property.resolve_left ha
          have hf' : eqToHom haj.symm ≫ (𝟙 a : a ⟶ a).hom ≫ eqToHom haj = 𝟙 j := by
            change eqToHom haj.symm ≫ 𝟙 a.obj ≫ eqToHom haj = 𝟙 j
            rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
          rw [hf']
          have hact : TypeCat.ofHom (act (𝟙 j)) = 𝟙 Q := by
            apply ConcreteCategory.hom_ext
            intro q
            exact act_id q
          rw [hact, Category.id_comp, eqToHom_trans, eqToHom_refl]
      map_comp := fun {a b c} f g ↦ by
        by_cases ha : P a.obj <;> by_cases hb : P b.obj <;> by_cases hc : P c.obj
        · simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rfl
        · simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_right hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rfl
        · simp only [dite_eq_left ha, dite_eq_right hb, dite_eq_left hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rfl
        · simp only [dite_eq_left ha, dite_eq_right hb, dite_eq_right hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have hbj : b.obj = j := b.property.resolve_left hb
          have hcj : c.obj = j := c.property.resolve_left hc
          have hcomp : TypeCat.ofHom (fun _ : PUnit.{max u v + 1} ↦ zero) =
              TypeCat.ofHom (fun _ : PUnit.{max u v + 1} ↦ zero) ≫
                TypeCat.ofHom (act (eqToHom hbj.symm ≫ g.hom ≫ eqToHom hcj)) := by
            apply ConcreteCategory.hom_ext
            intro _
            exact (act_zero _).symm
          rw [← Category.assoc (TypeCat.ofHom (fun _ ↦ zero)), ← hcomp]
        · simp only [dite_eq_right ha, dite_eq_left hb, dite_eq_left hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rfl
        · simp only [dite_eq_right ha, dite_eq_left hb, dite_eq_right hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have haj : a.obj = j := a.property.resolve_left ha
          have hcj : c.obj = j := c.property.resolve_left hc
          have hfg : eqToHom haj.symm ≫ (f ≫ g).hom ≫ eqToHom hcj =
              (eqToHom haj.symm ≫ f.hom) ≫ (g.hom ≫ eqToHom hcj) := by
            simp [Category.assoc]
          have hcomp : TypeCat.ofHom (act (eqToHom haj.symm ≫ (f ≫ g).hom ≫ eqToHom hcj)) =
              TypeCat.ofHom (fun _ : Q ↦ PUnit.unit) ≫
                TypeCat.ofHom (fun _ : PUnit.{max u v + 1} ↦ zero) := by
            apply ConcreteCategory.hom_ext
            intro q
            rw [hfg]
            exact act_factors (a := ⟨b.obj, hb⟩) (eqToHom haj.symm ≫ f.hom) (g.hom ≫ eqToHom hcj) q
          rw [← Category.assoc (TypeCat.ofHom (fun _ : Q ↦ PUnit.unit)), ← hcomp]
        · simp only [dite_eq_right ha, dite_eq_right hb, dite_eq_left hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rfl
        · simp only [dite_eq_right ha, dite_eq_right hb, dite_eq_right hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have haj : a.obj = j := a.property.resolve_left ha
          have hbj : b.obj = j := b.property.resolve_left hb
          have hcj : c.obj = j := c.property.resolve_left hc
          have hfg : eqToHom haj.symm ≫ (f ≫ g).hom ≫ eqToHom hcj =
              (eqToHom haj.symm ≫ f.hom ≫ eqToHom hbj) ≫
                (eqToHom hbj.symm ≫ g.hom ≫ eqToHom hcj) := by
            simp [Category.assoc]
          have hcomp : TypeCat.ofHom (act (eqToHom haj.symm ≫ (f ≫ g).hom ≫ eqToHom hcj)) =
              TypeCat.ofHom (act (eqToHom haj.symm ≫ f.hom ≫ eqToHom hbj)) ≫
                TypeCat.ofHom (act (eqToHom hbj.symm ≫ g.hom ≫ eqToHom hcj)) := by
            apply ConcreteCategory.hom_ext
            intro q
            rw [hfg]
            exact act_comp _ _ q
          rw [← Category.assoc (TypeCat.ofHom (act _)), ← hcomp] }

/-- If a nonidentity endomorphism `e : j ⟶ j` does not factor through `P`, then the
canonical stage extraction map on `Type (max u v)` fails to be injective on the constant
terminal diagram, via two Rees-quotient actions conjugate by a transposition. -/
theorem not_injective_enlargedStageExtraction_of_not_factors (h : R.FiltrationStage P j)
    (e : j ⟶ j) (hne : e ≠ 𝟙 j)
    (hnot : ¬ ∃ (a : P.FullSubcategory) (u : j ⟶ a.obj) (v : a.obj ⟶ j), u ≫ v = e) :
    ¬ Function.Injective (R.enlargedStageExtraction (P := P) (j := j)
      ((CategoryTheory.Functor.const P.FullSubcategory).obj PUnit.{max u v + 1})) := by
  classical
  let X : P.FullSubcategory ⥤ Type (max u v) :=
    (CategoryTheory.Functor.const P.FullSubcategory).obj PUnit.{max u v + 1}
  let Factors (f : j ⟶ j) : Prop :=
    ∃ (a : P.FullSubcategory) (u : j ⟶ a.obj) (v : a.obj ⟶ j), u ≫ v = f
  let S : Type v := {f : j ⟶ j // ¬ Factors f}
  let Q : Type (max u v) := ULift.{u, v} (Option S)
  let zero : Q := ULift.up none
  let idS : S := ⟨𝟙 j, R.id_not_factors_through_earlier h⟩
  let eS : S := ⟨e, hnot⟩
  let act (f : j ⟶ j) : Q → Q := fun q ↦
    match q.down with
    | none => zero
    | some x =>
      if hx : Factors (x.1 ≫ f) then zero else ULift.up (some ⟨x.1 ≫ f, hx⟩)
  have act_id (q : Q) : act (𝟙 j) q = q := by
    rcases q with ⟨_ | x⟩
    · rfl
    · dsimp only [act]
      have hx : ¬ Factors (x.1 ≫ 𝟙 j) := by simpa only [Category.comp_id] using x.2
      rw [dite_eq_right hx]
      congr 1; congr 1; apply Subtype.ext; exact Category.comp_id x.1
  have act_comp (f g : j ⟶ j) (q : Q) : act (f ≫ g) q = act g (act f q) := by
    rcases q with ⟨_ | x⟩
    · rfl
    · dsimp only [act]
      by_cases hxf : Factors (x.1 ≫ f)
      · obtain ⟨a, u, v, huv⟩ := hxf
        have hxfg : Factors (x.1 ≫ (f ≫ g)) :=
          ⟨a, u, v ≫ g, by rw [← Category.assoc, huv, Category.assoc]⟩
        rw [dite_eq_left hxfg, dite_eq_left ⟨a, u, v, huv⟩]
      · rw [dite_eq_right hxf]
        dsimp only
        by_cases hxfg : Factors ((x.1 ≫ f) ≫ g)
        · have hxfg' : Factors (x.1 ≫ (f ≫ g)) := by simpa only [Category.assoc] using hxfg
          rw [dite_eq_left hxfg', dite_eq_left hxfg]
        · have hxfg' : ¬ Factors (x.1 ≫ (f ≫ g)) := by simpa only [Category.assoc] using hxfg
          rw [dite_eq_right hxfg', dite_eq_right hxfg]
          congr 1; congr 1; apply Subtype.ext; exact (Category.assoc x.1 f g).symm
  have act_factors {f : j ⟶ j} (hf : Factors f) (q : Q) : act f q = zero := by
    rcases q with ⟨_ | x⟩
    · rfl
    · obtain ⟨a, u, v, huv⟩ := hf
      have hxf : Factors (x.1 ≫ f) := ⟨a, x.1 ≫ u, v, by rw [Category.assoc, huv]⟩
      dsimp only [act]
      rw [dite_eq_left hxf]
  -- Swap `some idS` and `some eS`, fixing `zero` and all other points.
  let τ : Q → Q := fun q ↦
    if q = ULift.up (some idS) then ULift.up (some eS)
    else if q = ULift.up (some eS) then ULift.up (some idS)
    else q
  have hne_pts : ULift.up (some idS) ≠ (ULift.up (some eS) : Q) := by
    intro heq
    have := congrArg (fun q : Q ↦ q.down) heq
    simp only [Option.some.injEq] at this
    exact hne (congrArg Subtype.val this).symm
  have τ_invol (q : Q) : τ (τ q) = q := by
    by_cases h1 : q = ULift.up (some idS)
    · subst h1
      dsimp only [τ]
      rw [ite_eq_left rfl, ite_eq_right hne_pts.symm, ite_eq_left rfl]
    · by_cases h2 : q = ULift.up (some eS)
      · subst h2
        dsimp only [τ]
        rw [ite_eq_right hne_pts.symm, ite_eq_left rfl, ite_eq_left rfl]
      · dsimp only [τ]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  have τ_zero : τ zero = zero := by
    have hz1 : zero ≠ ULift.up (some idS) := fun heq ↦ by
      have h' : (none : Option S) = some idS := congrArg (fun q : Q ↦ q.down) heq
      cases h'
    have hz2 : zero ≠ ULift.up (some eS) := fun heq ↦ by
      have h' : (none : Option S) = some eS := congrArg (fun q : Q ↦ q.down) heq
      cases h'
    dsimp only [τ]
    rw [ite_eq_right hz1, ite_eq_right hz2]
  let F₁ : (enlargedStageProperty P j).FullSubcategory ⥤ Type (max u v) :=
    stageActionFunctor P j Q zero act act_id act_comp (fun _ ↦ rfl)
      (fun u v q ↦ act_factors ⟨_, u, v, rfl⟩ q)
  let F₂ : (enlargedStageProperty P j).FullSubcategory ⥤ Type (max u v) :=
    stageActionFunctor P j Q zero (fun f q ↦ τ (act f (τ q)))
      (fun q ↦ by rw [act_id, τ_invol])
      (fun f g q ↦ by rw [τ_invol, act_comp])
      (fun _ ↦ by rw [τ_zero]; exact τ_zero)
      (fun u v q ↦ by rw [act_factors ⟨_, u, v, rfl⟩, τ_zero])
  have h1 : earlierToEnlargedStage P j ⋙ F₁ = X :=
    CategoryTheory.Functor.ext (fun a ↦ ite_eq_left a.property) (fun _ b _ ↦ by
      apply (cancel_mono (eqToHom (ite_eq_left b.property))).1
      apply ConcreteCategory.hom_ext
      intro _
      exact Subsingleton.elim (α := PUnit.{max u v + 1}) _ _)
  have h2 : earlierToEnlargedStage P j ⋙ F₂ = X :=
    CategoryTheory.Functor.ext (fun a ↦ ite_eq_left a.property) (fun _ b _ ↦ by
      apply (cancel_mono (eqToHom (ite_eq_left b.property))).1
      apply ConcreteCategory.hom_ext
      intro _
      exact Subsingleton.elim (α := PUnit.{max u v + 1}) _ _)
  have hsame : R.enlargedStageExtraction X ⟨F₁, h1⟩ = R.enlargedStageExtraction X ⟨F₂, h2⟩ := by
    have hobj1 := R.enlargedStageExtraction_obj X ⟨F₁, h1⟩
    have hobj2 := R.enlargedStageExtraction_obj X ⟨F₂, h2⟩
    have hobj : (R.enlargedStageExtraction X ⟨F₁, h1⟩).obj =
        (R.enlargedStageExtraction X ⟨F₂, h2⟩).obj := hobj1.trans hobj2.symm
    refine LatchingMatchingFactorization.ext hobj ?_ ?_
    · refine hom_heq_right hobj _ _ ?_
      have hin1 := R.stageIncoming_eqToHom h1
      have hin2 := R.stageIncoming_eqToHom h2
      have hstage_in : R.latchingColimitMap (P := P) (j := j) (eqToHom h1.symm) ≫ R.stageIncoming F₁ =
          R.latchingColimitMap (P := P) (j := j) (eqToHom h2.symm) ≫ R.stageIncoming F₂ := by
        apply colimit.hom_ext
        intro a
        rw [R.latchingColimitMap_ι_assoc, R.stageIncoming_ι, R.latchingColimitMap_ι_assoc,
          R.stageIncoming_ι]
        change (eqToHom h1.symm).app a.obj.left ≫ F₁.map _ =
          (eqToHom h2.symm).app a.obj.left ≫ F₂.map _
        have ha : P ((earlierToEnlargedStage P j).obj a.obj.left).obj := a.obj.left.property
        apply ConcreteCategory.hom_ext
        intro x
        simp only [F₁, F₂, stageActionFunctor, dite_eq_left ha,
          dite_eq_right h.new_not_earlier, types_comp_apply]
      have hEq := hin1.symm.trans (hstage_in.trans hin2)
      have hEq' := congrArg (· ≫ eqToHom hobj2.symm) hEq
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hEq'
    · refine hom_heq_left hobj _ _ ?_
      have hout1 := R.stageOutgoing_eqToHom h1
      have hout2 := R.stageOutgoing_eqToHom h2
      have hstage_out : R.stageOutgoing F₁ ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom h1) =
          R.stageOutgoing F₂ ≫ R.matchingLimitMap (P := P) (j := j) (eqToHom h2) := by
        apply limit.hom_ext
        intro b
        rw [Category.assoc, R.matchingLimitMap_π, ← Category.assoc, R.stageOutgoing_π,
          Category.assoc, R.matchingLimitMap_π, ← Category.assoc, R.stageOutgoing_π]
        apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := PUnit.{max u v + 1}) _ _
      have hEq := hout1.symm.trans (hstage_out.trans hout2)
      have hEq' := congrArg (eqToHom hobj2 ≫ ·) hEq
      simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using hEq'
  intro hInj
  have hF : F₁ = F₂ := congrArg Subtype.val (hInj hsame)
  let jObj : (enlargedStageProperty P j).FullSubcategory := ⟨j, Or.inr rfl⟩
  let eHom : jObj ⟶ jObj := ObjectProperty.homMk e
  have hmap : eqToHom (congrArg (fun F ↦ F.obj jObj) hF.symm) ≫ F₁.map eHom ≫
      eqToHom (congrArg (fun F ↦ F.obj jObj) hF) = F₂.map eHom :=
    (CategoryTheory.Functor.congr_hom hF.symm eHom).symm
  have hact_eq : TypeCat.ofHom (act e) = TypeCat.ofHom (fun q ↦ τ (act e (τ q))) := by
    have hmap' := congrArg (fun k ↦ eqToHom (ite_eq_right h.new_not_earlier).symm ≫ k ≫
      eqToHom (ite_eq_right h.new_not_earlier)) hmap
    simp only [F₁, F₂, stageActionFunctor, jObj, eHom, dite_eq_right h.new_not_earlier,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] at hmap'
    exact hmap'
  have hval := congrArg (fun k : Q ⟶ Q ↦ k (ULift.up (some idS))) hact_eq
  change act e (ULift.up (some idS)) = τ (act e (τ (ULift.up (some idS)))) at hval
  have hlhs : act e (ULift.up (some idS)) = ULift.up (some eS) := by
    dsimp only [act, idS]
    have hnot' : ¬ Factors (𝟙 j ≫ e) := by simpa only [Category.id_comp] using hnot
    rw [dite_eq_right hnot']
    congr 1; congr 1; apply Subtype.ext; exact Category.id_comp e
  have hτid : τ (ULift.up (some idS)) = ULift.up (some eS) := by
    dsimp only [τ]
    rw [ite_eq_left rfl]
  rw [hlhs, hτid] at hval
  have hval' := congrArg τ hval
  rw [τ_invol] at hval'
  have hτe : τ (ULift.up (some eS)) = ULift.up (some idS) := by
    dsimp only [τ]
    rw [ite_eq_right hne_pts.symm, ite_eq_left rfl]
  rw [hτe] at hval'
  dsimp only [act, eS] at hval'
  by_cases hee : Factors (e ≫ e)
  · rw [dite_eq_left hee] at hval'
    have hcontra : some idS = (none : Option S) := congrArg (fun q : Q ↦ q.down) hval'
    cases hcontra
  · rw [dite_eq_right hee] at hval'
    have hsub := congrArg (fun q : Q ↦ q.down) hval'
    simp only [Option.some.injEq] at hsub
    have heq : 𝟙 j = e ≫ e := congrArg Subtype.val hsub
    have : IsIso e := ⟨⟨e, heq.symm, heq.symm⟩⟩
    obtain ⟨he0, he1⟩ := R.iso_eqToHom e
    exact hne (he1.trans (by rw [Subsingleton.elim he0 rfl]; rfl))

/-- Exact necessary and sufficient characterization of HTT Corollary A.2.9.15:
at any filtration stage `(P, j)`, the canonical stage extraction map is bijective on
`Type (max u v)` (equivalently, injective on every diagram in `Type (max u v)`) if and
only if every distinguished left and right endomorphism of `j` is the identity. -/
theorem bijective_enlargedStageExtraction_iff_endo_eq_id (h : R.FiltrationStage P j) :
    (∀ (X : P.FullSubcategory ⥤ Type (max u v)),
      Function.Bijective (R.enlargedStageExtraction (j := j) X)) ↔
    ((∀ f : j ⟶ j, R.left f → f = 𝟙 j) ∧ (∀ f : j ⟶ j, R.right f → f = 𝟙 j)) := by
  constructor
  · intro hBij
    rw [R.endo_eq_id_iff_factors_through_earlier h]
    intro f hf
    by_contra hnot
    exact R.not_injective_enlargedStageExtraction_of_not_factors h f hf hnot (hBij _).1
  · rintro ⟨hL, hR⟩ X
    have heq : R.enlargedStageExtraction (j := j) X =
        R.enlargedStageFunctorEquivLatchingMatching (h.toStageExtension hL hR) X := by
      funext F
      exact R.enlargedStageExtraction_eq_equiv (h.toStageExtension hL hR) X F
    rw [heq]
    exact (R.enlargedStageFunctorEquivLatchingMatching (h.toStageExtension hL hR) X).bijective

/-- Exact necessary and sufficient characterization directly on a `GoodFiltration`:
the stage extraction map at stage `β` is bijective on `Type (max u v)` if and only if
every distinguished left and right endomorphism at `F.adjoined β` is the identity. -/
theorem GoodFiltration.bijective_enlargedStageExtraction_iff_endo_eq_id
    {R : ReedyCategory J} (F : GoodFiltration R) (β : Set.Iio F.length) :
    (∀ (X : (F.earlier β).FullSubcategory ⥤ Type (max u v)),
      Function.Bijective (R.enlargedStageExtraction (j := F.adjoined β) X)) ↔
    ((∀ f : F.adjoined β ⟶ F.adjoined β, R.left f → f = 𝟙 _) ∧
      (∀ f : F.adjoined β ⟶ F.adjoined β, R.right f → f = 𝟙 _)) :=
  R.bijective_enlargedStageExtraction_iff_endo_eq_id (F.filtrationStage β)

end ExactNecessity

end ReedyCategory

end HigherToposTheory
