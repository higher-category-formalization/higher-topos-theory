module

public import HigherToposTheory.Chapter1.ReedyLowerSubcategory
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Extension across one Reedy stage

[HTT Corollary A.2.9.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855)
(April 9, 2017, printed pp. 837–838), with the stage-local correction from
[Hub #2852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2852).
-/

universe u v w z

public section

open CategoryTheory Limits

namespace HigherToposTheory

namespace IsOrthogonalFactorizationSystem

variable {J : Type u} [Category.{v} J] {L R : MorphismProperty J}
  (h : IsOrthogonalFactorizationSystem L R)

include h

private theorem id_left (X : J) : L (𝟙 X) := by
  apply (h.left_iff _).2
  intro A B p hp
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ⟨f, ⟨Category.id_comp _, ?_⟩, ?_⟩
  · simpa only [Category.id_comp] using sq.w
  · intro d hd
    simpa only [Category.id_comp] using hd.1

private theorem id_right (X : J) : R (𝟙 X) := by
  apply (h.right_iff _).2
  intro A B i hi
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ⟨g, ⟨?_, Category.comp_id _⟩, ?_⟩
  · simpa only [Category.comp_id] using sq.w.symm
  · intro d hd
    simpa only [Category.comp_id] using hd.2

private theorem comp_left {A B C : J} {i : A ⟶ B} {j : B ⟶ C} (hi : L i) (hj : L j) :
    L (i ≫ j) := by
  apply (h.left_iff _).2
  intro X Y p hp
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ?_
  let sq₁ : CommSq f i p (j ≫ g) := ⟨by rw [sq.w, Category.assoc]⟩
  obtain ⟨l, hl, hul⟩ := hasUniqueLiftingProperty_iff.1 ((h.left_iff i).1 hi p hp) sq₁
  let sq₂ : CommSq l j p g := ⟨hl.2⟩
  obtain ⟨m, hm, hum⟩ := hasUniqueLiftingProperty_iff.1 ((h.left_iff j).1 hj p hp) sq₂
  refine ⟨m, ⟨by rw [Category.assoc, hm.1, hl.1], hm.2⟩, ?_⟩
  intro d hd
  have hl' : j ≫ d = l := hul _ ⟨by rw [← Category.assoc, hd.1], by rw [Category.assoc, hd.2]⟩
  exact hum d ⟨hl', hd.2⟩

private theorem comp_right {X Y Z : J} {p : X ⟶ Y} {q : Y ⟶ Z} (hp : R p) (hq : R q) :
    R (p ≫ q) := by
  apply (h.right_iff _).2
  intro A B i hi
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ?_
  let sq₁ : CommSq (f ≫ p) i q g := ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨l, hl, hul⟩ := hasUniqueLiftingProperty_iff.1 ((h.right_iff q).1 hq i hi) sq₁
  let sq₂ : CommSq f i p l := ⟨hl.1.symm⟩
  obtain ⟨m, hm, hum⟩ := hasUniqueLiftingProperty_iff.1 ((h.right_iff p).1 hp i hi) sq₂
  refine ⟨m, ⟨hm.1, by rw [← Category.assoc, hm.2, hl.2]⟩, ?_⟩
  intro d hd
  have hl' : d ≫ p = l := hul _ ⟨by rw [← Category.assoc, hd.1], by rw [Category.assoc, hd.2]⟩
  exact hum d ⟨hd.1, hl'⟩

private theorem cancel_right {X Y Z : J} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hq : R q) (hpq : R (p ≫ q)) : R p := by
  apply (h.right_iff _).2
  intro A B i hi
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ?_
  let sq₁ : CommSq f i (p ≫ q) (g ≫ q) := ⟨by simpa only [Category.assoc] using (congrArg (· ≫ q) sq.w)⟩
  obtain ⟨l, hl, hul⟩ := hasUniqueLiftingProperty_iff.1 ((h.right_iff _).1 hpq i hi) sq₁
  let sq₂ : CommSq (f ≫ p) i q (g ≫ q) := ⟨by simpa only [Category.assoc] using (congrArg (· ≫ q) sq.w)⟩
  obtain ⟨d, _, hud⟩ := hasUniqueLiftingProperty_iff.1 ((h.right_iff q).1 hq i hi) sq₂
  have hl' : l ≫ p = g :=
    (hud _ ⟨by rw [← Category.assoc, hl.1], by rw [Category.assoc, hl.2]⟩).trans
      (hud _ ⟨sq.w.symm, rfl⟩).symm
  exact ⟨l, ⟨hl.1, hl'⟩, fun k hk ↦ hul k ⟨hk.1, by rw [← Category.assoc, hk.2]⟩⟩

private theorem cancel_left {A B C : J} {i : A ⟶ B} {j : B ⟶ C}
    (hi : L i) (hij : L (i ≫ j)) : L j := by
  apply (h.left_iff _).2
  intro X Y p hp
  refine hasUniqueLiftingProperty_iff.2 fun {f g} sq ↦ ?_
  let sq₁ : CommSq (i ≫ f) (i ≫ j) p g := ⟨by simpa only [Category.assoc] using (congrArg (i ≫ ·) sq.w)⟩
  obtain ⟨l, hl, hul⟩ := hasUniqueLiftingProperty_iff.1 ((h.left_iff _).1 hij p hp) sq₁
  let sq₂ : CommSq (i ≫ f) i p (f ≫ p) := ⟨by rw [Category.assoc]⟩
  obtain ⟨d, _, hud⟩ := hasUniqueLiftingProperty_iff.1 ((h.left_iff i).1 hi p hp) sq₂
  have hl' : j ≫ l = f :=
    (hud _ ⟨by rw [← Category.assoc, hl.1], by rw [Category.assoc, hl.2, sq.w]⟩).trans
      (hud _ ⟨rfl, rfl⟩).symm
  exact ⟨l, ⟨hl', hl.2⟩, fun k hk ↦ hul k ⟨by rw [Category.assoc, hk.1], hk.2⟩⟩

end IsOrthogonalFactorizationSystem

namespace ReedyCategory

variable {J : Type u} [Category.{v} J] (R : ReedyCategory J)

private noncomputable def factor {X Y : J} (f : X ⟶ Y) :
    R.left.MapFactorizationData R.right f :=
  (R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData f).some

private theorem factorization_eq {X Y : J} {f : X ⟶ Y}
    (a b : R.left.MapFactorizationData R.right f) : a = b := by
  let sq₁ : CommSq b.i a.i b.p a.p := ⟨by rw [a.fac, b.fac]⟩
  let sq₂ : CommSq a.i b.i a.p b.p := ⟨by rw [a.fac, b.fac]⟩
  obtain ⟨i, hi, hui⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff a.i).1 a.hi b.p b.hp) sq₁
  obtain ⟨p, hp, hup⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff b.i).1 b.hi a.p a.hp) sq₂
  let sqA : CommSq a.i a.i a.p a.p := ⟨rfl⟩
  let sqB : CommSq b.i b.i b.p b.p := ⟨rfl⟩
  obtain ⟨qA, _, huA⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff a.i).1 a.hi a.p a.hp) sqA
  obtain ⟨qB, _, huB⟩ := hasUniqueLiftingProperty_iff.1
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

/-- Data of the earlier full stage and the corrected hypotheses at the single adjoined object. -/
structure StageExtension (P : ObjectProperty J) (j : J) : Prop where
  earlier : ∀ ⦃X Y : J⦄, reedyStep R.left R.right X Y → P Y → P X
  predecessors : ∀ ⦃X : J⦄, reedyStep R.left R.right X j → P X
  new_not_earlier : ¬ P j
  left_endomorphism : ∀ f : j ⟶ j, R.left f → f = 𝟙 j
  right_endomorphism : ∀ f : j ⟶ j, R.right f → f = 𝟙 j

/-- A good filtration yields the earlier-stage hypotheses at any stage satisfying
the two corrected endomorphism conditions. -/
theorem stageExtension_of_filtration {A : Type*} [Preorder A] (stage : J → A)
    (increases : ∀ ⦃X Y⦄, reedyStep R.left R.right X Y → stage X < stage Y)
    {j : J} {β : A} (hj : stage j = β)
    (left : ∀ f : j ⟶ j, R.left f → f = 𝟙 j)
    (right : ∀ f : j ⟶ j, R.right f → f = 𝟙 j) :
    R.StageExtension (fun x ↦ stage x < β) j where
  earlier {_ _} step ha := (increases step).trans ha
  predecessors {_} step := hj ▸ increases step
  new_not_earlier := by simpa only [hj] using (lt_irrefl β)
  left_endomorphism := left
  right_endomorphism := right

variable {P : ObjectProperty J} {j : J} (h : R.StageExtension P j)

include h

private theorem earlier_factor_in {X : J} (hX : P X) {f : X ⟶ j}
    (d : R.left.MapFactorizationData R.right f) : P d.Z := by
  by_cases hz : d.Z = j
  · cases d with
    | mk Z i p fac hi hp =>
      dsimp only at hz
      subst Z
      exact False.elim (h.new_not_earlier (h.earlier (reedyStep_iff.2
        ⟨fun e ↦ h.new_not_earlier (e.symm ▸ hX), Or.inr ⟨i, hi⟩⟩) hX))
  · exact h.predecessors (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)

private theorem earlier_factor_out {Y : J} (hY : P Y) {f : j ⟶ Y}
    (d : R.left.MapFactorizationData R.right f) : P d.Z :=
  R.factorizationMiddle_mem P h.earlier d hY

private theorem earlier_factor_endo {f : j ⟶ j} (hf : f ≠ 𝟙 j)
    (d : R.left.MapFactorizationData R.right f) : P d.Z := by
  by_cases hz : d.Z = j
  · cases d with
    | mk Z i p fac hi hp =>
      dsimp only at hz
      subst Z
      exact False.elim (hf (by rw [← fac, h.left_endomorphism _ hi,
        h.right_endomorphism _ hp, Category.id_comp]))
  · exact h.predecessors (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)

omit h in
/-- The nonidentity right arrows into the new object from the earlier stage.
Any arrow of the full slice between these objects is itself right. -/
abbrev LatchingIndex :=
  ObjectProperty.FullSubcategory (fun a : CostructuredArrow P.ι j ↦ R.right a.hom)

omit h in
/-- The nonidentity left arrows out of the new object into the earlier stage.
Any arrow of the full coslice between these objects is itself left. -/
abbrev StageMatchingIndex :=
  ObjectProperty.FullSubcategory (fun a : StructuredArrow j P.ι ↦ R.left a.hom)

omit h in
theorem latchingIndex_map_right {a b : R.LatchingIndex (P := P) (j := j)} (f : a ⟶ b) :
    R.right f.hom.left.hom := by
  apply R.factorizationSystem.cancel_right b.property
  rw [show f.hom.left.hom ≫ b.obj.hom = a.obj.hom from f.hom.w]
  exact a.property

omit h in
theorem matchingIndex_map_left {a b : R.StageMatchingIndex (P := P) (j := j)} (f : a ⟶ b) :
    R.left f.hom.right.hom := by
  apply R.factorizationSystem.cancel_left a.property
  rw [show a.obj.hom ≫ f.hom.right.hom = b.obj.hom from f.hom.w]
  exact b.property

section StageFunctors

variable {D : Type w} [Category.{z} D] (X : P.FullSubcategory ⥤ D)

/-- The underlying object of the enlarged stage. The single new object is indexed by
`none`, and the earlier objects are indexed by `some`. -/
@[expose] def stageObject (P : ObjectProperty J) (j : J) : Option P.FullSubcategory → J
  | none => j
  | some a => a.obj

/-- The stage with its original homs and their original composition. -/
abbrev AdjoinedStage (P : ObjectProperty J) (j : J) :=
  InducedCategory J (stageObject P j)

/-- The inclusion of the earlier objects into the single-object extension. -/
@[expose] def earlierStageInclusion (P : ObjectProperty J) (j : J) :
    P.FullSubcategory ⥤ AdjoinedStage P j where
  obj := Option.some
  map f := InducedCategory.homMk f.hom

/-- The target object of a diagram strictly extending the specified earlier diagram. -/
@[expose] def diagramObject (X : P.FullSubcategory ⥤ D) (A : D) :
    Option P.FullSubcategory → D
  | none => A
  | some a => X.obj a

omit h in
/-- The data of a functor on the enlarged stage extending the specified earlier functor.
Its objects and maps on the earlier stage are fixed. -/
@[ext]
structure StageDiagram where
  obj : D
  map {a b : Option P.FullSubcategory} :
    (stageObject P j a ⟶ stageObject P j b) → (diagramObject X obj a ⟶ diagramObject X obj b)
  map_id (a : Option P.FullSubcategory) : map (𝟙 (stageObject P j a)) = 𝟙 (diagramObject X obj a)
  map_comp {a b c : Option P.FullSubcategory} (f : stageObject P j a ⟶ stageObject P j b)
      (g : stageObject P j b ⟶ stageObject P j c) : map (f ≫ g) = map f ≫ map g
  map_earlier {a b : P.FullSubcategory} (f : a ⟶ b) : map (a := some a) (b := some b) f.hom = X.map f

omit h in
/-- The actual functor with the supplied values on the original objects and arrows. -/
@[expose] def StageDiagram.toFunctor (F : StageDiagram (j := j) X) : AdjoinedStage P j ⥤ D where
  obj := diagramObject X F.obj
  map f := F.map f.hom
  map_id := F.map_id
  map_comp f g := F.map_comp f.hom g.hom

omit h in
theorem StageDiagram.toFunctor_restriction (F : StageDiagram (j := j) X) :
    earlierStageInclusion P j ⋙ F.toFunctor = X := by
  refine Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  change F.map (a := some a) (b := some b) f.hom = 𝟙 _ ≫ X.map f ≫ 𝟙 _
  exact (F.map_earlier f).trans
    ((Category.id_comp (X.map f ≫ 𝟙 _)).trans (Category.comp_id _)).symm

omit h in
private theorem extendedObjectEq (F : AdjoinedStage P j ⥤ D)
    (e : earlierStageInclusion P j ⋙ F = X) :
    ∀ a : Option P.FullSubcategory, F.obj a = diagramObject X (F.obj none) a
  | none => rfl
  | some a => congrArg (fun G : P.FullSubcategory ⥤ D ↦ G.obj a) e

omit h in
private abbrev asStage (a : Option P.FullSubcategory) : AdjoinedStage P j := a

set_option backward.isDefEq.respectTransparency false in
omit h in
private def stageDiagramOfFunctor (F : AdjoinedStage P j ⥤ D)
    (e : earlierStageInclusion P j ⋙ F = X) : StageDiagram (j := j) X where
  obj := F.obj none
  map {a b} f := eqToHom (extendedObjectEq X F e a).symm ≫
    F.map (InducedCategory.homMk (X := asStage (j := j) a) (Y := asStage (j := j) b) f) ≫
      eqToHom (extendedObjectEq X F e b)
  map_id a := by
    change eqToHom (extendedObjectEq X F e a).symm ≫ F.map (𝟙 (asStage (j := j) a)) ≫ _ = _
    simp only [F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {a b c} f g := by
    have hfg : (InducedCategory.homMk (f ≫ g) : asStage (j := j) a ⟶ asStage (j := j) c) =
        (InducedCategory.homMk f : asStage (j := j) a ⟶ asStage (j := j) b) ≫ InducedCategory.homMk g := rfl
    rw [hfg, F.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  map_earlier {a b} f := by
    subst X
    change 𝟙 _ ≫ F.map (InducedCategory.homMk f.hom :
      asStage (j := j) (some a) ⟶ asStage (j := j) (some b)) ≫ 𝟙 _ = _
    exact (Category.id_comp _).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
omit h in
/-- Fixed-value diagrams are exactly functors whose restriction along the original
earlier inclusion is the specified functor. -/
def stageDiagramEquivFunctors :
    StageDiagram (j := j) X ≃ {F : AdjoinedStage P j ⥤ D // earlierStageInclusion P j ⋙ F = X} where
  toFun F := ⟨F.toFunctor, F.toFunctor_restriction⟩
  invFun F := stageDiagramOfFunctor X F.1 F.2
  left_inv F := by
    refine StageDiagram.ext rfl (heq_of_eq ?_)
    funext a b f
    change eqToHom (extendedObjectEq X F.toFunctor F.toFunctor_restriction a).symm ≫
      F.map f ≫ eqToHom (extendedObjectEq X F.toFunctor F.toFunctor_restriction b) = _
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  right_inv F := by
    apply Subtype.ext
    refine Functor.ext (fun a ↦ (extendedObjectEq X F.1 F.2 a).symm) ?_
    intro a b f
    rfl

omit h in
@[simp]
theorem stageDiagramEquivFunctors_symm_obj
    (F : {G : AdjoinedStage P j ⥤ D // earlierStageInclusion P j ⋙ G = X}) :
    ((stageDiagramEquivFunctors X).symm F).obj = F.1.obj none := by rfl

set_option backward.isDefEq.respectTransparency false in
omit h in
@[simp]
theorem stageDiagramEquivFunctors_symm_map_in (F : AdjoinedStage P j ⥤ D)
    (a : P.FullSubcategory) (f : a.obj ⟶ j) :
    ((stageDiagramEquivFunctors (earlierStageInclusion P j ⋙ F)).symm ⟨F, rfl⟩).map
      (a := some a) (b := none) f ≫
        eqToHom (stageDiagramEquivFunctors_symm_obj (earlierStageInclusion P j ⋙ F) ⟨F, rfl⟩) =
      F.map (InducedCategory.homMk (X := (some a : AdjoinedStage P j))
        (Y := (none : AdjoinedStage P j)) f) := by
  change (𝟙 _ ≫ F.map _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
omit h in
@[simp]
theorem stageDiagramEquivFunctors_symm_map_out (F : AdjoinedStage P j ⥤ D)
    (b : P.FullSubcategory) (f : j ⟶ b.obj) :
    eqToHom (stageDiagramEquivFunctors_symm_obj (earlierStageInclusion P j ⋙ F) ⟨F, rfl⟩).symm ≫
      ((stageDiagramEquivFunctors (earlierStageInclusion P j ⋙ F)).symm ⟨F, rfl⟩).map
        (a := none) (b := some b) f =
      F.map (InducedCategory.homMk (X := (none : AdjoinedStage P j))
        (Y := (some b : AdjoinedStage P j)) f) := by
  change 𝟙 _ ≫ (𝟙 _ ≫ F.map _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

end StageFunctors

section Diagrams

variable {D : Type w} [Category.{z} D] (X : P.FullSubcategory ⥤ D)

omit h in
/-- The values of the earlier functor on the original latching index. -/
@[expose] def latchingDiagram : R.LatchingIndex (P := P) (j := j) ⥤ D :=
  ObjectProperty.ι (fun a : CostructuredArrow P.ι j ↦ R.right a.hom) ⋙
    CostructuredArrow.proj P.ι j ⋙ X

omit h in
/-- The values of the earlier functor on the original matching index. -/
@[expose] def stageMatchingDiagram : R.StageMatchingIndex (P := P) (j := j) ⥤ D :=
  ObjectProperty.ι (fun a : StructuredArrow j P.ι ↦ R.left a.hom) ⋙
    StructuredArrow.proj j P.ι ⋙ X

omit h in
private def cross (a : R.LatchingIndex (P := P) (j := j))
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    (R.latchingDiagram (j := j) X).obj a ⟶ (R.stageMatchingDiagram (j := j) X).obj b :=
  X.map (ObjectProperty.homMk (a.obj.hom ≫ b.obj.hom))

set_option backward.isDefEq.respectTransparency false in
omit h in
private theorem cross_precomp {a a' : R.LatchingIndex (P := P) (j := j)}
    (f : a ⟶ a') (b : R.StageMatchingIndex (P := P) (j := j)) :
    (R.latchingDiagram (j := j) X).map f ≫ R.cross X a' b = R.cross X a b := by
  change X.map f.hom.left ≫ X.map (ObjectProperty.homMk (a'.obj.hom ≫ b.obj.hom)) = _
  rw [← X.map_comp]
  apply congrArg (fun m ↦ X.map m)
  apply ObjectProperty.hom_ext
  change f.hom.left.hom ≫ a'.obj.hom ≫ b.obj.hom = a.obj.hom ≫ b.obj.hom
  rw [← Category.assoc, show f.hom.left.hom ≫ a'.obj.hom = a.obj.hom from f.hom.w]

set_option backward.isDefEq.respectTransparency false in
omit h in
private theorem cross_postcomp (a : R.LatchingIndex (P := P) (j := j))
    {b b' : R.StageMatchingIndex (P := P) (j := j)} (f : b ⟶ b') :
    R.cross X a b ≫ (R.stageMatchingDiagram (j := j) X).map f = R.cross X a b' := by
  change X.map (ObjectProperty.homMk (a.obj.hom ≫ b.obj.hom)) ≫ X.map f.hom.right = _
  rw [← X.map_comp]
  apply congrArg (fun m ↦ X.map m)
  apply ObjectProperty.hom_ext
  change (a.obj.hom ≫ b.obj.hom) ≫ f.hom.right.hom = a.obj.hom ≫ b'.obj.hom
  rw [Category.assoc, show b.obj.hom ≫ f.hom.right.hom = b'.obj.hom from f.hom.w]

variable [HasColimit (R.latchingDiagram (j := j) X)] [HasLimit (R.stageMatchingDiagram (j := j) X)]

omit h in
private noncomputable def latchingToValue (b : R.StageMatchingIndex (P := P) (j := j)) :
    colimit (R.latchingDiagram (j := j) X) ⟶ (R.stageMatchingDiagram (j := j) X).obj b :=
  colimit.desc _ {
    pt := _
    ι := {
      app := fun a ↦ R.cross X a b
      naturality := by
        intro _ _ f
        change _ = R.cross X _ b ≫ 𝟙 _
        rw [Category.comp_id]
        exact R.cross_precomp X f b } }

omit h [HasLimit (R.stageMatchingDiagram (j := j) X)] in
@[reassoc]
private theorem latchingToValue_ι (a : R.LatchingIndex (P := P) (j := j))
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    colimit.ι _ a ≫ R.latchingToValue X b = R.cross X a b :=
  colimit.ι_desc _ _

omit h in
/-- The canonical latching-to-matching map, with components given by composition of the
original incoming and outgoing arrows in the earlier category. -/
noncomputable def latchingToMatching :
    colimit (R.latchingDiagram (j := j) X) ⟶ limit (R.stageMatchingDiagram (j := j) X) :=
  limit.lift _ {
    pt := _
    π := {
      app := R.latchingToValue X
      naturality := by
        intro b b' f
        change 𝟙 _ ≫ _ = _
        rw [Category.id_comp]
        apply colimit.hom_ext
        intro a
        exact (R.latchingToValue_ι X a b').trans
          ((R.latchingToValue_ι_assoc X a b ((R.stageMatchingDiagram X).map f)).trans
            (R.cross_postcomp X a f)).symm } }

set_option backward.isDefEq.respectTransparency false in
omit h in
private theorem latchingToMatching_fac (a : R.LatchingIndex (P := P) (j := j))
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    colimit.ι _ a ≫ R.latchingToMatching X ≫ limit.π _ b = R.cross X a b := by
  rw [latchingToMatching, limit.lift_π]
  exact R.latchingToValue_ι X a b

omit h in
/-- Each component of the canonical latching-to-matching map is the image of the
composite of the incoming right arrow and outgoing left arrow in the earlier stage. -/
@[reassoc (attr := simp)]
theorem latchingToMatching_ι_π (a : R.LatchingIndex (P := P) (j := j))
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    colimit.ι (R.latchingDiagram (j := j) X) a ≫ R.latchingToMatching (j := j) X ≫
      limit.π (R.stageMatchingDiagram (j := j) X) b =
        X.map (ObjectProperty.homMk (a.obj.hom ≫ b.obj.hom)) :=
  R.latchingToMatching_fac X a b

omit h in
/-- The new value and the two original structure maps of the Reedy extension. -/
@[ext]
structure LatchingMatchingFactorization where
  obj : D
  incoming : colimit (R.latchingDiagram (j := j) X) ⟶ obj
  outgoing : obj ⟶ limit (R.stageMatchingDiagram (j := j) X)
  fac : incoming ≫ outgoing = R.latchingToMatching X

variable (T : R.LatchingMatchingFactorization (j := j) X)

private abbrev inIndex {a : P.FullSubcategory} (f : a.obj ⟶ j) (hf : R.right f) :
    R.LatchingIndex (P := P) (j := j) :=
  ⟨CostructuredArrow.mk f, hf⟩

private abbrev outIndex {b : P.FullSubcategory} (f : j ⟶ b.obj) (hf : R.left f) :
    R.StageMatchingIndex (P := P) (j := j) :=
  ⟨StructuredArrow.mk f, hf⟩

private noncomputable def inRight (a : R.LatchingIndex (P := P) (j := j)) :
    X.obj a.obj.left ⟶ T.obj :=
  colimit.ι (R.latchingDiagram (j := j) X) a ≫ T.incoming

private noncomputable def outLeft (b : R.StageMatchingIndex (P := P) (j := j)) :
    T.obj ⟶ X.obj b.obj.right :=
  T.outgoing ≫ limit.π (R.stageMatchingDiagram (j := j) X) b

include h in
private noncomputable def inValue {a : P.FullSubcategory} (f : a.obj ⟶ j) :
    X.obj a ⟶ T.obj :=
  let d := R.factor f
  X.map (ObjectProperty.homMk d.i : a ⟶ ⟨d.Z, R.earlier_factor_in h a.property d⟩) ≫
    R.inRight X T (R.inIndex d.p d.hp)

include h in
private noncomputable def outValue {b : P.FullSubcategory} (f : j ⟶ b.obj) :
    T.obj ⟶ X.obj b :=
  let d := R.factor f
  R.outLeft X T (R.outIndex (b := ⟨d.Z, R.earlier_factor_out h b.property d⟩) d.i d.hi) ≫
    X.map (ObjectProperty.homMk d.p)

include h in
private theorem inValue_ofFactor {a : P.FullSubcategory} (f : a.obj ⟶ j)
    (d : R.left.MapFactorizationData R.right f) (hd : P d.Z) :
    R.inValue h X T f =
      X.map (ObjectProperty.homMk d.i : a ⟶ ⟨d.Z, hd⟩) ≫ R.inRight X T (R.inIndex d.p d.hp) := by
  exact congrArg (fun d' : R.left.MapFactorizationData R.right f ↦
    X.map (ObjectProperty.homMk d'.i : a ⟶ ⟨d'.Z, R.earlier_factor_in h a.property d'⟩) ≫
    R.inRight X T (R.inIndex d'.p d'.hp)) (R.factorization_eq (R.factor f) d)

include h in
private theorem outValue_ofFactor {b : P.FullSubcategory} (f : j ⟶ b.obj)
    (d : R.left.MapFactorizationData R.right f) (hd : P d.Z) :
    R.outValue h X T f =
      R.outLeft X T (R.outIndex (b := ⟨d.Z, hd⟩) d.i d.hi) ≫ X.map (ObjectProperty.homMk d.p) := by
  exact congrArg (fun d' : R.left.MapFactorizationData R.right f ↦
    R.outLeft X T (R.outIndex (b := ⟨d'.Z, R.earlier_factor_out h b.property d'⟩) d'.i d'.hi) ≫
    X.map (ObjectProperty.homMk d'.p)) (R.factorization_eq (R.factor f) d)

include h in
private theorem inValue_right {a : P.FullSubcategory} (f : a.obj ⟶ j) (hf : R.right f) :
    R.inValue h X T f = R.inRight X T (R.inIndex f hf) := by
  let d : R.left.MapFactorizationData R.right f :=
    ⟨a.obj, 𝟙 _, f, Category.id_comp _, R.factorizationSystem.id_left _, hf⟩
  rw [R.inValue_ofFactor h X T f d a.property]
  change X.map (𝟙 a) ≫ _ = _
  rw [X.map_id]
  exact Category.id_comp _

include h in
private theorem outValue_left {b : P.FullSubcategory} (f : j ⟶ b.obj) (hf : R.left f) :
    R.outValue h X T f = R.outLeft X T (R.outIndex f hf) := by
  let d : R.left.MapFactorizationData R.right f :=
    ⟨b.obj, f, 𝟙 _, Category.comp_id _, hf, R.factorizationSystem.id_right _⟩
  rw [R.outValue_ofFactor h X T f d b.property]
  change _ ≫ X.map (𝟙 b) = _
  rw [X.map_id]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem inValue_precomp {a b : P.FullSubcategory} (g : a ⟶ b) (f : b.obj ⟶ j) :
    R.inValue h X T (g.hom ≫ f) = X.map g ≫ R.inValue h X T f := by
  let da := R.factor (g.hom ≫ f)
  let db := R.factor f
  let ma : P.FullSubcategory := ⟨da.Z, R.earlier_factor_in h a.property da⟩
  let mb : P.FullSubcategory := ⟨db.Z, R.earlier_factor_in h b.property db⟩
  let sq : CommSq (g.hom ≫ db.i) da.i db.p da.p :=
    ⟨by rw [Category.assoc, db.fac, da.fac]⟩
  obtain ⟨k, hk, _⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff da.i).1 da.hi db.p db.hp) sq
  let k' : ma ⟶ mb := ObjectProperty.homMk k
  let fa := R.inIndex (a := ma) da.p da.hp
  let fb := R.inIndex (a := mb) db.p db.hp
  let m : fa ⟶ fb := ObjectProperty.homMk (CostructuredArrow.homMk k' hk.2)
  have hm : X.map k' ≫ R.inRight X T fb = R.inRight X T fa :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ T.incoming) (colimit.w (R.latchingDiagram (j := j) X) m))
  rw [R.inValue_ofFactor h X T _ da ma.property, R.inValue_ofFactor h X T _ db mb.property]
  change X.map (ObjectProperty.homMk da.i : a ⟶ ma) ≫ R.inRight X T fa =
    X.map g ≫ X.map (ObjectProperty.homMk db.i : b ⟶ mb) ≫ R.inRight X T fb
  rw [← hm, ← Category.assoc, ← Category.assoc (X.map g), ← X.map_comp, ← X.map_comp]
  have hcomp : (ObjectProperty.homMk da.i : a ⟶ ma) ≫ k' = g ≫ ObjectProperty.homMk db.i :=
    ObjectProperty.hom_ext _ hk.1
  rw [hcomp]

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem outValue_postcomp {a b : P.FullSubcategory} (f : j ⟶ a.obj) (g : a ⟶ b) :
    R.outValue h X T (f ≫ g.hom) = R.outValue h X T f ≫ X.map g := by
  let da := R.factor f
  let db := R.factor (f ≫ g.hom)
  let ma : P.FullSubcategory := ⟨da.Z, R.earlier_factor_out h a.property da⟩
  let mb : P.FullSubcategory := ⟨db.Z, R.earlier_factor_out h b.property db⟩
  let sq : CommSq db.i da.i db.p (da.p ≫ g.hom) :=
    ⟨by rw [← Category.assoc, da.fac, db.fac]⟩
  obtain ⟨k, hk, _⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff da.i).1 da.hi db.p db.hp) sq
  let k' : ma ⟶ mb := ObjectProperty.homMk k
  let fa := R.outIndex (b := ma) da.i da.hi
  let fb := R.outIndex (b := mb) db.i db.hi
  let m : fa ⟶ fb := ObjectProperty.homMk (StructuredArrow.homMk k' hk.1)
  have hm : R.outLeft X T fa ≫ X.map k' = R.outLeft X T fb := by
    change (T.outgoing ≫ limit.π _ fa) ≫ X.map k' = T.outgoing ≫ limit.π _ fb
    exact (Category.assoc _ _ _).trans
      (congrArg (T.outgoing ≫ ·) (limit.w (R.stageMatchingDiagram (j := j) X) m))
  rw [R.outValue_ofFactor h X T _ db mb.property, R.outValue_ofFactor h X T _ da ma.property]
  change R.outLeft X T fb ≫ X.map (ObjectProperty.homMk db.p : mb ⟶ b) =
    (R.outLeft X T fa ≫ X.map (ObjectProperty.homMk da.p : ma ⟶ a)) ≫ X.map g
  rw [← hm, Category.assoc, Category.assoc, ← X.map_comp, ← X.map_comp]
  have hcomp : k' ≫ (ObjectProperty.homMk db.p : mb ⟶ b) = ObjectProperty.homMk da.p ≫ g :=
    ObjectProperty.hom_ext _ hk.2
  rw [hcomp]

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem inValue_outValue {a b : P.FullSubcategory} (f : a.obj ⟶ j) (g : j ⟶ b.obj) :
    R.inValue h X T f ≫ R.outValue h X T g = X.map (ObjectProperty.homMk (f ≫ g)) := by
  let da := R.factor f
  let db := R.factor g
  let ma : P.FullSubcategory := ⟨da.Z, R.earlier_factor_in h a.property da⟩
  let mb : P.FullSubcategory := ⟨db.Z, R.earlier_factor_out h b.property db⟩
  let fa := R.inIndex (a := ma) da.p da.hp
  let gb := R.outIndex (b := mb) db.i db.hi
  rw [R.inValue_ofFactor h X T f da ma.property, R.outValue_ofFactor h X T g db mb.property]
  have hfg : R.inRight X T fa ≫ R.outLeft X T gb = R.cross X fa gb := by
    unfold inRight outLeft
    rw [Category.assoc, ← Category.assoc T.incoming, T.fac]
    exact R.latchingToMatching_fac X fa gb
  change (X.map (ObjectProperty.homMk da.i : a ⟶ ma) ≫ R.inRight X T fa) ≫
    R.outLeft X T gb ≫ X.map (ObjectProperty.homMk db.p : mb ⟶ b) = _
  rw [Category.assoc, ← Category.assoc (R.inRight X T fa), hfg]
  change X.map (ObjectProperty.homMk da.i : a ⟶ ma) ≫
    X.map (ObjectProperty.homMk (da.p ≫ db.i) : ma ⟶ mb) ≫
    X.map (ObjectProperty.homMk db.p : mb ⟶ b) = _
  rw [← X.map_comp, ← X.map_comp]
  apply congrArg (fun m ↦ X.map m)
  apply ObjectProperty.hom_ext
  change da.i ≫ (da.p ≫ db.i) ≫ db.p = f ≫ g
  simp only [Category.assoc, db.fac, da.fac_assoc]

include h in
private noncomputable def endoValue (f : j ⟶ j) : T.obj ⟶ T.obj := by
  classical
  exact if hf : f = 𝟙 j then 𝟙 _ else
    let d := R.factor f
    let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_endo h hf d⟩
    R.outValue h X T (b := m) d.i ≫ R.inValue h X T (a := m) d.p

include h in
private theorem endoValue_id : R.endoValue h X T (𝟙 j) = 𝟙 T.obj := by
  classical
  unfold endoValue
  rw [dite_eq_left rfl]

include h in
private theorem endoValue_ofFactor (f : j ⟶ j) (hf : f ≠ 𝟙 j)
    (d : R.left.MapFactorizationData R.right f) (hd : P d.Z) :
    R.endoValue h X T f =
      R.outValue h X T (b := ⟨d.Z, hd⟩) d.i ≫ R.inValue h X T (a := ⟨d.Z, hd⟩) d.p := by
  classical
  unfold endoValue
  rw [dite_eq_right hf]
  exact congrArg (fun d' : R.left.MapFactorizationData R.right f ↦
    let m : P.FullSubcategory := ⟨d'.Z, R.earlier_factor_endo h hf d'⟩
    R.outValue h X T (b := m) d'.i ≫ R.inValue h X T (a := m) d'.p)
    (R.factorization_eq (R.factor f) d)

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem outValue_inValue {a : P.FullSubcategory} (f : j ⟶ a.obj) (g : a.obj ⟶ j) :
    R.outValue h X T f ≫ R.inValue h X T g = R.endoValue h X T (f ≫ g) := by
  let df := R.factor f
  let dg := R.factor g
  let pf : P.FullSubcategory := ⟨df.Z, R.earlier_factor_out h a.property df⟩
  let pg : P.FullSubcategory := ⟨dg.Z, R.earlier_factor_in h a.property dg⟩
  let dm := R.factor (df.p ≫ dg.i)
  let pm : P.FullSubcategory := ⟨dm.Z, R.factorizationMiddle_mem P h.earlier dm pg.property⟩
  let d : R.left.MapFactorizationData R.right (f ≫ g) :=
    ⟨pm.obj, df.i ≫ dm.i, dm.p ≫ dg.p, by
      rw [Category.assoc, ← Category.assoc dm.i, dm.fac, Category.assoc df.p,
        dg.fac, ← Category.assoc, df.fac],
      R.factorizationSystem.comp_left df.hi dm.hi,
      R.factorizationSystem.comp_right dm.hp dg.hp⟩
  have hfg : f ≫ g ≠ 𝟙 j := by
    intro he
    let e : R.left.MapFactorizationData R.right (f ≫ g) :=
      ⟨j, 𝟙 j, 𝟙 j, (Category.id_comp _).trans he.symm,
        R.factorizationSystem.id_left _, R.factorizationSystem.id_right _⟩
    have hobj : d.Z = j := congrArg MorphismProperty.MapFactorizationData.Z
      (R.factorization_eq d e)
    exact h.new_not_earlier (hobj ▸ pm.property)
  rw [R.endoValue_ofFactor h X T _ hfg d pm.property]
  change R.outValue h X T f ≫ R.inValue h X T g =
    R.outValue h X T (b := pm) (df.i ≫ (ObjectProperty.homMk dm.i : pf ⟶ pm).hom) ≫
      R.inValue h X T (a := pm) ((ObjectProperty.homMk dm.p : pm ⟶ pg).hom ≫ dg.p)
  rw [R.outValue_postcomp h X T df.i (ObjectProperty.homMk dm.i : pf ⟶ pm),
    R.inValue_precomp h X T (ObjectProperty.homMk dm.p : pm ⟶ pg) dg.p]
  have hf := R.outValue_postcomp h X T df.i (ObjectProperty.homMk df.p : pf ⟶ a)
  have hg := R.inValue_precomp h X T (ObjectProperty.homMk dg.i : a ⟶ pg) dg.p
  change R.outValue h X T (df.i ≫ df.p) =
    R.outValue h X T df.i ≫ X.map (ObjectProperty.homMk df.p : pf ⟶ a) at hf
  change R.inValue h X T (dg.i ≫ dg.p) =
    X.map (ObjectProperty.homMk dg.i : a ⟶ pg) ≫ R.inValue h X T dg.p at hg
  rw [df.fac] at hf
  rw [dg.fac] at hg
  rw [hf, hg]
  simp only [Category.assoc, ← X.map_comp_assoc]
  have hm : (ObjectProperty.homMk df.p : pf ⟶ a) ≫ (ObjectProperty.homMk dg.i : a ⟶ pg) =
      (ObjectProperty.homMk dm.i : pf ⟶ pm) ≫ (ObjectProperty.homMk dm.p : pm ⟶ pg) :=
    ObjectProperty.hom_ext _ dm.fac.symm
  rw [hm]

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem inValue_endo {a : P.FullSubcategory} (f : a.obj ⟶ j) (e : j ⟶ j) :
    R.inValue h X T (f ≫ e) = R.inValue h X T f ≫ R.endoValue h X T e := by
  by_cases he : e = 𝟙 j
  · rw [he, Category.comp_id, R.endoValue_id h X T, Category.comp_id]
  · let d := R.factor e
    let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_endo h he d⟩
    rw [R.endoValue_ofFactor h X T e he d m.property, ← Category.assoc, R.inValue_outValue h X T]
    change R.inValue h X T (f ≫ e) =
      X.map (ObjectProperty.homMk (f ≫ d.i) : a ⟶ m) ≫ R.inValue h X T d.p
    rw [← R.inValue_precomp h X T]
    change R.inValue h X T (f ≫ e) = R.inValue h X T ((f ≫ d.i) ≫ d.p)
    rw [Category.assoc, d.fac]

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem endo_outValue {b : P.FullSubcategory} (e : j ⟶ j) (f : j ⟶ b.obj) :
    R.outValue h X T (e ≫ f) = R.endoValue h X T e ≫ R.outValue h X T f := by
  by_cases he : e = 𝟙 j
  · rw [he, Category.id_comp, R.endoValue_id h X T, Category.id_comp]
  · let d := R.factor e
    let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_endo h he d⟩
    rw [R.endoValue_ofFactor h X T e he d m.property, Category.assoc, R.inValue_outValue h X T]
    change R.outValue h X T (e ≫ f) =
      R.outValue h X T d.i ≫ X.map (ObjectProperty.homMk (d.p ≫ f) : m ⟶ b)
    rw [← R.outValue_postcomp h X T]
    change R.outValue h X T (e ≫ f) = R.outValue h X T (d.i ≫ d.p ≫ f)
    rw [← Category.assoc, d.fac]

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem endoValue_comp (e f : j ⟶ j) :
    R.endoValue h X T (e ≫ f) = R.endoValue h X T e ≫ R.endoValue h X T f := by
  by_cases he : e = 𝟙 j
  · rw [he, Category.id_comp, R.endoValue_id h X T, Category.id_comp]
  · let d := R.factor e
    let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_endo h he d⟩
    rw [R.endoValue_ofFactor h X T e he d m.property, Category.assoc, ← R.inValue_endo h X T]
    rw [R.outValue_inValue h X T, ← Category.assoc, d.fac]

include h in
private noncomputable def mapFromFactorization (a b : Option P.FullSubcategory) :
    (stageObject P j a ⟶ stageObject P j b) → (diagramObject X T.obj a ⟶ diagramObject X T.obj b) :=
  match a, b with
  | none, none => R.endoValue h X T
  | some _, none => R.inValue h X T
  | none, some _ => R.outValue h X T
  | some _, some _ => fun f ↦ X.map (ObjectProperty.homMk f)

set_option backward.isDefEq.respectTransparency false in
include h in
/-- The extension reconstructed from a factorization of the latching-to-matching map. -/
noncomputable def diagramOfLatchingMatchingFactorization : StageDiagram (j := j) X where
  obj := T.obj
  map {a b} := R.mapFromFactorization h X T a b
  map_id := by
    intro a
    cases a with
    | none => exact R.endoValue_id h X T
    | some a => exact X.map_id a
  map_comp := by
    intro a b c f g
    cases a <;> cases b <;> cases c
    · exact R.endoValue_comp h X T f g
    · exact R.endo_outValue h X T f g
    · exact (R.outValue_inValue h X T f g).symm
    · exact R.outValue_postcomp h X T f (ObjectProperty.homMk g)
    · exact R.inValue_endo h X T f g
    · exact (R.inValue_outValue h X T f g).symm
    · exact R.inValue_precomp h X T (ObjectProperty.homMk f) g
    · exact X.map_comp (ObjectProperty.homMk f) (ObjectProperty.homMk g)
  map_earlier _ := rfl

set_option backward.isDefEq.respectTransparency false in
omit h in
private noncomputable def diagramIncoming (F : StageDiagram (j := j) X) :
    colimit (R.latchingDiagram (j := j) X) ⟶ F.obj :=
  colimit.desc _ {
    pt := F.obj
    ι := {
      app a := F.map (a := some a.obj.left) (b := none) a.obj.hom
      naturality := by
        intro a b f
        change X.map f.hom.left ≫ F.map (a := some b.obj.left) (b := none) b.obj.hom =
          F.map (a := some a.obj.left) (b := none) a.obj.hom ≫ 𝟙 F.obj
        have h₁ := F.map_comp (a := some a.obj.left) (b := some b.obj.left) (c := none)
          f.hom.left.hom b.obj.hom
        exact (congrArg (· ≫ F.map (a := some b.obj.left) (b := none) b.obj.hom)
          (F.map_earlier f.hom.left).symm).trans (h₁.symm.trans
            ((congrArg (F.map (a := some a.obj.left) (b := none)) f.hom.w).trans
              (Category.comp_id _).symm)) } }

omit h [HasLimit (R.stageMatchingDiagram (j := j) X)] in
@[reassoc]
private theorem diagramIncoming_ι (F : StageDiagram (j := j) X)
    (a : R.LatchingIndex (P := P) (j := j)) :
    colimit.ι _ a ≫ R.diagramIncoming X F = F.map (a := some a.obj.left) (b := none) a.obj.hom :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency false in
omit h in
private noncomputable def diagramOutgoing (F : StageDiagram (j := j) X) :
    F.obj ⟶ limit (R.stageMatchingDiagram (j := j) X) :=
  limit.lift (R.stageMatchingDiagram (j := j) X) {
    pt := F.obj
    π := {
      app b := F.map (a := none) (b := some b.obj.right) b.obj.hom
      naturality := by
        intro a b f
        change 𝟙 F.obj ≫ F.map (a := none) (b := some b.obj.right) b.obj.hom =
          F.map (a := none) (b := some a.obj.right) a.obj.hom ≫ X.map f.hom.right
        rw [Category.id_comp, ← F.map_earlier, ← F.map_comp]
        exact congrArg (F.map (a := none) (b := some b.obj.right)) f.hom.w.symm } }

omit h [HasColimit (R.latchingDiagram (j := j) X)] in
@[reassoc]
private theorem diagramOutgoing_π (F : StageDiagram (j := j) X)
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    R.diagramOutgoing X F ≫ limit.π _ b = F.map (a := none) (b := some b.obj.right) b.obj.hom :=
  limit.lift_π _ _

set_option backward.isDefEq.respectTransparency false in
omit h in
/-- Extract the latching and matching maps by restricting the original functor. -/
noncomputable def latchingMatchingFactorizationOfDiagram (F : StageDiagram (j := j) X) :
    R.LatchingMatchingFactorization (j := j) X where
  obj := F.obj
  incoming := R.diagramIncoming X F
  outgoing := R.diagramOutgoing X F
  fac := by
    apply colimit.hom_ext
    intro a
    apply limit.hom_ext
    intro b
    simp only [Category.assoc, R.diagramIncoming_ι_assoc, R.diagramOutgoing_π, R.latchingToMatching_fac]
    rw [← F.map_comp]
    exact F.map_earlier (ObjectProperty.homMk (a.obj.hom ≫ b.obj.hom))

omit h in
@[simp]
theorem latchingMatchingFactorizationOfDiagram_obj (F : StageDiagram (j := j) X) :
    (R.latchingMatchingFactorizationOfDiagram X F).obj = F.obj := by rfl

omit h in
@[reassoc (attr := simp)]
theorem latchingMatchingFactorizationOfDiagram_incoming_ι (F : StageDiagram (j := j) X)
    (a : R.LatchingIndex (P := P) (j := j)) :
    colimit.ι (R.latchingDiagram (j := j) X) a ≫
      (R.latchingMatchingFactorizationOfDiagram X F).incoming ≫
        eqToHom (R.latchingMatchingFactorizationOfDiagram_obj X F) =
        F.map (a := some a.obj.left) (b := none) a.obj.hom := by
  change colimit.ι _ a ≫ R.diagramIncoming X F ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact R.diagramIncoming_ι X F a

omit h in
@[reassoc (attr := simp)]
theorem latchingMatchingFactorizationOfDiagram_outgoing_π (F : StageDiagram (j := j) X)
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    eqToHom (R.latchingMatchingFactorizationOfDiagram_obj X F).symm ≫
      (R.latchingMatchingFactorizationOfDiagram X F).outgoing ≫
        limit.π (R.stageMatchingDiagram (j := j) X) b =
        F.map (a := none) (b := some b.obj.right) b.obj.hom := by
  change 𝟙 _ ≫ R.diagramOutgoing X F ≫ limit.π _ b = _
  rw [Category.id_comp]
  exact R.diagramOutgoing_π X F b

include h in
/-- The reconstructed functor sends the literal incoming right arrows to the latching legs. -/
private theorem diagramOfLatchingMatchingFactorization_incoming
    (a : R.LatchingIndex (P := P) (j := j)) :
    (R.diagramOfLatchingMatchingFactorization h X T).map
      (a := some a.obj.left) (b := none) a.obj.hom = colimit.ι _ a ≫ T.incoming := by
  change R.inValue h X T a.obj.hom = _
  exact R.inValue_right h X T _ a.property

include h in
/-- The reconstructed functor sends the literal outgoing left arrows to the matching legs. -/
private theorem diagramOfLatchingMatchingFactorization_outgoing
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    (R.diagramOfLatchingMatchingFactorization h X T).map
      (a := none) (b := some b.obj.right) b.obj.hom = T.outgoing ≫ limit.π _ b := by
  change R.outValue h X T b.obj.hom = _
  exact R.outValue_left h X T _ b.property

include h in
/-- The new object takes exactly the specified value. -/
theorem diagramOfLatchingMatchingFactorization_obj :
    (R.diagramOfLatchingMatchingFactorization h X T).obj = T.obj := by rfl

include h in
/-- The restriction along the original incoming right arrows is the given latching cocone. -/
theorem diagramOfLatchingMatchingFactorization_latching
    (a : R.LatchingIndex (P := P) (j := j)) :
    (R.diagramOfLatchingMatchingFactorization h X T).map
        (a := some a.obj.left) (b := none) a.obj.hom ≫
      eqToHom (R.diagramOfLatchingMatchingFactorization_obj h X T) =
      colimit.ι _ a ≫ T.incoming := by
  change _ ≫ 𝟙 _ = _
  exact (Category.comp_id _).trans (R.diagramOfLatchingMatchingFactorization_incoming h X T a)

include h in
/-- The restriction along the original outgoing left arrows is the given matching cone. -/
theorem diagramOfLatchingMatchingFactorization_matching
    (b : R.StageMatchingIndex (P := P) (j := j)) :
    eqToHom (R.diagramOfLatchingMatchingFactorization_obj h X T).symm ≫
      (R.diagramOfLatchingMatchingFactorization h X T).map
        (a := none) (b := some b.obj.right) b.obj.hom =
      T.outgoing ≫ limit.π _ b := by
  change 𝟙 _ ≫ _ = _
  exact (Category.id_comp _).trans (R.diagramOfLatchingMatchingFactorization_outgoing h X T b)

include h in
private theorem read_reconstructed :
    R.latchingMatchingFactorizationOfDiagram X (R.diagramOfLatchingMatchingFactorization h X T) = T := by
  refine LatchingMatchingFactorization.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · exact colimit.hom_ext fun a ↦
      (R.diagramIncoming_ι X _ a).trans (R.diagramOfLatchingMatchingFactorization_incoming h X T a)
  · exact limit.hom_ext fun b ↦
      (R.diagramOutgoing_π X _ b).trans (R.diagramOfLatchingMatchingFactorization_outgoing h X T b)

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem reconstructed_inValue (F : StageDiagram (j := j) X)
    {a : P.FullSubcategory} (f : a.obj ⟶ j) :
    R.inValue h X (R.latchingMatchingFactorizationOfDiagram X F) f =
      F.map (a := some a) (b := none) f := by
  let d := R.factor f
  let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_in h a.property d⟩
  let t := R.inIndex (a := m) d.p d.hp
  rw [R.inValue_ofFactor h X _ f d m.property]
  change X.map (ObjectProperty.homMk d.i : a ⟶ m) ≫
    colimit.ι (R.latchingDiagram (j := j) X) t ≫ R.diagramIncoming X F = _
  rw [R.diagramIncoming_ι X F t]
  exact (congrArg (· ≫ F.map (a := some m) (b := none) d.p)
      (F.map_earlier (ObjectProperty.homMk d.i : a ⟶ m)).symm).trans
    ((F.map_comp (a := some a) (b := some m) (c := none) d.i d.p).symm.trans
      (congrArg (F.map (a := some a) (b := none)) d.fac))

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem reconstructed_outValue (F : StageDiagram (j := j) X)
    {b : P.FullSubcategory} (f : j ⟶ b.obj) :
    R.outValue h X (R.latchingMatchingFactorizationOfDiagram X F) f =
      F.map (a := none) (b := some b) f := by
  let d := R.factor f
  let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_out h b.property d⟩
  let t := R.outIndex (b := m) d.i d.hi
  rw [R.outValue_ofFactor h X _ f d m.property]
  change (R.diagramOutgoing X F ≫ limit.π (R.stageMatchingDiagram (j := j) X) t) ≫
    X.map (ObjectProperty.homMk d.p : m ⟶ b) = _
  rw [R.diagramOutgoing_π X F t]
  exact (congrArg (F.map (a := none) (b := some m) d.i ≫ ·)
      (F.map_earlier (ObjectProperty.homMk d.p : m ⟶ b)).symm).trans
    ((F.map_comp (a := none) (b := some m) (c := some b) d.i d.p).symm.trans
      (congrArg (F.map (a := none) (b := some b)) d.fac))

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem reconstructed_read (F : StageDiagram (j := j) X) :
    R.diagramOfLatchingMatchingFactorization h X (R.latchingMatchingFactorizationOfDiagram X F) = F := by
  refine StageDiagram.ext rfl (heq_of_eq ?_)
  funext a b f
  cases a <;> cases b
  · change R.endoValue h X (R.latchingMatchingFactorizationOfDiagram X F) f = F.map f
    by_cases hf : f = 𝟙 j
    · subst f
      exact (R.endoValue_id h X _).trans (F.map_id none).symm
    · let d := R.factor f
      let m : P.FullSubcategory := ⟨d.Z, R.earlier_factor_endo h hf d⟩
      rw [R.endoValue_ofFactor h X _ f hf d m.property]
      exact (congrArg₂ (· ≫ ·) (R.reconstructed_outValue h X F (b := m) d.i)
        (R.reconstructed_inValue h X F (a := m) d.p)).trans
          ((F.map_comp (a := none) (b := some m) (c := none) d.i d.p).symm.trans
            (congrArg (F.map (a := none) (b := none)) d.fac))
  · exact R.reconstructed_outValue h X F f
  · exact R.reconstructed_inValue h X F f
  · exact (F.map_earlier (ObjectProperty.homMk f)).symm

include h in
/-- Corrected HTT Corollary A.2.9.15. Extending the earlier diagram across the
actual stage is equivalent to factoring the canonical latching-to-matching
map. The two transformations read and reconstruct the original maps. -/
noncomputable def stageDiagramEquivLatchingMatching :
    StageDiagram (j := j) X ≃ R.LatchingMatchingFactorization (j := j) X where
  toFun := R.latchingMatchingFactorizationOfDiagram X
  invFun := R.diagramOfLatchingMatchingFactorization h X
  left_inv := R.reconstructed_read h X
  right_inv := R.read_reconstructed h X

include h in
/-- Corrected HTT Corollary A.2.9.15, in the ordinary functor category of the
actual stage. The source and target are strict diagram extensions and the
factorizations of the original latching-to-matching map. -/
noncomputable def stageFunctorEquivLatchingMatching :
    {F : AdjoinedStage P j ⥤ D // earlierStageInclusion P j ⋙ F = X} ≃
      R.LatchingMatchingFactorization (j := j) X :=
  (stageDiagramEquivFunctors X).symm.trans (R.stageDiagramEquivLatchingMatching h X)

end Diagrams

omit h in
/-- The actual enlarged full subcategory of the original Reedy category. -/
@[expose] def enlargedStageProperty (P : ObjectProperty J) (j : J) : ObjectProperty J :=
  fun a ↦ P a ∨ a = j

omit h in
/-- Identify the two tags with the corresponding original stage objects and original maps. -/
@[expose] def stageComparison (P : ObjectProperty J) (j : J) :
    AdjoinedStage P j ⥤ (enlargedStageProperty P j).FullSubcategory where
  obj a := ⟨stageObject P j a, by
    cases a with
    | none => exact Or.inr rfl
    | some b => exact Or.inl b.property⟩
  map f := ObjectProperty.homMk f.hom

omit h in
theorem stageComparison_bijective_obj (hj : ¬ P j) :
    Function.Bijective (stageComparison P j).obj := by
  constructor
  · intro a b e
    have e' : stageObject P j a = stageObject P j b :=
      congrArg (fun x : (enlargedStageProperty P j).FullSubcategory ↦ x.obj) e
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        change j = b.obj at e'
        exact False.elim (hj (e'.symm ▸ b.property))
    | some a =>
      cases b with
      | none =>
        change a.obj = j at e'
        exact False.elim (hj (e' ▸ a.property))
      | some b => exact congrArg Option.some (ObjectProperty.FullSubcategory.ext e')
  · intro a
    rcases a.property with hp | hj'
    · exact ⟨some ⟨a.obj, hp⟩, ObjectProperty.FullSubcategory.ext rfl⟩
    · exact ⟨none, ObjectProperty.FullSubcategory.ext hj'.symm⟩

omit h in
/-- The comparison uses the original homs in both directions. -/
def stageComparison_fullyFaithful (P : ObjectProperty J) (j : J) :
    (stageComparison P j).FullyFaithful where
  preimage f := InducedCategory.homMk f.hom

omit h in
private noncomputable def stageObjectsEquiv (hj : ¬ P j) :
    AdjoinedStage P j ≃ (enlargedStageProperty P j).FullSubcategory :=
  Equiv.ofBijective (stageComparison P j).obj (stageComparison_bijective_obj hj)

set_option backward.isDefEq.respectTransparency false in
omit h in
private noncomputable def stageComparisonInverse (hj : ¬ P j) :
    (enlargedStageProperty P j).FullSubcategory ⥤ AdjoinedStage P j := by
  let e := stageObjectsEquiv hj
  let F := stageComparison P j
  let ff := stageComparison_fullyFaithful P j
  refine {
    obj := e.symm
    map := fun {a b} f ↦ ff.preimage (eqToHom (e.apply_symm_apply a) ≫ f ≫
      eqToHom (e.apply_symm_apply b).symm)
    map_id := ?_
    map_comp := ?_ }
  · intro a
    apply ff.map_injective
    rw [ff.map_preimage, F.map_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  · intro a b c f g
    apply ff.map_injective
    rw [F.map_comp, ff.map_preimage, ff.map_preimage, ff.map_preimage]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
omit h in
private theorem stageComparisonInverse_comp (hj : ¬ P j) :
    stageComparisonInverse hj ⋙ stageComparison P j =
      𝟭 (enlargedStageProperty P j).FullSubcategory := by
  refine Functor.ext (fun a ↦ (stageObjectsEquiv hj).apply_symm_apply a) ?_
  intro a b f
  exact (stageComparison_fullyFaithful P j).map_preimage _

set_option backward.isDefEq.respectTransparency false in
omit h in
private theorem stageComparison_comp_inverse (hj : ¬ P j) :
    stageComparison P j ⋙ stageComparisonInverse hj = 𝟭 (AdjoinedStage P j) := by
  let e := stageObjectsEquiv hj
  let F := stageComparison P j
  let ff := stageComparison_fullyFaithful P j
  refine Functor.ext (fun a ↦ e.symm_apply_apply a) ?_
  intro a b f
  apply ff.map_injective
  change F.map (ff.preimage (eqToHom (e.apply_symm_apply (F.obj a)) ≫ F.map f ≫
    eqToHom (e.apply_symm_apply (F.obj b)).symm)) =
      F.map (eqToHom (e.symm_apply_apply a) ≫ f ≫ eqToHom (e.symm_apply_apply b).symm)
  rw [ff.map_preimage, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]

omit h in
/-- The tagged presentation has a strict inverse on the actual stage. -/
noncomputable def stageComparisonEquivalence (hj : ¬ P j) :
    AdjoinedStage P j ≌ (enlargedStageProperty P j).FullSubcategory :=
  CategoryTheory.Equivalence.mk (stageComparison P j) (stageComparisonInverse hj)
    (eqToIso (stageComparison_comp_inverse hj).symm) (eqToIso (stageComparisonInverse_comp hj))

omit h in
/-- The actual inclusion of the earlier full subcategory into the enlarged full subcategory. -/
@[expose] def earlierToEnlargedStage (P : ObjectProperty J) (j : J) :
    P.FullSubcategory ⥤ (enlargedStageProperty P j).FullSubcategory :=
  earlierStageInclusion P j ⋙ stageComparison P j

omit h in
private noncomputable def enlargedStageExtensionEquiv {D : Type w} [Category.{z} D]
    (hj : ¬ P j) (X : P.FullSubcategory ⥤ D) :
    {F : (enlargedStageProperty P j).FullSubcategory ⥤ D // earlierToEnlargedStage P j ⋙ F = X} ≃
      {F : AdjoinedStage P j ⥤ D // earlierStageInclusion P j ⋙ F = X} where
  toFun F := ⟨stageComparison P j ⋙ F.1, F.2⟩
  invFun F := ⟨stageComparisonInverse hj ⋙ F.1, by
    change earlierStageInclusion P j ⋙ (stageComparison P j ⋙ stageComparisonInverse hj) ⋙ F.1 = X
    rw [stageComparison_comp_inverse hj, Functor.id_comp]
    exact F.2⟩
  left_inv F := Subtype.ext (by
    change (stageComparisonInverse hj ⋙ stageComparison P j) ⋙ F.1 = F.1
    rw [stageComparisonInverse_comp hj, Functor.id_comp])
  right_inv F := Subtype.ext (by
    change (stageComparison P j ⋙ stageComparisonInverse hj) ⋙ F.1 = F.1
    rw [stageComparison_comp_inverse hj, Functor.id_comp])

include h in
/-- Corrected HTT Corollary A.2.9.15 on the original enlarged full subcategory.
The canonical correspondence classifies the strict extensions of the earlier functor by
the factorizations of the actual latching-to-matching map. -/
noncomputable def enlargedStageFunctorEquivLatchingMatching {D : Type w} [Category.{z} D]
    (X : P.FullSubcategory ⥤ D) [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)] :
    {F : (enlargedStageProperty P j).FullSubcategory ⥤ D // earlierToEnlargedStage P j ⋙ F = X} ≃
      R.LatchingMatchingFactorization (j := j) X :=
  (enlargedStageExtensionEquiv h.new_not_earlier X).trans (R.stageFunctorEquivLatchingMatching h X)

include h in
theorem enlargedStageFunctorEquivLatchingMatching_apply {D : Type w} [Category.{z} D]
    (X : P.FullSubcategory ⥤ D) [HasColimit (R.latchingDiagram (j := j) X)]
    [HasLimit (R.stageMatchingDiagram (j := j) X)]
    (F : {G : (enlargedStageProperty P j).FullSubcategory ⥤ D // earlierToEnlargedStage P j ⋙ G = X}) :
    R.enlargedStageFunctorEquivLatchingMatching h X F =
      R.latchingMatchingFactorizationOfDiagram X
        ((stageDiagramEquivFunctors X).symm ⟨stageComparison P j ⋙ F.1, F.2⟩) := by rfl

omit h in
/-- In a good filtration, the original sublevel at the new stage has exactly
the earlier objects and the unique newly adjoined object. -/
theorem enlargedStageProperty_eq_sublevel {A : Type*} [LinearOrder A] (stage : J → A)
    (β : A) (unique : ∀ x, stage x = β ↔ x = j) :
    enlargedStageProperty (fun x ↦ stage x < β) j = fun x ↦ stage x ≤ β := by
  funext x
  exact propext ((or_congr Iff.rfl (unique x).symm).trans le_iff_lt_or_eq.symm)

end ReedyCategory

end HigherToposTheory
