module

public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import Mathlib.CategoryTheory.Filtered.Final
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.FilteredContractible

/-!
# Colimits over directed covers of posets

In the proof of HTT Proposition 5.4.2.9 (April 2017, printed p. 426,
[PDF p. 444](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444)), an increasing cover
of a filtered poset by smaller subposets gives a diagram of stage colimits. We construct the
indexing poset of pairs and prove cofinality of its projection. For an ordinary target category,
Mathlib's colimit comparison for a Grothendieck construction gives the iterated colimit, with
its legs induced by the stage inclusions. The accessibility and ∞-categorical colimit
assertions of the proposition are separate.
-/

@[expose] public section

open CategoryTheory Limits

namespace HigherToposTheory.DirectedPosetCover

universe u v w

variable {J A : Type u} [PartialOrder J] [PartialOrder A] (U : J →o Set A)

/-- The indexing poset of pairs `(j, a)` with `a ∈ U j`, ordered componentwise. -/
abbrev Total := {x : J × A // x.2 ∈ U x.1}

/-- Projection of the total poset to the poset of stages. -/
def stageProjection : Total U ⥤ J :=
  Monotone.functor fun _ _ h => h.1

/-- Projection of the total poset to the covered poset. -/
def projection : Total U ⥤ A :=
  Monotone.functor fun _ _ h => h.2

/-- Inclusion of one stage into the total poset. -/
def intoTotal (j : J) : ↥(U j) ⥤ Total U :=
  Monotone.functor (f := fun a => ⟨(j, a.1), a.2⟩)
    fun _ _ h => ⟨le_rfl, h⟩

/-- The literal inclusion of a stage into the covered poset. -/
@[implicit_reducible]
def inclusion (j : J) : ↥(U j) ⥤ A :=
  Monotone.functor (f := Subtype.val) fun _ _ h => h

/-- The literal inclusion from an earlier stage into a later one. -/
def transition {i j : J} (f : i ⟶ j) : ↥(U i) ⥤ ↥(U j) :=
  Monotone.functor (f := fun a => ⟨a.1, U.monotone f.le a.2⟩) fun _ _ h => h

@[simp]
theorem intoTotal_projection (j : J) :
    intoTotal U j ⋙ projection U = inclusion U j :=
  rfl

@[simp]
theorem transition_inclusion {i j : J} (f : i ⟶ j) :
    transition U f ⋙ inclusion U j = inclusion U i :=
  rfl

/-- The strict fiber of the stage projection is the corresponding subposet of `A`. -/
def stageFiberIso (j : J) : ↥(U j) ≃o {x : Total U // (stageProjection U).obj x = j} where
  toFun a := ⟨⟨(j, a.1), a.2⟩, rfl⟩
  invFun x := ⟨x.1.1.2, by
    have hx : x.1.1.1 = j := x.2
    exact Eq.mp (congrArg (fun i => x.1.1.2 ∈ U i) hx) x.1.2⟩
  left_inv a := rfl
  right_inv x := by
    obtain ⟨⟨⟨i, a⟩, ha⟩, hi⟩ := x
    change i = j at hi
    subst i
    rfl
  map_rel_iff' := by
    intro a b
    change j ≤ j ∧ a.1 ≤ b.1 ↔ a.1 ≤ b.1
    simp

/-- Forgetting the stage from the strict fiber gives the literal inclusion into `A`. -/
theorem stageFiberIso_projection (j : J) :
    (stageFiberIso U j).monotone.functor ⋙
      Monotone.functor (f := Subtype.val) (fun _ _ h => h) ⋙ projection U = inclusion U j :=
  rfl

section Cofinality

variable (hcover : ∀ a : A, ∃ j : J, a ∈ U j) [IsDirectedOrder J] [IsDirectedOrder A]

include hcover in
private theorem total_directed : IsDirectedOrder (Total U) :=
  ⟨fun x y => by
    obtain ⟨b, hxb, hyb⟩ := exists_ge_ge x.1.2 y.1.2
    obtain ⟨k, hb⟩ := hcover b
    obtain ⟨l, hxl, hyl⟩ := exists_ge_ge x.1.1 y.1.1
    obtain ⟨m, hlm, hkm⟩ := exists_ge_ge l k
    exact ⟨⟨(m, b), U.monotone hkm hb⟩, ⟨hxl.trans hlm, hxb⟩, ⟨hyl.trans hlm, hyb⟩⟩⟩

include hcover in
/-- The comma category of arrows from any object of `A` to the projection is filtered. -/
theorem isFiltered_structuredArrow (a : A) :
    CategoryTheory.IsFiltered (StructuredArrow a (projection U)) := by
  let := total_directed U hcover
  apply isFiltered_structuredArrow_of_isFiltered_of_exists
  · obtain ⟨j, hj⟩ := hcover a
    exact ⟨⟨(j, a), hj⟩, ⟨𝟙 a⟩⟩
  · intro x f g
    exact ⟨x, 𝟙 x, Subsingleton.elim _ _⟩

include hcover in
/-- The ordinary projection functor is final. -/
theorem projection_final : (projection U).Final := by
  let := isFiltered_structuredArrow U hcover
  exact Functor.final_of_isFiltered_structuredArrow _

private abbrev Above (a : A) := {x : Total U // a ≤ (projection U).obj x}

private def aboveEquivalence (a : A) : Above U a ≌ StructuredArrow a (projection U) where
  functor :=
    { obj := fun x => StructuredArrow.mk (homOfLE x.2)
      map := fun f => StructuredArrow.homMk (homOfLE f.le) (Subsingleton.elim _ _) }
  inverse :=
    { obj := fun x => ⟨x.right, x.hom.le⟩
      map := fun f => homOfLE f.right.le }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun x => (StructuredArrow.eta x).symm)
    fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

include hcover in
/-- The nerve map of the actual projection of the directed cover is cofinal. -/
theorem isCofinal_nerveMap_projection : IsCofinal (nerveMap (projection U)) := by
  apply (isCofinal_nerveMap_iff (projection U)).2
  intro a
  let := total_directed U hcover
  let : IsDirectedOrder (Above U a) :=
    ⟨fun x y => by
      obtain ⟨z, hx, hy⟩ := exists_ge_ge x.1 y.1
      exact ⟨⟨z, x.2.trans hx.2⟩, hx, hy⟩⟩
  let : Nonempty (Above U a) := by
    obtain ⟨j, hj⟩ := hcover a
    exact ⟨⟨⟨(j, a), hj⟩, le_rfl⟩⟩
  have h : HigherToposTheory.IsFiltered (nerve (Above U a)) :=
    (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS =>
      let : Finite ↥S := (hasCardinalLT_aleph0_iff _).1 hS
      S.toFinite.bddAbove
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (aboveEquivalence U a).functor)).1
  exact h.isWeaklyContractible

end Cofinality

section Colimits

/-- The diagram of ordinary categories and literal stage inclusions. -/
abbrev stages : J ⥤ Cat.{u, u} where
  obj j := Cat.of ↥(U j)
  map f := (transition U f).toCatHom

/-- The componentwise total poset is the Grothendieck construction of the stages. -/
def grothendieckEquivalence : Grothendieck (stages U) ≌ Total U := by
  have hom_eq {x y : Grothendieck (stages U)} (f g : x ⟶ y) : f = g := by
    apply Grothendieck.ext _ _ (Subsingleton.elim _ _)
    change (_ : (_ : U y.base) ⟶ _) = _
    apply Subsingleton.elim
  exact {
    functor :=
      { obj := fun x => ⟨(x.base, x.fiber.1), x.fiber.2⟩
        map := fun {_ y} f => homOfLE ⟨f.base.le, leOfHom (X := ↥(U y.base)) f.fiber⟩ }
    inverse :=
      { obj := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        map := fun {_ y} f => ⟨homOfLE f.le.1, homOfLE (X := ↥(U y.1.1)) f.le.2⟩
        map_id _ := hom_eq _ _
        map_comp _ _ := hom_eq _ _ }
    unitIso := NatIso.ofComponents (fun x => eqToIso (by cases x; rfl)) fun _ => hom_eq _ _
    counitIso := Iso.refl _
    functor_unitIso_comp _ := Subsingleton.elim _ _ }

variable {C : Type v} [Category.{w} C] (P : A ⥤ C)

/-- The projection to `A` in the Grothendieck presentation of the total poset. -/
abbrev grothendieckProjection : Grothendieck (stages U) ⥤ A :=
  (grothendieckEquivalence U).functor ⋙ projection U

variable [∀ j : J, HasColimit (inclusion U j ⋙ P)]

/-- Restriction along a stage transition has the same colimit as its source stage. -/
theorem hasColimit_transition_restriction :
    ∀ {i j : J} (f : i ⟶ j),
      HasColimit (((stages U).map f).toFunctor ⋙ Grothendieck.ι (stages U) j ⋙
        grothendieckProjection U ⋙ P) := by
  intro i j f
  change HasColimit (inclusion U i ⋙ P)
  infer_instance

private theorem hasColimit_grothendieckStage (j : J) :
    HasColimit (Grothendieck.ι (stages U) j ⋙ grothendieckProjection U ⋙ P) := by
  change HasColimit (inclusion U j ⋙ P)
  infer_instance

/-- The stage colimits with the maps induced by the inclusions. -/
noncomputable abbrev stageColimitDiagram : J ⥤ C := by
  letI := fun {i j : J} (f : i ⟶ j) => hasColimit_transition_restriction U P f
  exact { fiberwiseColimit (grothendieckProjection U ⋙ P) with
    obj := fun j => colimit (inclusion U j ⋙ P) }

/-- The object at a stage is the colimit of the original diagram on that subposet. -/
theorem stageColimitDiagram_obj (j : J) :
    (stageColimitDiagram U P).obj j = colimit (inclusion U j ⋙ P) :=
  rfl

/-- The transition agrees with the corresponding inclusion on the cocone's legs. -/
@[reassoc]
theorem ι_stageColimitDiagram_map {i j : J} (f : i ⟶ j) (a : U i) :
    colimit.ι (inclusion U i ⋙ P) a ≫ (stageColimitDiagram U P).map f =
      colimit.ι (inclusion U j ⋙ P) ((transition U f).obj a) := by
  let := fun {i j : J} (f : i ⟶ j) => hasColimit_transition_restriction U P f
  let := hasColimit_grothendieckStage U P i
  let := hasColimit_grothendieckStage U P j
  change colimit.ι (Grothendieck.ι (stages U) i ⋙ grothendieckProjection U ⋙ P) a ≫
    (fiberwiseColimit (grothendieckProjection U ⋙ P)).map f = _
  rw [fiberwiseColimit_map]
  erw [ι_colimMap_assoc]
  change (P.map (𝟙 a.1) ≫ 𝟙 (P.obj a.1)) ≫ _ ≫ _ = _
  have happ : P.map (𝟙 a.1) ≫ 𝟙 (P.obj a.1) = 𝟙 (P.obj a.1) := by simp
  erw [happ, Category.id_comp, colimit.ι_pre]
  rfl

variable (hcover : ∀ a : A, ∃ j : J, a ∈ U j) [IsDirectedOrder J] [IsDirectedOrder A]

include hcover in
/-- The projection from the Grothendieck presentation is final. -/
theorem grothendieckProjection_final : (grothendieckProjection U).Final := by
  let := projection_final U hcover
  infer_instance

include hcover in
/-- The stage diagram has a colimit when the original diagram has one. -/
theorem hasColimit_stageColimitDiagram [HasColimit P] :
    HasColimit (stageColimitDiagram U P) := by
  let := grothendieckProjection_final U hcover
  let := fun {i j : J} (f : i ⟶ j) => hasColimit_transition_restriction U P f
  exact hasColimit_fiberwiseColimit (grothendieckProjection U ⋙ P)

include hcover in
/-- If the stage diagram has a colimit, so does the original diagram. -/
theorem hasColimit_of_stageColimitDiagram [HasColimit (stageColimitDiagram U P)] :
    HasColimit P := by
  let := grothendieckProjection_final U hcover
  let := fun {i j : J} (f : i ⟶ j) => hasColimit_transition_restriction U P f
  let : HasColimit (fiberwiseColimit (grothendieckProjection U ⋙ P)) :=
    ‹HasColimit (stageColimitDiagram U P)›
  let := hasColimit_of_hasColimit_fiberwiseColimit_of_hasColimit (grothendieckProjection U ⋙ P)
  exact Functor.Final.hasColimit_of_comp (grothendieckProjection U) (G := P)

variable [HasColimit P] [HasColimit (stageColimitDiagram U P)]

/-- The iterated colimit over the stages identifies canonically with the original colimit. -/
noncomputable def colimitStageIso : colimit (stageColimitDiagram U P) ≅ colimit P := by
  let := grothendieckProjection_final U hcover
  letI := fun {i j : J} (f : i ⟶ j) => hasColimit_transition_restriction U P f
  letI : HasColimit (fiberwiseColimit (grothendieckProjection U ⋙ P)) :=
    ‹HasColimit (stageColimitDiagram U P)›
  exact colimitFiberwiseColimitIso (grothendieckProjection U ⋙ P) ≪≫
    Functor.Final.colimitIso (grothendieckProjection U) P

/-- The comparison takes each iterated leg to the corresponding original leg. -/
@[reassoc]
theorem ι_colimitStageIso_hom (j : J) (a : U j) :
    colimit.ι (inclusion U j ⋙ P) a ≫ colimit.ι (stageColimitDiagram U P) j ≫
      (colimitStageIso U P hcover).hom = colimit.ι P a.1 := by
  let := grothendieckProjection_final U hcover
  let := fun {i j : J} (f : i ⟶ j) => hasColimit_transition_restriction U P f
  let := hasColimit_grothendieckStage U P j
  let : HasColimit (fiberwiseColimit (grothendieckProjection U ⋙ P)) :=
    ‹HasColimit (stageColimitDiagram U P)›
  change colimit.ι (Grothendieck.ι (stages U) j ⋙ grothendieckProjection U ⋙ P) a ≫
      colimit.ι (fiberwiseColimit (grothendieckProjection U ⋙ P)) j ≫
        (colimitFiberwiseColimitIso (grothendieckProjection U ⋙ P)).hom ≫
          (Functor.Final.colimitIso (grothendieckProjection U) P).hom = _
  rw [ι_colimitFiberwiseColimitIso_hom_assoc]
  exact Functor.Final.ι_colimitIso_hom (grothendieckProjection U) P ⟨j, a⟩

/-- The inverse comparison takes any original leg to its factorization through a stage. -/
@[reassoc]
theorem ι_colimitStageIso_inv (j : J) (a : U j) :
    colimit.ι P a.1 ≫ (colimitStageIso U P hcover).inv =
      colimit.ι (inclusion U j ⋙ P) a ≫ colimit.ι (stageColimitDiagram U P) j := by
  apply (Iso.comp_inv_eq _).2
  exact (Category.assoc _ _ _).trans (ι_colimitStageIso_hom U P hcover j a) |>.symm

end Colimits

end HigherToposTheory.DirectedPosetCover
