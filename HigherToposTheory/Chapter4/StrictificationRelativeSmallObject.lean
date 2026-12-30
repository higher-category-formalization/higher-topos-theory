module

public import HigherToposTheory.Chapter4.StrictificationFreeCellAttachment
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Small-object factorizations over a fixed strict diagram

The test family is made of free ordinary diagram maps on ambient trivial
cofibrations. Its right lifting property only needs to detect fibrancy of
cofibrant domains of weak equivalences into the chosen target values.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

namespace HigherToposTheory

noncomputable section

universe u v w

variable {I : Type u} [SmallCategory I]
  {A : Type v} [Category.{w} A] [HasColimitsOfSize.{u,u} A]

private def isColimit_flattenCofan {ι : Type u} {α : ι → Type u} {X : ι → A}
    {c : Cofan (fun i ↦ ∐ fun _ : α i ↦ X i)} (hc : IsColimit c) :
    IsColimit (Cofan.mk c.pt (fun i : Σ a, α a ↦
      Sigma.ι (fun _ : α i.1 ↦ X i.1) i.2 ≫ c.inj i.1)) := by
  refine Cofan.IsColimit.mk _
    (fun s ↦ Cofan.IsColimit.desc hc (fun i ↦ Sigma.desc (fun j ↦ s.inj ⟨i, j⟩))) ?_ ?_
  · intro s i
    simp
  · intro s m hm
    apply Cofan.IsColimit.hom_ext hc
    intro i
    apply Sigma.hom_ext
    intro j
    simpa [Category.assoc] using hm ⟨i, j⟩

private abbrev freeMap (tests : MorphismProperty A) (a : I × tests.toSet) :=
  (evaluationLeftAdjoint A a.1).map (tests.homFamily a.2)

set_option backward.isDefEq.respectTransparency false in
private def attachCells_eval (tests : MorphismProperty A) (j : I)
    {X Y : I ⥤ A} {f : X ⟶ Y}
    (c : AttachCells.{u} (freeMap (I := I) tests) f) :
    AttachCells.{u} tests.homFamily (f.app j) where
  ι := Σ k : c.ι, (c.π k).1 ⟶ j
  π k := (c.π k.1).2
  cofan₁ := Cofan.mk (c.cofan₁.pt.obj j) (fun k ↦
    Sigma.ι (fun _ : (c.π k.1).1 ⟶ j ↦ (c.π k.1).2.val.left) k.2 ≫ (c.cofan₁.inj k.1).app j)
  cofan₂ := Cofan.mk (c.cofan₂.pt.obj j) (fun k ↦
    Sigma.ι (fun _ : (c.π k.1).1 ⟶ j ↦ (c.π k.1).2.val.right) k.2 ≫ (c.cofan₂.inj k.1).app j)
  isColimit₁ := by
    let E := (evaluation I A).obj j
    have hc : IsColimit (Cofan.mk (E.obj c.cofan₁.pt) (fun k ↦ E.map (c.cofan₁.inj k))) :=
      isColimitCofanMkObjOfIsColimit E _ c.cofan₁.inj (IsColimit.ofIsoColimit c.isColimit₁
        (Cofan.ext (Iso.refl _) (fun _ ↦ by simp)))
    exact isColimit_flattenCofan hc
  isColimit₂ := by
    let E := (evaluation I A).obj j
    have hc : IsColimit (Cofan.mk (E.obj c.cofan₂.pt) (fun k ↦ E.map (c.cofan₂.inj k))) :=
      isColimitCofanMkObjOfIsColimit E _ c.cofan₂.inj (IsColimit.ofIsoColimit c.isColimit₂
        (Cofan.ext (Iso.refl _) (fun _ ↦ by simp)))
    exact isColimit_flattenCofan hc
  m := c.m.app j
  hm := by
    rintro ⟨k, r⟩
    simp only [Cofan.mk_pt, cofan_mk_inj, Category.assoc]
    rw [← NatTrans.comp_app, c.hm, NatTrans.comp_app]
    change Sigma.ι _ r ≫ Sigma.desc _ ≫ _ = _
    rw [Sigma.ι_comp_desc_assoc, Category.assoc]
  g₁ := c.g₁.app j
  g₂ := c.g₂.app j
  isPushout := c.isPushout.map ((evaluation I A).obj j)

/-- A relative small-object bound in the ambient category is enough for the
free ordinary cells. Evaluation replaces each free cell by one copy of the
ambient cell for every arrow from its indexing object to the evaluation object. -/
theorem projectiveGenerators_hasSmallObjectArgument (tests : MorphismProperty A)
    [HasSmallObjectArgument.{u} tests] :
    HasSmallObjectArgument.{u} (projectiveGenerators I tests) := by
  obtain ⟨κ, hκ, hBot, hTests⟩ := HasSmallObjectArgument.exists_cardinal (I := tests)
  let := hκ
  let := hBot
  let := hTests
  let : IsSmall.{u} tests := hTests.isSmall
  let : LocallySmall.{u} A := hTests.locallySmall
  have hFree : IsCardinalForSmallObjectArgument (projectiveGenerators I tests) κ :=
    { preservesColimit := by
        intro X X' P Q a ha f hf
        rw [projectiveGenerators_eq_ofHoms] at ha
        obtain ⟨⟨j, test⟩⟩ := ha
        let E := (evaluation I A).obj j
        have witness (g : (projectiveGenerators I tests).toSet) :
            ∃ i : I × tests.toSet, Arrow.mk ((projectiveGenerators I tests).homFamily g) =
              Arrow.mk (freeMap tests i) := by
          exact (ofHoms_iff _ _).1
            (le_of_eq (projectiveGenerators_eq_ofHoms I tests) _ g.prop)
        let i (g : (projectiveGenerators I tests).toSet) := (witness g).choose
        let e (g : (projectiveGenerators I tests).toSet) := eqToIso (witness g).choose_spec
        let he : RelativeCellComplex.{u} (fun (_ : κ.ord.ToType) ↦ tests.homFamily) (f.app j) :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape.map E
            attachCells k hk :=
              attachCells_eval tests j ((hf.attachCells k hk).reindexCellTypes _ i e) }
        let : PreservesColimit (hf.F ⋙ E) (coyoneda.obj (op test.val.left)) :=
          SmallObject.preservesColimit tests κ (tests.homFamily test) test.prop _ he
        let : PreservesColimit hf.F (E ⋙ uliftCoyoneda.{max u w}.obj (op test.val.left)) := by
          change PreservesColimit hf.F
            (E ⋙ (coyoneda.obj (op test.val.left) ⋙ uliftFunctor.{max u w, w}))
          infer_instance
        let C := coyoneda.obj (op ((evaluationLeftAdjoint A j).obj test.val.left))
        let U := uliftFunctor.{w, max u w}
        let adjIso : E ⋙ uliftCoyoneda.{max u w}.obj (op test.val.left) ≅ C ⋙ U :=
          ((evaluationAdjunctionRight A j).compUliftCoyonedaIso.{0}.app (op test.val.left)).symm
        let : PreservesColimit hf.F (C ⋙ U) := preservesColimit_of_natIso hf.F adjIso
        exact preservesColimit_of_reflects_of_preserves C U }
  exact ⟨κ, hκ, hBot, hFree⟩

/-- A common absolute presentability bound on the test domains supplies a
relative small-object bound, which then transfers to the free ordinary cells. -/
theorem projectiveGenerators_hasSmallObjectArgument_of_presentable_domains
    [LocallySmall.{u} A]
    (tests : MorphismProperty A) [IsSmall.{u} tests]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    (hDomain : ∀ ⦃X X' : A⦄ (a : X ⟶ X'), tests a → IsCardinalPresentable X κ) :
    HasSmallObjectArgument.{u} (projectiveGenerators I tests) := by
  have h : IsCardinalForSmallObjectArgument tests κ :=
    { preservesColimit := by
        intro X X' P Q a ha f hf
        let := hDomain a ha
        let := preservesColimitsOfShape_of_isCardinalPresentable X κ κ.ord.ToType
        infer_instance }
  let : HasSmallObjectArgument.{u} tests := ⟨κ, inferInstance, inferInstance, h⟩
  exact projectiveGenerators_hasSmallObjectArgument tests

variable [ModelCategory A] [HasProducts.{u} A]

/-- Factor an objectwise weak equivalence over a fixed strict diagram by
attaching free trivial cells. Only cofibrant domains of weak equivalences
into the actual target values need to pass the fibrancy test. -/
theorem exists_bifibrantFactorization_of_relativeSmallObject
    {X Y : I ⥤ A} (η : X ⟶ Y)
    (hX : ∀ j, IsCofibrant (X.obj j)) (hη : ∀ j, WeakEquivalence (η.app j))
    (tests : MorphismProperty A) (hTests : tests ≤ trivialCofibrations A)
    [HasSmallObjectArgument.{u} (projectiveGenerators I tests)]
    (detect : ∀ j {U : A} (p : U ⟶ Y.obj j),
      IsCofibrant U → WeakEquivalence p → tests.rlp p → IsFibrant U) :
    ∃ (Q : I ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = η ∧ (projectiveFibrations I A).llp i ∧
        ∀ j, trivialCofibrations A (i.app j) ∧
          IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧ WeakEquivalence (p.app j) := by
  let cells := projectiveGenerators I tests
  let d := factorizationData cells.rlp.llp cells.rlp η
  have hFib : projectiveFibrations I A ≤ cells.rlp := by
    rw [show cells.rlp = tests.rlp.functorCategory I from projectiveGenerators_rlp I tests]
    intro P Q p hp j U V a ha
    exact hasLiftingProperty_of_wfs _ _ (hTests a ha) (hp j)
  have hi : (projectiveFibrations I A).llp d.i := antitone_llp hFib _ d.hi
  have hp (j : I) : tests.rlp (d.p.app j) := by
    exact (le_of_eq (projectiveGenerators_rlp I tests) d.p d.hp) j
  refine ⟨d.Z, d.i, d.p, d.fac, hi, fun j ↦ ?_⟩
  have htc := trivialCofibrations_app_of_projectiveFibrations_llp hi j
  let := hX j
  let := ((mem_trivialCofibrations_iff _).1 htc).1
  let := ((mem_trivialCofibrations_iff _).1 htc).2
  let := hη j
  have hcof : IsCofibrant (d.Z.obj j) := isCofibrant_of_cofibration (d.i.app j)
  have hw : WeakEquivalence (d.p.app j) :=
    weakEquivalence_of_precomp_of_fac (NatTrans.congr_app d.fac j)
  exact ⟨htc, hcof, detect j (d.p.app j) hcof hw (hp j), hw⟩

end

end HigherToposTheory
