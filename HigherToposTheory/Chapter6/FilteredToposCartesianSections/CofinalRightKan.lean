module

public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
public import HigherToposTheory.Chapter6.FilteredToposEvaluation

import HigherToposTheory.Chapter1.NerveJoin
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimitOverCone
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CartesianSectionColimits
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.RelativeColimitOverCone
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter6.FilteredToposEvaluation

/-!
# Cofinal right Kan extension localizations (HTT Proposition 6.3.3.3, Steps (a)–(b))

This submodule establishes the cofinal-subset right Kan extension machinery for
[HTT Proposition 6.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)
(April 9, 2017, printed p. 605):

- `IsCofinalSubset`, `subsetObjectProperty`, `UpperIn`, `pointwiseRightKanObjects`:
  for a partially ordered set `A`, a subset `B ⊆ A`, and a topos fibration `p : X ⟶ nerve A`,
  the full subcategory of `sectionSpace p (𝟙 (nerve A))` spanned by sections that are pointwise
  `p`-right Kan extensions of their restrictions to `B`.
- **Step (b)** (`cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan`):
  when `A` is directed and `p` is a Cartesian fibration, a section of `p` is Cartesian if and only
  if it is a pointwise `p`-right Kan extension of its restriction to `B` for every cofinal subset
  `B ⊆ A` (by HTT Proposition 4.3.1.12 and cofinality of principal upper sets).
- **Step (a), existence and left exactness**
  (`exists_leftExactLocalization_cofinalRightKan`,
  `pointwiseRightKanObjects_isClosedUnderIsomorphisms`):
  for a `u`-small poset `A`, any subset `B ⊆ A`, and a topos fibration `p : X ⟶ nerve A`,
  restriction along `B ↪ A` admits a strict right adjoint section `R_B` whose essential image is
  `pointwiseRightKanObjects p B`, inducing a replete left exact localization `L_B` of
  `sectionSpace p (𝟙 (nerve A))` onto `pointwiseRightKanObjects p B`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
    sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction
    cocartesianFibrations_iff_op_cartesianFibrations
    nerveJoinIso nerveJoinIso_inl nerveJoinIso_inr)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FilteredToposCartesianSections

noncomputable section

/-! ### Cofinal subsets and outgoing comma simplicial sets -/

/-- A subset `B` of a partially ordered set `A` is cofinal if every element of `A` lies below some
element of `B`. -/
@[expose] def IsCofinalSubset {A : Type (u + 1)} [PartialOrder A] (B : Set A) : Prop :=
  ∀ α : A, ∃ β ∈ B, α ≤ β

/-- The full-subcategory vertex predicate on `nerve A` picking out elements of a subset `B ⊆ A`. -/
@[expose] def subsetObjectProperty {A : Type (u + 1)} [PartialOrder A] (B : Set A) :
    ObjectProperty (nerve A).HomotopyCategory :=
  fun x ↦ (HomotopyCategory.objEquiv x).obj 0 ∈ B

/-- Elements of `B` lying above `α` in a partially ordered set `A`. -/
abbrev UpperIn {A : Type (u + 1)} [PartialOrder A] (B : Set A) (α : A) : Type (u + 1) :=
  { β : A // β ∈ B ∧ α ≤ β }

/-- The vertex predicate on `sectionSpace p (𝟙 (nerve A))` picking out sections that are pointwise
`p`-right Kan extensions of their restrictions to `B ⊆ A`. -/
@[expose] def pointwiseRightKanObjects {A : Type (u + 1)} [PartialOrder A]
    {X : SSet.{u + 1}} (p : X ⟶ nerve A) (B : Set A) :
    ObjectProperty (sectionSpace p (𝟙 (nerve A))).HomotopyCategory :=
  fun x ↦
    let s := (strictSectionVertexEquiv p (𝟙 (nerve A)) (HomotopyCategory.objEquiv x)).val
    IsPointwiseRelativeRightKanExtension (subsetObjectProperty B)
      ((fullSubcategory (nerve A) (subsetObjectProperty B)).ι ≫ s) p (𝟙 (nerve A)) s

@[simp]
theorem subsetObjectProperty_nerveVertex {A : Type (u + 1)} [PartialOrder A]
    (B : Set A) (α : A) :
    subsetObjectProperty B (HomotopyCategory.mk (nerveVertex α)) ↔ α ∈ B :=
  Iff.rfl

@[simp]
theorem pointwiseRightKanObjects_mk {A : Type (u + 1)} [PartialOrder A]
    {X : SSet.{u + 1}} (p : X ⟶ nerve A) (B : Set A)
    (x : (sectionSpace p (𝟙 (nerve A))) _⦋0⦌) :
    pointwiseRightKanObjects p B (HomotopyCategory.mk x) ↔
      IsPointwiseRelativeRightKanExtension (subsetObjectProperty B)
        ((fullSubcategory (nerve A) (subsetObjectProperty B)).ι ≫
          (strictSectionVertexEquiv p (𝟙 (nerve A)) x).val)
        p (𝟙 (nerve A)) (strictSectionVertexEquiv p (𝟙 (nerve A)) x).val :=
  Iff.rfl

/-- Two simplicial maps into the nerve of a partially ordered set agree if they agree on vertices. -/
private theorem hom_nerve_poset_ext {A : Type (u + 1)} [PartialOrder A] {K : SSet.{u + 1}}
    {f g : K ⟶ nerve A}
    (h : ∀ v : K _⦋0⦌, (f.app (op ⦋0⦌) v).obj 0 = (g.app (op ⦋0⦌) v).obj 0) :
    f = g := by
  ext d x i
  have hnf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) x
  have hng := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) x
  have hv := h (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  exact (congrArg (fun z : ComposableArrows A 0 ↦ z.obj 0) hnf).symm.trans
    (hv.trans (congrArg (fun z : ComposableArrows A 0 ↦ z.obj 0) hng))

/-- A singleton subposet `{ x : A // x = α }` in `Type (u + 1)` carrying `Category.{0, u + 1}`. -/
private abbrev SingletonPoset {A : Type (u + 1)} (α : A) : Type (u + 1) :=
  { x : A // x = α }

/-- The canonical isomorphism `Δ[0] ≅ nerve (SingletonPoset α)`. -/
private def stdSimplexZeroIsoNerveSingleton {A : Type (u + 1)} [PartialOrder A] (α : A) :
    (Δ[0] : SSet.{u + 1}) ≅ nerve (SingletonPoset α) where
  hom := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ⟨α, rfl⟩)
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    ext d x i
    let y : (nerve (SingletonPoset α)).obj d :=
      (stdSimplex.isTerminalObj₀.from (nerve (SingletonPoset α)) ≫
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (⟨α, rfl⟩ : SingletonPoset α))).app d x
    exact (y.obj i).property.trans (x.obj i).property.symm

private def singletonPosetFunctor {A : Type (u + 1)} [PartialOrder A] (α : A) :
    SingletonPoset α ⥤ A where
  obj _ := α
  map _ := homOfLE le_rfl

private def upperInJoinFunctor {A : Type (u + 1)} [PartialOrder A] (B : Set A) (α : A) :
    Join (SingletonPoset α) (UpperIn B α) ⥤ A :=
  Join.mkFunctor (singletonPosetFunctor α)
    (show Monotone (fun β : UpperIn B α ↦ β.val) from fun _ _ h ↦ h).functor
    { app p := homOfLE p.2.property.2
      naturality _ _ _ := Subsingleton.elim _ _ }

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{u + 1}} {m n : SimplexCategory}
    (φ : m ⟶ n) (f : stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map φ ≫ f) = X.map φ.op (SSet.yonedaEquiv f) := by
  have hnat := ConcreteCategory.congr_hom (f.naturality φ.op) (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))
  exact hnat

set_option backward.isDefEq.respectTransparency false in
/-- The outgoing comma simplicial set `rightCommaLink (subsetObjectProperty B) (nerveVertex α)` is
canonically isomorphic to `nerve (UpperIn B α)`. -/
def rightCommaLinkIso {A : Type (u + 1)} [PartialOrder A] (B : Set A) (α : A) :
    rightCommaLink (subsetObjectProperty B) (nerveVertex α) ≅ nerve (UpperIn B α) := by
  let P := subsetObjectProperty B
  let a0 : (Δ[0] : SSet.{u + 1}) ⟶ nerve A := SSet.yonedaEquiv.symm (nerveVertex α)
  let eJ : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (UpperIn B α)) ≅
      nerve (Join (SingletonPoset α) (UpperIn B α)) :=
    simplicialJoinBifunctor.mapIso
      ((stdSimplexZeroIsoNerveSingleton α).prod (Iso.refl (nerve (UpperIn B α)))) ≪≫
      (nerveJoinIso.{u + 1, u + 1} (SingletonPoset α) (UpperIn B α)).symm
  let coneMap : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (UpperIn B α)) ⟶ nerve A :=
    eJ.hom ≫ nerveMap (upperInJoinFunctor B α)
  have hConeInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (UpperIn B α)) ≫ coneMap = a0 := by
    have hJoinInl : simplicialJoinInl (nerve (SingletonPoset α)) (nerve (UpperIn B α)) ≫
        (nerveJoinIso.{u + 1, u + 1} (SingletonPoset α) (UpperIn B α)).inv =
        nerveMap (Join.inclLeft (SingletonPoset α) (UpperIn B α)) :=
      nerveJoinIso_inl (SingletonPoset α) (UpperIn B α)
    have hMap : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (UpperIn B α)) ≫ coneMap =
        (stdSimplexZeroIsoNerveSingleton α).hom ≫ nerveMap (singletonPosetFunctor α) := by
      dsimp only [coneMap, eJ]
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc, Functor.mapIso_hom,
        Iso.prod_hom, Iso.refl_hom, simplicialJoinInl_naturality, Category.assoc, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), hJoinInl]
      rfl
    rw [hMap]
    refine hom_nerve_poset_ext fun v ↦ ?_
    have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
    subst hv
    rfl
  let inclU : nerve (UpperIn B α) ⟶ (fullSubcategory (nerve A) P : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap (show Monotone (fun β : UpperIn B α ↦ β.val) from fun _ _ h ↦ h).functor)
      (range_le_fullSubcategory_of_vertices P _ fun v ↦ (v.obj 0).property.1)
  have hConeInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (UpperIn B α)) ≫ coneMap =
      inclU ≫ (fullSubcategory (nerve A) P).ι := by
    have hJoinInr : simplicialJoinInr (nerve (SingletonPoset α)) (nerve (UpperIn B α)) ≫
        (nerveJoinIso.{u + 1, u + 1} (SingletonPoset α) (UpperIn B α)).inv =
        nerveMap (Join.inclRight (SingletonPoset α) (UpperIn B α)) :=
      nerveJoinIso_inr (SingletonPoset α) (UpperIn B α)
    rw [Subcomplex.lift_ι]
    dsimp only [coneMap, eJ]
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc, Functor.mapIso_hom,
      Iso.prod_hom, Iso.refl_hom, simplicialJoinInr_naturality, Category.id_comp, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), hJoinInr]
    ext d x i
    rfl
  let fromNerve : nerve (UpperIn B α) ⟶ rightCommaLink P (nerveVertex α) :=
    pullback.lift
      ((simplicialUndercategoryHomEquiv a0 (nerve (UpperIn B α))).symm ⟨coneMap, hConeInl⟩)
      inclU
      (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        exact hConeInr)
  -- Build the inverse `toNerve : rightCommaLink P (nerveVertex α) ⟶ nerve (UpperIn B α)`.
  have hMem : ∀ (d : SimplexCategoryᵒᵖ) (z : (rightCommaLink P (nerveVertex α)).obj d)
      (i : Fin (d.unop.len + 1)),
      let x := ((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
        (fullSubcategory (nerve A) P).ι).app d z).obj i
      x ∈ B ∧ α ≤ x := by
    rintro ⟨d⟩ z i
    induction d using SimplexCategory.rec with
    | _ n =>
      have hB : ((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
          (fullSubcategory (nerve A) P).ι).app (op ⦋n⦌) z).obj i ∈ B := by
        have hz := (mem_fullSubcategory_obj P _).1
          ((coLinkProjection (fullSubcategory (nerve A) P).ι a0).app (op ⦋n⦌) z).property
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
        exact hz
      have hLE : α ≤ ((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
          (fullSubcategory (nerve A) P).ι).app (op ⦋n⦌) z).obj i := by
        let gz : (Δ[n] : SSet.{u + 1}) ⟶ rightCommaLink P (nerveVertex α) :=
          SSet.yonedaEquiv.symm z
        let f : simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[n] : SSet.{u + 1}) ⟶ nerve A :=
          (simplicialUndercategoryHomEquiv a0 _ (gz ≫ pullback.fst _ _)).val
        let σ : (nerve A) _⦋0 + n + 1⦌ :=
          SSet.yonedaEquiv ((simplicialJoinStdIso 0 n).inv ≫ f)
        have h0 : σ.obj 0 = α := by
          have hinl := (simplicialUndercategoryHomEquiv a0 _ (gz ≫ pullback.fst _ _)).property
          have hStd := HigherToposTheory.simplicialJoinStdIso_inl.{u + 1} 0 n
          have hc : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ 0) =
              simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[n] : SSet.{u + 1}) ≫
                (simplicialJoinStdIso 0 n).hom := by
            rw [hStd]
            congr 1
            ext k
            fin_cases k
            change (0 : ℕ) = ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).toOrderHom 0).val
            rw [AugmentedSimplexCategory.inl'_eval]
            rfl
          have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ 0) ≫
              (simplicialJoinStdIso 0 n).inv ≫ f = a0 := by
            rw [hc, Category.assoc, Iso.hom_inv_id_assoc, hinl]
          have hApp := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ nerve A ↦ (SSet.yonedaEquiv g).obj 0) hEq
          rw [yonedaEquiv_stdSimplex_map_comp] at hApp
          change σ.obj 0 = (SSet.yonedaEquiv a0).obj 0 at hApp
          exact hApp.trans (by dsimp only [a0]; rw [Equiv.apply_symm_apply]; rfl)
        let idx : Fin (0 + n + 1 + 1) := ⟨i.val + 1, by dsimp at *; omega⟩
        have hSucc : σ.obj idx = ((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
            (fullSubcategory (nerve A) P).ι).app (op ⦋n⦌) z).obj i := by
          have hinr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[n] : SSet.{u + 1}) ≫ f =
              gz ≫ coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
                (fullSubcategory (nerve A) P).ι := by
            dsimp only [f]
            rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition]
          have hStd := HigherToposTheory.simplicialJoinStdIso_inr.{u + 1} 0 n
          have hc : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ idx) =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[n] : SSet.{u + 1}) ≫
                  (simplicialJoinStdIso 0 n).hom := by
            rw [hStd, ← stdSimplex.map_comp]
            congr 1
            ext k
            fin_cases k
            change idx.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).toOrderHom i).val
            rw [AugmentedSimplexCategory.inr'_eval]
            dsimp [idx]
            omega
          have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ idx) ≫
              (simplicialJoinStdIso 0 n).inv ≫ f =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
                gz ≫ coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
                  (fullSubcategory (nerve A) P).ι := by
            rw [hc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hinr]
          have hApp := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ nerve A ↦ (SSet.yonedaEquiv g).obj 0) hEq
          have hLhs : (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ idx) ≫
              (simplicialJoinStdIso 0 n).inv ≫ f)).obj 0 = σ.obj idx := by
            rw [yonedaEquiv_stdSimplex_map_comp]; rfl
          have hRhs : (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
              gz ≫ coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
                (fullSubcategory (nerve A) P).ι)).obj 0 =
              ((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
                (fullSubcategory (nerve A) P).ι).app (op ⦋n⦌) z).obj i := by
            rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_comp]
            dsimp only [gz]
            rw [Equiv.apply_symm_apply]
            rfl
          rw [hLhs, hRhs] at hApp
          exact hApp
        rw [← h0, ← hSucc]
        exact (σ.map (homOfLE (Fin.zero_le idx))).le
      exact ⟨hB, hLE⟩
  let toNerve : rightCommaLink P (nerveVertex α) ⟶ nerve (UpperIn B α) :=
    { app d := TypeCat.ofHom fun z ↦
        { obj i := ⟨((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
              (fullSubcategory (nerve A) P).ι).app d z).obj i, hMem d z i⟩
          map {i j} f := homOfLE (((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
              (fullSubcategory (nerve A) P).ι).app d z).map f).le
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality d₁ d₂ f := by
        ext z i
        exact congrArg (fun w : ComposableArrows A _ ↦ w.obj i)
          (ConcreteCategory.congr_hom
            ((coLinkProjection (fullSubcategory (nerve A) P).ι a0 ≫
              (fullSubcategory (nerve A) P).ι).naturality f) z) }
  refine
    { hom := toNerve
      inv := fromNerve
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv a0 _).injective
      apply Subtype.ext
      refine hom_nerve_poset_ext fun v ↦ ?_
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1})
          (rightCommaLink P (nerveVertex α)) v with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hl1 := (simplicialUndercategoryHomEquiv a0 _
          ((toNerve ≫ fromNerve) ≫
            pullback.fst (simplicialUndercategoryProjection a0) (fullSubcategory (nerve A) P).ι)).property
        have hl2 := (simplicialUndercategoryHomEquiv a0 _
          (𝟙 (rightCommaLink P (nerveVertex α)) ≫
            pullback.fst (simplicialUndercategoryProjection a0) (fullSubcategory (nerve A) P).ι)).property
        exact congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ nerve A ↦ (g.app (op ⦋0⦌) u).obj 0)
          (hl1.trans hl2.symm)
      · have hr1 := simplicialUndercategoryProjection_homEquiv a0
          ((toNerve ≫ fromNerve) ≫
            pullback.fst (simplicialUndercategoryProjection a0) (fullSubcategory (nerve A) P).ι)
        have hr2 := simplicialUndercategoryProjection_homEquiv a0
          (𝟙 (rightCommaLink P (nerveVertex α)) ≫
            pullback.fst (simplicialUndercategoryProjection a0) (fullSubcategory (nerve A) P).ι)
        rw [Category.assoc, pullback.condition] at hr1 hr2
        have hr3 : ((toNerve ≫ fromNerve) ≫
              pullback.snd (simplicialUndercategoryProjection a0) (fullSubcategory (nerve A) P).ι) ≫
              (fullSubcategory (nerve A) P).ι =
            (𝟙 (rightCommaLink P (nerveVertex α)) ≫
              pullback.snd (simplicialUndercategoryProjection a0) (fullSubcategory (nerve A) P).ι) ≫
              (fullSubcategory (nerve A) P).ι := by
          rw [Category.assoc, Category.assoc, ← Category.assoc fromNerve, pullback.lift_snd,
            Subcomplex.lift_ι, Category.id_comp]
          ext d z i
          rfl
        exact congrArg (fun g : rightCommaLink P (nerveVertex α) ⟶ nerve A ↦
          (g.app (op ⦋0⦌) u).obj 0) (hr1.symm.trans (hr3.trans hr2))
    · apply (cancel_mono (fullSubcategory (nerve A) P).ι).1
      rw [Category.assoc, Category.assoc, ← Category.assoc fromNerve, pullback.lift_snd,
        Subcomplex.lift_ι, Category.id_comp]
      ext d z i
      rfl
  · ext d z i
    change (((fromNerve ≫ coLinkProjection (fullSubcategory (nerve A) P).ι a0) ≫
      (fullSubcategory (nerve A) P).ι).app d z).obj i = (z.obj i).val
    rw [pullback.lift_snd, Subcomplex.lift_ι]
    rfl

@[reassoc]
theorem rightCommaLinkIso_inv_proj {A : Type (u + 1)} [PartialOrder A] (B : Set A) (α : A) :
    (rightCommaLinkIso B α).inv ≫ coLinkProjection (fullSubcategory (nerve A) (subsetObjectProperty B)).ι
        (SSet.yonedaEquiv.symm (nerveVertex α)) ≫
      (fullSubcategory (nerve A) (subsetObjectProperty B)).ι =
    nerveMap (show Monotone (fun β : UpperIn B α ↦ β.val) from fun _ _ h ↦ h).functor := by
  dsimp only [rightCommaLinkIso]
  rw [← Category.assoc, pullback.lift_snd, Subcomplex.lift_ι]

/-- When `A` is directed and `B ⊆ A` is cofinal, `rightCommaLink (subsetObjectProperty B) α` is
weakly contractible for every `α : A`. -/
theorem isWeaklyContractible_rightCommaLink {A : Type (u + 1)} [PartialOrder A]
    [IsDirected A (· ≤ ·)] {B : Set A} (hB : IsCofinalSubset B) (α : A) :
    IsWeaklyContractible (rightCommaLink (subsetObjectProperty B) (nerveVertex α)) := by
  have : CategoryTheory.IsFiltered (UpperIn B α) :=
    { cocone_objs := fun x y ↦ by
        obtain ⟨γ, hγx, hγy⟩ := directed_of (· ≤ ·) x.val y.val
        obtain ⟨δ, hδB, hγδ⟩ := hB γ
        let m : UpperIn B α := ⟨δ, hδB, x.property.2.trans (hγx.trans hγδ)⟩
        exact ⟨m, homOfLE (hγx.trans hγδ), homOfLE (hγy.trans hγδ), trivial⟩
      cocone_maps := fun _ y _ _ ↦ ⟨y, 𝟙 y, Subsingleton.elim _ _⟩
      nonempty := by
        obtain ⟨β, hβB, hαβ⟩ := hB α
        exact ⟨⟨β, hβB, hαβ⟩⟩ }
  exact (isWeaklyContractible_iff_of_iso (rightCommaLinkIso B α)).2
    isWeaklyContractible_nerve_of_isFiltered

/-! ### Step (b) of HTT Proposition 6.3.3.3 -/

private theorem isCocartesianFibration_op_of_isCartesianFibration {X S : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsCocartesianFibration (SSet.opFunctor.map p) := by
  refine (isCocartesianFibration_iff_shared _).2
    ((cocartesianFibrations_iff_op_cartesianFibrations _).2 ?_)
  let eX := SSet.opFunctorCompOpFunctorIso.app X
  let eS := SSet.opFunctorCompOpFunctorIso.app S
  have hpb : IsPullback eX.hom (SSet.opFunctor.map (SSet.opFunctor.map p)) p eS.hom :=
    IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  exact (isCartesianFibration_iff_shared _).1 (isCartesianFibration_of_isPullback hpb hp)

private theorem isCartesianFibration_op_of_isCocartesianFibration {X S : SSet.{u + 1}}
    {p : X ⟶ S} (hp : IsCocartesianFibration p) :
    IsCartesianFibration (SSet.opFunctor.map p) :=
  (isCartesianFibration_iff_shared _).2
    ((cocartesianFibrations_iff_op_cartesianFibrations p).1
      ((isCocartesianFibration_iff_shared p).1 hp))

private theorem isRelativeColimitDiagram_iff_pointwise {K D E : SSet.{u + 1}} (p : D ⟶ E)
    (c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ D) :
    HigherToposTheory.IsRelativeColimitDiagram p c ↔
      PointwiseKanExtension.IsRelativeColimitDiagram p c :=
  (HigherToposTheory.isRelativeColimitDiagram_iff_shared p c).trans
    (PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp p c).symm

private theorem isCocartesianEdge_op_iff_isCartesianEdge {X S : SSet.{u + 1}} {p : X ⟶ S}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    IsCocartesianEdge (SSet.opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e) ↔
      IsCartesianEdge p e := by
  rw [isCocartesianEdge_iff_shared, isCartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCartesianEdge_iff_isCocartesianEdge_op]

set_option backward.isDefEq.respectTransparency false in
/-- **Step (b) of HTT Proposition 6.3.3.3.** Let `A` be a directed partially ordered set and let
`p : X ⟶ nerve A` be a Cartesian fibration. A section of `p` is Cartesian if and only if, for
every cofinal subset `B ⊆ A`, it is a pointwise `p`-right Kan extension of its restriction to `B`. -/
theorem cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan
    {A : Type (u + 1)} [PartialOrder A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsCartesianFibration p)
    (x : (sectionSpace p (𝟙 (nerve A))).HomotopyCategory) :
    cartesianSectionsProperty p x ↔
      ∀ B : Set A, IsCofinalSubset B → pointwiseRightKanObjects p B x := by
  induction x using SSet.HomotopyCategory.rec with
  | mk x =>
    let s : nerve A ⟶ X := (strictSectionVertexEquiv p (𝟙 (nerve A)) x).val
    have hsBase : s ≫ p = 𝟙 (nerve A) := (strictSectionVertexEquiv p (𝟙 (nerve A)) x).property
    let : InnerFibration p := hp.innerFibration
    let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
    have hpOp : IsCocartesianFibration (SSet.opFunctor.map p) :=
      isCocartesianFibration_op_of_isCartesianFibration hp
    let : InnerFibration (SSet.opFunctor.map p) :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hpOp).1
    let : (nerve A).op.Quasicategory := quasicategory_op
    let : (SSet.opFunctor.obj X).Quasicategory := quasicategory_op
    constructor
    · -- Forward: every edge of `s` is `p`-Cartesian, so every cofinal right comma cone is a
      -- `p`-relative limit by HTT Prop. 4.3.1.12.
      intro hCart B hB
      rw [pointwiseRightKanObjects_mk]
      refine ⟨rfl, hsBase, fun v ↦ ?_⟩
      obtain ⟨α, rfl⟩ := nerveVertex_surjective v
      rw [isRelativeLimitDiagram_iff_oppositeRightCommaCone, ← isRelativeColimitDiagram_iff_pointwise]
      let cOp := oppositeRightCommaCone (subsetObjectProperty B)
        (inducedRightCommaCone (subsetObjectProperty B) s (nerveVertex α))
      change HigherToposTheory.IsRelativeColimitDiagram (SSet.opFunctor.map p) cOp
      have hcOp_eq : cOp = linkEvaluation
          (fullSubcategory (nerve A).op (oppositeObjectProperty (subsetObjectProperty B))).ι
          (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) ≫ SSet.opFunctor.map s := by
        dsimp only [cOp]
        exact oppositeRightCommaCone_induced (subsetObjectProperty B) s (nerveVertex α)
      have hWC : IsWeaklyContractible
          (commaLink (oppositeObjectProperty (subsetObjectProperty B))
            (opObjEquiv.symm (nerveVertex α))) :=
        (isWeaklyContractible_iff_of_iso
          (oppositeRightCommaLinkIso (subsetObjectProperty B) (nerveVertex α))).1
          ((isWeaklyContractible_op_iff _).2 (isWeaklyContractible_rightCommaLink hB α))
      have hAllCoc : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶
          simplicialRightCone (commaLink (oppositeObjectProperty (subsetObjectProperty B))
            (opObjEquiv.symm (nerveVertex α))),
          IsCocartesianEdge (SSet.opFunctor.map p) (e ≫ cOp) := by
        intro e
        rw [hcOp_eq, ← Category.assoc]
        let e' : (Δ[1] : SSet.{u + 1}) ⟶ nerve A :=
          SSet.opEquivalence.fullyFaithfulFunctor.preimage
            ((SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫
              e ≫ linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))))
        have he' : LeanFormalizations.Quasicategories.opEdgeMap e' =
            e ≫ linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) := by
          dsimp only [LeanFormalizations.Quasicategories.opEdgeMap, e']
          change (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ SSet.opEquivalence.functor.map _ = _
          rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
        have hEdgeEq : (e ≫ linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α)))) ≫
            SSet.opFunctor.map s = LeanFormalizations.Quasicategories.opEdgeMap (e' ≫ s) := by
          rw [← he', LeanFormalizations.Quasicategories.opEdgeMap_comp]
        rw [hEdgeEq, isCocartesianEdge_op_iff_isCartesianEdge]
        exact (mem_cartesianSections_vertex p x).1 ((mem_fullSubcategory_obj_zero _ x).2 hCart) e'
      exact (isRelativeColimitDiagram_iff_forall_isCocartesianEdge_of_isWeaklyContractible
        hpOp hWC cOp (fun e ↦ by
          rw [← Category.assoc]
          exact hAllCoc _)).2 hAllCoc
    · -- Converse: for any edge `e : α ≤ β` of `nerve A`, take `B = {γ | β ≤ γ}`.
      intro hAll
      change ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ nerve A, IsCartesianEdge p (e ≫ s)
      intro e
      let α : A := (SSet.yonedaEquiv e).obj 0
      let β : A := (SSet.yonedaEquiv e).obj 1
      have hαβ : α ≤ β := ((SSet.yonedaEquiv e).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).le
      let B : Set A := Set.Ici β
      have hBCof : IsCofinalSubset B := fun γ ↦ by
        obtain ⟨δ, hβδ, hγδ⟩ := directed_of (· ≤ ·) β γ
        exact ⟨δ, hβδ, hγδ⟩
      have hKan := (pointwiseRightKanObjects_mk p B x).1 (hAll B hBCof)
      have hRelLim := hKan.pointwise (nerveVertex α)
      have hRelCol : HigherToposTheory.IsRelativeColimitDiagram (SSet.opFunctor.map p)
          (oppositeRightCommaCone (subsetObjectProperty B)
            (inducedRightCommaCone (subsetObjectProperty B) s (nerveVertex α))) :=
        (isRelativeColimitDiagram_iff_pointwise _ _).2
          ((isRelativeLimitDiagram_iff_oppositeRightCommaCone _ p _).1 hRelLim)
      -- Identify the base `K := commaLink ...` with `nerve (UpperIn B α)ᵒᵈ`, where `toDual β` is greatest.
      let eK : nerve (UpperIn B α)ᵒᵈ ≅
          commaLink (oppositeObjectProperty (subsetObjectProperty B))
            (opObjEquiv.symm (nerveVertex α)) :=
        (nerveOrderDualIso (UpperIn B α)).symm ≪≫
          SSet.opFunctor.mapIso (rightCommaLinkIso B α).symm ≪≫
          oppositeRightCommaLinkIso (subsetObjectProperty B) (nerveVertex α)
      let βU : UpperIn B α := ⟨β, le_rfl, hαβ⟩
      let pt : (Δ[0] : SSet.{u + 1}) ⟶ nerve (UpperIn B α)ᵒᵈ :=
        SSet.yonedaEquiv.symm (nerveVertex (OrderDual.toDual βU))
      have hptCof : IsCofinal pt := by
        let fP : SingletonPoset (OrderDual.toDual βU) ⥤ (UpperIn B α)ᵒᵈ :=
          singletonPosetFunctor (OrderDual.toDual βU)
        have hpf : pt = (stdSimplexZeroIsoNerveSingleton (OrderDual.toDual βU)).hom ≫ nerveMap fP := by
          refine hom_nerve_poset_ext fun v ↦ ?_
          have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
            apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
          subst hv
          rfl
        rw [hpf]
        refine IsCofinal.comp (isCofinal_of_isIso (stdSimplexZeroIsoNerveSingleton (OrderDual.toDual βU)).hom) ?_
        rw [isCofinal_nerveMap_iff]
        intro d
        have hle : d ≤ OrderDual.toDual βU := (OrderDual.ofDual d).property.1
        have : CategoryTheory.IsFiltered (StructuredArrow d fP) :=
          { cocone_objs := fun X Y ↦
              ⟨StructuredArrow.mk (Y := ⟨OrderDual.toDual βU, rfl⟩) (homOfLE hle),
                StructuredArrow.homMk
                  (homOfLE (by change X.right.val ≤ OrderDual.toDual βU; rw [X.right.property]))
                  (Subsingleton.elim _ _),
                StructuredArrow.homMk
                  (homOfLE (by change Y.right.val ≤ OrderDual.toDual βU; rw [Y.right.property]))
                  (Subsingleton.elim _ _), trivial⟩
            cocone_maps := fun _ Y _ _ ↦ ⟨Y, 𝟙 Y, by
              apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _⟩
            nonempty := ⟨StructuredArrow.mk (Y := ⟨OrderDual.toDual βU, rfl⟩) (homOfLE hle)⟩ }
        exact isWeaklyContractible_nerve_of_isFiltered
      have hptKCof : IsCofinal (pt ≫ eK.hom) :=
        IsCofinal.comp hptCof (isCofinal_of_isIso eK.hom)
      let cOp := oppositeRightCommaCone (subsetObjectProperty B)
        (inducedRightCommaCone (subsetObjectProperty B) s (nerveVertex α))
      let c0 : simplicialRightCone (Δ[0] : SSet.{u + 1}) ⟶ X.op :=
        simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫ cOp
      have hc0Rel : HigherToposTheory.IsRelativeColimitDiagram (SSet.opFunctor.map p) c0 :=
        (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
          (SSet.opFunctor.map p) hptKCof cOp).1 hRelCol
      -- By HTT Prop. 4.3.1.12 on `K = Δ[0]`, every edge of `c0` is `(op p)`-coCartesian.
      have hc0BaseCoc : ∀ f : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}),
          IsCocartesianEdge (SSet.opFunctor.map p)
            (f ≫ simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ c0) := by
        intro f
        have hf : f = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hf]
        have hconst : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ c0 =
            SSet.const ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ c0).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) := by
          have h1 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
              SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [h1, SSet.const_comp]
        rw [hconst]
        exact isCocartesianEdge_const_of_fibration _
      have hc0AllCoc := (isRelativeColimitDiagram_iff_forall_isCocartesianEdge_of_isWeaklyContractible
        hpOp (isWeaklyContractible_stdSimplex ⦋0⦌) c0 hc0BaseCoc).1 hc0Rel
      -- The edge `(simplicialJoinStdIso 0 0).inv ≫ c0` equals `opEdgeMap (e ≫ s)`.
      have hEdgeEq : (simplicialJoinStdIso 0 0).inv ≫ c0 =
          LeanFormalizations.Quasicategories.opEdgeMap (e ≫ s) := by
        have hOpS : c0 = (simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫
            linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α)))) ≫
            SSet.opFunctor.map s := by
          dsimp only [c0, cOp]
          rw [oppositeRightCommaCone_induced, Category.assoc]
        rw [hOpS, ← Category.assoc, LeanFormalizations.Quasicategories.opEdgeMap_comp]
        congr 1
        -- Both sides are edges `Δ[1] ⟶ (nerve A).op` with source `op β` and target `op α`.
        apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom).1
        -- Compare in `nerve A` on vertices `0` and `1`!
        let lhs : (Δ[1] : SSet.{u + 1}) ⟶ nerve A :=
          SSet.opEquivalence.fullyFaithfulFunctor.preimage
            ((SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫
              (simplicialJoinStdIso 0 0).inv ≫
              simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫
              linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))))
        suffices hlhs : lhs = e by
          have h1 : SSet.opFunctor.map lhs =
              (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫
              (simplicialJoinStdIso 0 0).inv ≫
              simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫
              linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) :=
            SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
          have h2 : (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫
              LeanFormalizations.Quasicategories.opEdgeMap e = SSet.opFunctor.map e := by
            dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
            rw [Iso.hom_inv_id_assoc]
          rw [← h1, hlhs, h2]
        refine hom_nerve_poset_ext fun v ↦ ?_
        obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hVtx (j : Fin 2) : (lhs.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0 =
            (SSet.opObjEquiv (((SSet.opFunctor.map lhs).app (op ⦋0⦌))
              (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm j)))).obj 0 := rfl
        have hMap : SSet.opFunctor.map lhs =
            (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom ≫
            (simplicialJoinStdIso 0 0).inv ≫
            simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫
            linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) :=
          SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
        fin_cases k
        · -- Vertex `0` of `lhs` maps to `α` (target of `c0`, i.e., vertex `1` of `Δ[1].op`!).
          have he0 : (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 = α := by
            have h := congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj 0)
              (yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (1 : Fin 2)) e)
            rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = stdSimplex.δ (1 : Fin 2) from rfl,
              stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
            exact h
          rw [show ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = (0 : Fin 2) from rfl, he0]
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫
              linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) =
              SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α)) := by
            have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
              rw [Iso.comp_inv_eq]
              exact (congrArg stdSimplex.map (by ext i; fin_cases i; rfl)).trans
                (HigherToposTheory.simplicialJoinStdIso_inr.{u + 1} 0 0).symm
            rw [← Category.assoc, hInr, ← Category.assoc]
            change (simplicialJoinInr Δ[0] Δ[0] ≫ simplicialJoinBifunctor.map ((pt ≫ eK.hom) ×ₘ 𝟙 Δ[0])) ≫ _ = _
            rw [simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
          have hδ : SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
              (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom =
              (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
            apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv).1
            rw [Iso.inv_hom_id_assoc]
            apply SSet.yonedaEquiv.injective
            ext i; fin_cases i; rfl
          have hEq := congrArg (SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ ·) hMap
          rw [← SSet.opFunctor.map_comp, ← Category.assoc, hδ, Category.assoc, h0] at hEq
          have hApp := congrArg (fun g : (Δ[0] : SSet.{u + 1}).op ⟶ (nerve A).op ↦
            (opObjEquiv (g.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))).obj 0) hEq
          exact hApp
        · -- Vertex `1` of `lhs` maps to `β` (source of `c0`, i.e., vertex `0` of `Δ[1].op`!).
          have he1 : (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0 = β := by
            have h := congrArg (fun z : (nerve A) _⦋0⦌ ↦ z.obj 0)
              (yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (0 : Fin 2)) e)
            rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = stdSimplex.δ (0 : Fin 2) from rfl,
              stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
            exact h
          rw [show ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = (1 : Fin 2) from rfl, he1]
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialRightConeFunctor.map (pt ≫ eK.hom) ≫
              linkEvaluation _ (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) =
              pt ≫ eK.hom ≫ linkProjection _ _ ≫ (fullSubcategory (nerve A).op _).ι := by
            have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
                simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
              rw [Iso.comp_inv_eq]
              exact (congrArg stdSimplex.map (by ext i; fin_cases i; rfl)).trans
                (HigherToposTheory.simplicialJoinStdIso_inl.{u + 1} 0 0).symm
            rw [← Category.assoc, hInl, ← Category.assoc]
            change (simplicialJoinInl Δ[0] Δ[0] ≫ simplicialJoinBifunctor.map ((pt ≫ eK.hom) ×ₘ 𝟙 Δ[0])) ≫ _ = _
            rw [simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl, Category.assoc]
          have hProj : eK.hom ≫ linkProjection _ _ ≫ (fullSubcategory (nerve A).op _).ι =
              (nerveOrderDualIso (UpperIn B α)).inv ≫
                SSet.opFunctor.map
                  (nerveMap (show Monotone (fun γ : UpperIn B α ↦ γ.val) from fun _ _ h ↦ h).functor) := by
            dsimp only [eK, oppositeRightCommaLinkIso]
            rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
              ← Category.assoc (oppositeRelativeLinkIso _ _ _ _ _ _).hom,
              oppositeRelativeLinkIso_projection, Category.assoc, fullSubcategoryOppositeIso_hom_ι,
              Functor.mapIso_hom, ← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp,
              Iso.symm_hom, Iso.symm_hom, rightCommaLinkIso_inv_proj]
          rw [hProj] at h1
          have hδ : SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫
              (SSet.stdSimplex.opIso.{u + 1} ⦋1⦌).hom =
              (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (1 : Fin 2) := by
            apply (cancel_epi (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv).1
            rw [Iso.inv_hom_id_assoc]
            apply SSet.yonedaEquiv.injective
            ext i; fin_cases i; rfl
          have hEq := congrArg (SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫ ·) hMap
          rw [← SSet.opFunctor.map_comp, ← Category.assoc, hδ, Category.assoc, h1] at hEq
          have hApp := congrArg (fun g : (Δ[0] : SSet.{u + 1}).op ⟶ (nerve A).op ↦
            (opObjEquiv (g.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))).obj 0) hEq
          exact hApp
      rw [← isCocartesianEdge_op_iff_isCartesianEdge, ← hEdgeEq]
      exact hc0AllCoc (simplicialJoinStdIso 0 0).inv

/-! ### Step (a), Part 1: Existence and left exactness of cofinal right Kan localizations -/

/-- Every coCartesian edge transport of `opFunctor.map p` for a topos fibration `p` preserves all
colimits (since `opFunctor.map p` is both Cartesian and coCartesian, so the transport is a left
adjoint). -/
private theorem isColimitDiagram_transport_op_toposFibration
    {X S : SSet.{u + 1}} [S.Quasicategory] {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ S.op) :
    ∃ t : RelativeColimitEdgeTransport.Transport (SSet.opFunctor.map p) e
        (𝟙 (RelativeColimitEdgeTransport.endpointFiber (SSet.opFunctor.map p) e 1)),
      ∀ {K : SSet.{u + 1}} (c : simplicialRightCone K ⟶
          RelativeColimitEdgeTransport.endpointFiber (SSet.opFunctor.map p) e 1),
        IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram) := by
  let q := SSet.opFunctor.map p
  have hqCoc : IsCocartesianFibration q := isCocartesianFibration_op_of_isCartesianFibration hp.isCartesian
  have hqCart : IsCartesianFibration q := isCartesianFibration_op_of_isCocartesianFibration hp.isCocartesian
  let : S.op.Quasicategory := quasicategory_op
  let : InnerFibration q := hqCart.innerFibration
  have hqLoc : IsLocallyCocartesianFibration q :=
    ⟨inferInstance, fun e' ↦ (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback q e') ((isCocartesianFibration_iff_shared q).1 hqCoc))⟩
  obtain ⟨t⟩ := RelativeColimitEdgeTransport.nonempty_transport hqLoc e
    (𝟙 (RelativeColimitEdgeTransport.endpointFiber q e 1))
  refine ⟨t, fun {K} c hc ↦ ?_⟩
  -- Build an `IntervalCorrespondence` witnessing `IsQuasicategoryLeftAdjoint t.diagram g`.
  let F0 := RelativeColimitEdgeTransport.endpointFiber q e 1
  let F1 := RelativeColimitEdgeTransport.endpointFiber q e 0
  let : F0.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd q _)
  let : F1.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd q _)
  let pe := pullback.snd q e
  have hpeCart : IsCartesianFibration pe :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hqCart
  have hpeCoc : IsCocartesianFibration pe :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback q e) ((isCocartesianFibration_iff_shared q).1 hqCoc))
  let e0 : correspondenceFiber pe 0 ≅ F0 :=
    (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ↦ pullback pe g)
      (by
        change SSet.const (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1})
        rw [Category.comp_id, stdSimplex.δ_one_eq_const]))).trans
      (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e 1)
  let e1 : correspondenceFiber pe 1 ≅ F1 :=
    (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ↦ pullback pe g)
      (by
        change SSet.const (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1})
        rw [Category.comp_id, stdSimplex.δ_zero_eq_const]))).trans
      (RelativeColimitEdgeTransport.edgeEndpointFiberIso q e 0)
  let M : IntervalCorrespondence F0 F1 :=
    { total := pullback q e
      projection := pe
      source := e0.inv
      target := e1.inv
      sourceEquivalence := SSet.categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso e0.inv)
      targetEquivalence := SSet.categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso e1.inv) }
  have hLeft : M.IsAssociatedLeft t.diagram := by
    let sec : F0 ⟶ sectionSpace pe (𝟙 (Δ[1] : SSet.{u + 1})) :=
      t.val ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι
    let cyl : F0 ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback q e :=
      (β_ F0 (Δ[1] : SSet.{u + 1})).hom ≫ (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).val
    refine ⟨{
      hom := cyl
      over := by
        dsimp only [cyl]
        rw [Category.assoc, (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).property,
          Category.comp_id, braiding_hom_fst]
      atSource := by
        have hsrc := t.property
        have hfam := congrArg (fun g : F0 ⟶ F0 ↦ g ≫ e0.inv ≫
          pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0))) hsrc
        dsimp only [RelativeColimitEdgeTransport.source] at hfam
        change IntervalCorrespondence.intervalFace F0 0 ≫ cyl =
          e0.inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        rw [Category.id_comp] at hfam
        rw [← hfam]
        dsimp only [cyl, sec, e0]
        rw [Iso.trans_inv, Category.assoc, Category.assoc, Category.assoc,
          Iso.hom_inv_id_assoc]
        have h0 := LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 1 sec
        have hEq0 : (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ↦ pullback pe g)
            (by change SSet.const (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1})
                rw [Category.comp_id, stdSimplex.δ_one_eq_const]))).inv ≫
            pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
            pullback.fst pe (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1})) :=
          pullback_fst_eqToIso pe (by
            change stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1}) = SSet.const (stdSimplex.obj₀Equiv.symm 0)
            rw [Category.comp_id, stdSimplex.δ_one_eq_const])
        rw [hEq0]
        change (IntervalCorrespondence.intervalFace F0 0 ≫ (β_ F0 Δ[1]).hom) ≫
            (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).val =
          (t.val ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι) ≫
            LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 1 ≫
            pullback.fst pe (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _)
        rw [h0, ← Category.assoc (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 F0))]
        refine congrArg (· ≫ (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).val) ?_
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
      atTarget := by
        change IntervalCorrespondence.intervalFace F0 1 ≫ cyl =
          t.diagram ≫ e1.inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        dsimp only [cyl, sec, RelativeColimitEdgeTransport.Transport.diagram,
          RelativeColimitEdgeTransport.target, e1]
        rw [Iso.trans_inv, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          Iso.hom_inv_id_assoc]
        have h1 := LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family pe (𝟙 _) 0 sec
        have hEq1 : (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ↦ pullback pe g)
            (by change SSet.const (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1})
                rw [Category.comp_id, stdSimplex.δ_zero_eq_const]))).inv ≫
            pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
            pullback.fst pe (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1})) :=
          pullback_fst_eqToIso pe (by
            change stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1}) = SSet.const (stdSimplex.obj₀Equiv.symm 1)
            rw [Category.comp_id, stdSimplex.δ_zero_eq_const])
        rw [hEq1]
        change (IntervalCorrespondence.intervalFace F0 1 ≫ (β_ F0 Δ[1]).hom) ≫
            (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).val =
          (t.val ≫ (RelativeColimitEdgeTransport.edgeSections q e).ι) ≫
            LeanFormalizations.Quasicategories.edgeSectionEvaluation pe (𝟙 _) 0 ≫
            pullback.fst pe (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _)
        rw [h1, ← Category.assoc (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 F0))]
        refine congrArg (· ≫ (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).val) ?_
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const] }, fun x ↦ ?_⟩
    -- Each edge `Δ[1] × {x} ⟶ pullback q e` is the coCartesian section `t(x)`.
    have hCocEdge := (LeanFormalizations.Quasicategories.mem_cocartesianEdgeSections_obj_zero pe (𝟙 _)
      (t.val.app (op ⦋0⦌) x).val).1 (t.val.app (op ⦋0⦌) x).property
    have hEq : IntervalCorrespondence.intervalEdge x ≫ cyl =
        LeanFormalizations.Quasicategories.sectionEdge pe (𝟙 _) (t.val.app (op ⦋0⦌) x).val := by
      dsimp only [cyl, sec]
      rw [show (t.val.app (op ⦋0⦌) x).val = sec.app (op ⦋0⦌) x from rfl,
        LeanFormalizations.Quasicategories.sectionEdge_vertex pe (𝟙 _) sec x,
        ← Category.assoc]
      refine congrArg (· ≫ (sectionSpaceHomEquiv pe (𝟙 _) F0 sec).val) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
    rw [hEq]
    exact (isCocartesianEdge_iff_shared pe _).2 hCocEdge
  obtain ⟨g, hRight⟩ := M.exists_isAssociatedRight hpeCart
  have hAdj : IsQuasicategoryLeftAdjoint t.diagram g :=
    ⟨{ toIntervalCorrespondence := M
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hpeCart
       cocartesian := hpeCoc }, hLeft, hRight⟩
  exact hAdj.isColimitDiagram_comp c hc

set_option backward.isDefEq.respectTransparency false in
/-- Every restricted section over a subset `B ⊆ A` of a `u`-small poset `A` admits relative comma
limits in any topos fibration `p : X ⟶ nerve A`. -/
theorem hasRelativeCommaLimits_of_toposFibration
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p)
    (B : Set A)
    (F₀ : (fullSubcategory (nerve A) (subsetObjectProperty B) : SSet.{u + 1}) ⟶ X)
    (hF₀ : F₀ ≫ p = (fullSubcategory (nerve A) (subsetObjectProperty B)).ι ≫ 𝟙 (nerve A)) :
    HasRelativeCommaLimits (subsetObjectProperty B) F₀ p (𝟙 (nerve A)) := by
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : (nerve A).op.Quasicategory := quasicategory_op
  have hqCoc : IsCocartesianFibration (SSet.opFunctor.map p) :=
    isCocartesianFibration_op_of_isCartesianFibration hp.isCartesian
  refine (hasRelativeCommaLimits_iff_opposite (subsetObjectProperty B) F₀ p (𝟙 (nerve A))).2 fun y ↦ ?_
  obtain ⟨v, rfl⟩ := opObjEquiv.symm.surjective y
  obtain ⟨α, rfl⟩ := nerveVertex_surjective v
  let K := commaLink (oppositeObjectProperty (subsetObjectProperty B))
    (opObjEquiv.symm (nerveVertex α))
  have hKSmall : FunctorToTypes.Small.{u} K := by
    let eK : (rightCommaLink (subsetObjectProperty B) (nerveVertex α)).op ≅ K :=
      oppositeRightCommaLinkIso (subsetObjectProperty B) (nerveVertex α)
    let eU : nerve (UpperIn B α) ≅ rightCommaLink (subsetObjectProperty B) (nerveVertex α) :=
      (rightCommaLinkIso B α).symm
    let : Small.{u} (UpperIn B α) := small_of_injective Subtype.val_injective
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      refine small_of_injective (β := Fin (n + 1) → Shrink.{u} (UpperIn B α))
        (f := fun z i ↦ equivShrink.{u} (UpperIn B α)
          ((eU.inv.app (op ⦋n⦌) (opObjEquiv (eK.inv.app (op ⦋n⦌) z))).obj i))
        fun z₁ z₂ h ↦ ?_
      apply (eK.app (op ⦋n⦌)).toEquiv.symm.injective
      apply opObjEquiv.injective
      apply (eU.app (op ⦋n⦌)).toEquiv.symm.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      exact (equivShrink.{u} (UpperIn B α)).injective (congrFun h i)
  have hFibCol : ∀ (s : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op)
      (a : K ⟶ pullback (SSet.opFunctor.map p) s),
      ∃ c : simplicialRightCone K ⟶ pullback (SSet.opFunctor.map p) s,
        simplicialJoinInl K Δ[0] ≫ c = a ∧ IsColimitDiagram c := by
    intro s a
    let w : (nerve A) _⦋0⦌ := opObjEquiv (SSet.yonedaEquiv s)
    have hs : s = SSet.const (opObjEquiv.symm w) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact (Equiv.symm_apply_apply opObjEquiv (SSet.yonedaEquiv s)).symm
    let eFib : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) w)).op ≅
        pullback (SSet.opFunctor.map p) s :=
      opFiberIso p w ≪≫
        eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ (nerve A).op ↦
          pullback (SSet.opFunctor.map p) g) hs.symm)
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) w)).Quasicategory :=
      (hp.fiberTopos w).quasicategory
    let : FunctorToTypes.Small.{u} K.op := fun d ↦
      small_of_injective (f := fun z ↦ opObjEquiv z) opObjEquiv.injective
    let a' : K.op ⟶ pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) w) :=
      SSet.opEquivalence.fullyFaithfulFunctor.preimage
        ((SSet.opFunctorCompOpFunctorIso.app K).hom ≫ a ≫ eFib.inv)
    obtain ⟨c', hc'Base, hc'Lim⟩ :=
      IsInfinityTopos.exists_limitDiagram_small (hp.fiberTopos w) a'
    -- Use `oppositeLimitConeDiagram` via `SSet.opFunctorCompOpFunctorIso`.
    let eKOp : K.op.op ≅ K := SSet.opFunctorCompOpFunctorIso.app K
    let c0 : simplicialRightCone K ⟶ pullback (SSet.opFunctor.map p) s :=
      simplicialRightConeFunctor.map eKOp.inv ≫ oppositeLimitConeDiagram c' ≫ eFib.hom
    refine ⟨c0, ?_, ?_⟩
    · dsimp only [c0, oppositeLimitConeDiagram]
      rw [← Category.assoc]
      change (simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (eKOp.inv ×ₘ 𝟙 Δ[0])) ≫
        (simplicialLeftConeOpIso K.op).inv ≫ SSet.opFunctor.map c' ≫ eFib.hom = a
      rw [simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl K.op.op Δ[0]),
        show simplicialJoinInl K.op.op (Δ[0] : SSet.{u + 1}) ≫ (simplicialLeftConeOpIso K.op).inv =
            SSet.opFunctor.map (simplicialLeftConeDiagram.app K.op) from
          simplicialLeftConeOpIso_inv_diagram K.op]
      rw [← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp, hc'Base]
      have ha' : SSet.opFunctor.map a' = eKOp.hom ≫ a ≫ eFib.inv :=
        SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
      rw [ha', Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Iso.inv_hom_id_assoc]
    · dsimp only [c0]
      let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) w)).op.Quasicategory := quasicategory_op
      let : InnerFibration (pullback.snd (SSet.opFunctor.map p) s) :=
        (innerFibration_iff _).2
          (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
            (IsPullback.of_hasPullback (SSet.opFunctor.map p) s)
            ((isCocartesianFibration_iff_shared _).1 hqCoc)).1
      let : (pullback (SSet.opFunctor.map p) s).Quasicategory :=
        SSet.quasicategory_of_innerFibration (pullback.snd (SSet.opFunctor.map p) s)
      have hCol1 : IsColimitDiagram (oppositeLimitConeDiagram c') :=
        (isLimitDiagram_iff_isColimitDiagram_opposite c').1 hc'Lim
      have hCol2 : IsColimitDiagram (oppositeLimitConeDiagram c' ≫ eFib.hom) :=
        (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso eFib.hom) _).2 hCol1
      exact (isCofinal_of_isIso eKOp.inv |>.isColimitDiagram_reindex_iff _).2 hCol2
  have hPres : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ (nerve A).op,
      ∃ t : RelativeColimitEdgeTransport.Transport (SSet.opFunctor.map p) e
          (𝟙 (RelativeColimitEdgeTransport.endpointFiber (SSet.opFunctor.map p) e 1)),
        ∀ c : simplicialRightCone K ⟶
            RelativeColimitEdgeTransport.endpointFiber (SSet.opFunctor.map p) e 1,
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram) := fun e ↦ by
    obtain ⟨t, ht⟩ := isColimitDiagram_transport_op_toposFibration hp e
    exact ⟨t, fun c hc ↦ ht c hc⟩
  let a : K ⟶ X.op :=
    linkProjection (fullSubcategory (nerve A).op (oppositeObjectProperty (subsetObjectProperty B))).ι
      (SSet.yonedaEquiv.symm (opObjEquiv.symm (nerveVertex α))) ≫
      oppositeFullSubcategoryDiagram (subsetObjectProperty B) F₀
  let f : simplicialRightCone K ⟶ (nerve A).op :=
    inducedCommaCone (oppositeObjectProperty (subsetObjectProperty B))
      (SSet.opFunctor.map (𝟙 (nerve A))) (opObjEquiv.symm (nerveVertex α))
  have hw : a ≫ SSet.opFunctor.map p = simplicialJoinInl K Δ[0] ≫ f := by
    dsimp only [a, f, inducedCommaCone]
    rw [Category.assoc, oppositeFullSubcategoryDiagram_base _ F₀ p (𝟙 (nerve A)) hF₀,
      ← Category.assoc, ← linkEvaluation_inl, Category.assoc]
  obtain ⟨c, hcBase, hcOver, hcRel⟩ :=
    exists_relativeColimitDiagram_over_cone hqCoc hFibCol hPres a f hw
  exact ⟨c, hcBase, hcOver, (isRelativeColimitDiagram_iff_pointwise _ _).1 hcRel⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Step (a) of HTT Proposition 6.3.3.3 (existence, repleteness, and left exactness).**
Let `A` be a `u`-small partially ordered set, `B ⊆ A` any subset, and `p : X ⟶ nerve A` a topos
fibration. Then:
1. `pointwiseRightKanObjects p B` is closed under isomorphisms in the homotopy category;
2. restriction `φ_B : sectionSpace p (𝟙 (nerve A)) ⟶ sectionSpace p (ι_B ≫ 𝟙 (nerve A))` admits
   a strict right adjoint section `R_B` whose essential image is `pointwiseRightKanObjects p B`;
3. `pointwiseRightKanObjects p B` is a left exact localization of `sectionSpace p (𝟙 (nerve A))`
   with localization functor `L_B` satisfying `L_B ≫ ι = φ_B ≫ R_B`. -/
theorem exists_leftExactLocalization_cofinalRightKan
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p)
    (B : Set A) :
    (pointwiseRightKanObjects p B).IsClosedUnderIsomorphisms ∧
    ∃ (R : sectionSpace p ((fullSubcategory (nerve A) (subsetObjectProperty B)).ι ≫ 𝟙 (nerve A)) ⟶
          sectionSpace p (𝟙 (nerve A)))
      (L : sectionSpace p (𝟙 (nerve A)) ⟶
          (fullSubcategory (sectionSpace p (𝟙 (nerve A))) (pointwiseRightKanObjects p B) : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint
        (sectionSpaceRestriction (fullSubcategory (nerve A) (subsetObjectProperty B)).ι p (𝟙 (nerve A))) R ∧
      R ≫ sectionSpaceRestriction (fullSubcategory (nerve A) (subsetObjectProperty B)).ι p (𝟙 (nerve A)) = 𝟙 _ ∧
      L ≫ (fullSubcategory (sectionSpace p (𝟙 (nerve A))) (pointwiseRightKanObjects p B)).ι =
        sectionSpaceRestriction (fullSubcategory (nerve A) (subsetObjectProperty B)).ι p (𝟙 (nerve A)) ≫ R ∧
      IsQuasicategoryLeftAdjoint L
        (fullSubcategory (sectionSpace p (𝟙 (nerve A))) (pointwiseRightKanObjects p B)).ι ∧
      IsLeftExact L := by
  let P := subsetObjectProperty B
  let ιB := (fullSubcategory (nerve A) P).ι
  let φB := sectionSpaceRestriction ιB p (𝟙 (nerve A))
  let C := sectionSpace p (𝟙 (nerve A))
  let Csub := sectionSpace p (ιB ≫ 𝟙 (nerve A))
  let CB := fullSubcategory C (pointwiseRightKanObjects p B)
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : C.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
  let : Csub.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (ιB ≫ 𝟙 (nerve A))
  let : (CB : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let q := SSet.opFunctor.map p
  let Pop := oppositeObjectProperty P
  let : (nerve A).op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  have hpCat : SSet.categoricalFibrations p :=
    hp.isCartesian.categoricalFibrations
  have hqCat : SSet.categoricalFibrations q := by
    intro A₁ B₁ i hi
    let : Mono i := hi.1
    exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
      (hpCat _ ⟨inferInstanceAs (Mono (SSet.opEquivalence.functor.map i)),
        (SSet.categoricalEquivalences_op_iff i).2 hi.2⟩)
  let : InnerFibration q :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q).1 hqCat).1
  let : (sectionSpace q (𝟙 (nerve A).op)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration q (𝟙 (nerve A).op)
  let : (sectionSpace q ((fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration q _
  -- Check `HasPointwiseExtensions Pop q (𝟙 (nerve A).op)` from `hasRelativeCommaLimits_of_toposFibration`.
  have hExt : HasPointwiseExtensions Pop q (𝟙 (nerve A).op) := by
    intro F₀Op hF₀Op
    let F₀ : (fullSubcategory (nerve A) P : SSet.{u + 1}) ⟶ X :=
      SSet.opEquivalence.fullyFaithfulFunctor.preimage ((fullSubcategoryOppositeIso P).hom ≫ F₀Op)
    have hF₀Map : SSet.opFunctor.map F₀ = (fullSubcategoryOppositeIso P).hom ≫ F₀Op :=
      SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
    have hF₀Op_eq : oppositeFullSubcategoryDiagram P F₀ = F₀Op := by
      dsimp only [oppositeFullSubcategoryDiagram]
      rw [hF₀Map, Iso.inv_hom_id_assoc]
    have hF₀Base : F₀ ≫ p = ιB ≫ 𝟙 (nerve A) := by
      apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
      change SSet.opFunctor.map (F₀ ≫ p) = SSet.opFunctor.map (ιB ≫ 𝟙 (nerve A))
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, SSet.opFunctor.map_id,
        ← fullSubcategoryOppositeIso_hom_ι P]
      apply (cancel_epi (fullSubcategoryOppositeIso P).inv).1
      rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id_assoc]
      have hqEq : ((fullSubcategoryOppositeIso P).inv ≫ SSet.opFunctor.map F₀) ≫ SSet.opFunctor.map p =
          oppositeFullSubcategoryDiagram P F₀ ≫ q := rfl
      rw [hqEq, hF₀Op_eq, hF₀Op]
    have hLim := hasRelativeCommaLimits_of_toposFibration hp B F₀ hF₀Base
    have hColOp := (hasRelativeCommaLimits_iff_opposite P F₀ p (𝟙 (nerve A))).1 hLim
    rw [hF₀Op_eq, SSet.opFunctor.map_id] at hColOp
    exact (exists_pointwiseRelativeLeftKanExtension_iff Pop F₀Op q (𝟙 (nerve A).op) hqCat hF₀Op).2 hColOp
  -- Apply HTT Prop. 4.3.2.17 (`exists_pointwiseKanExtensionSection_leftAdjoint`) to `q`.
  obtain ⟨sOp, hsOpAdj, hsOpSec, hsOpImg⟩ :=
    exists_pointwiseKanExtensionSection_leftAdjoint Pop q (𝟙 (nerve A).op) hqCat hExt
  -- Compare section spaces via `sectionSpaceOpIso` and `fullSubcategoryOppositeIso`.
  let eSec : C.op ≅ sectionSpace q (𝟙 (nerve A).op) :=
    sectionSpaceOpIso p (𝟙 (nerve A)) ≪≫
      eqToIso (congrArg (sectionSpace q) (SSet.opFunctor.map_id (nerve A)))
  have hbSub : SSet.opFunctor.map (ιB ≫ 𝟙 (nerve A)) =
      (fullSubcategoryOppositeIso P).hom ≫ (fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op := by
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, Category.comp_id,
      Category.comp_id, ← fullSubcategoryOppositeIso_hom_ι P]
  let eSub : Csub.op ≅ sectionSpace q ((fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op) :=
    sectionSpaceOpIso p (ιB ≫ 𝟙 (nerve A)) ≪≫
      eqToIso (congrArg (sectionSpace q) hbSub) ≪≫
      (sectionSpaceIsoOfIso q (fullSubcategoryOppositeIso P)
        ((fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op)).symm
  have hIntertwine :
      SSet.opFunctor.map φB ≫ eSub.hom =
        eSec.hom ≫ sectionSpaceRestriction (fullSubcategory (nerve A).op Pop).ι q (𝟙 (nerve A).op) := by
    dsimp only [φB, eSub, eSec]
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
      sectionSpaceOpIso_restriction, Category.assoc]
    apply (sectionSpaceHomEquiv q _ _).injective
    apply Subtype.ext
    have hEqTo : ∀ {B' : SSet.{u + 1}} {b₁ b₂ : B' ⟶ (nerve A).op} (hb : b₁ = b₂)
        {T : SSet.{u + 1}} (f : T ⟶ sectionSpace q b₁),
        (sectionSpaceHomEquiv q b₂ T (f ≫ (eqToIso (congrArg (sectionSpace q) hb)).hom)).val =
          (sectionSpaceHomEquiv q b₁ T f).val := by
      intro _ _ _ hb _ _; subst hb; simp
    have hLhs : (sectionSpaceHomEquiv q ((fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op) C.op
        ((sectionSpaceOpIso p (𝟙 (nerve A))).hom ≫
          sectionSpaceRestrictTo q (SSet.opFunctor.map ιB) (SSet.opFunctor.map_comp ιB (𝟙 (nerve A))).symm ≫
          (eqToIso (congrArg (sectionSpace q) hbSub)).hom ≫
          (sectionSpaceIsoOfIso q (fullSubcategoryOppositeIso P)
            ((fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op)).inv)).val =
        ((fullSubcategoryOppositeIso P).inv ≫ SSet.opFunctor.map ιB) ▷ C.op ≫
          (sectionSpaceHomEquiv q (SSet.opFunctor.map (𝟙 (nerve A))) C.op
            (sectionSpaceOpIso p (𝟙 (nerve A))).hom).val := by
      rw [← Category.assoc (sectionSpaceOpIso p (𝟙 (nerve A))).hom,
        ← Category.assoc ((sectionSpaceOpIso p (𝟙 (nerve A))).hom ≫ _)]
      change (sectionSpaceHomEquiv q _ C.op (_ ≫
        sectionSpaceRestrictTo q (fullSubcategoryOppositeIso P).inv
          (by rw [Iso.inv_hom_id_assoc]))).val = _
      rw [sectionSpaceHomEquiv_restrictTo, hEqTo hbSub, sectionSpaceHomEquiv_restrictTo,
        ← Category.assoc, ← comp_whiskerRight]
    have hRhs : (sectionSpaceHomEquiv q ((fullSubcategory (nerve A).op Pop).ι ≫ 𝟙 (nerve A).op) C.op
        (((sectionSpaceOpIso p (𝟙 (nerve A))).hom ≫
          (eqToIso (congrArg (sectionSpace q) (SSet.opFunctor.map_id (nerve A)))).hom) ≫
          sectionSpaceRestriction (fullSubcategory (nerve A).op Pop).ι q (𝟙 (nerve A).op))).val =
        (fullSubcategory (nerve A).op Pop).ι ▷ C.op ≫
          (sectionSpaceHomEquiv q (SSet.opFunctor.map (𝟙 (nerve A))) C.op
            (sectionSpaceOpIso p (𝟙 (nerve A))).hom).val := by
      rw [sectionSpaceHomEquiv_comp_restriction, hEqTo (SSet.opFunctor.map_id (nerve A))]
    rw [hLhs, hRhs]
    refine congrArg (fun k ↦ k ▷ C.op ≫ _) ?_
    rw [← fullSubcategoryOppositeIso_hom_ι P, Iso.inv_hom_id_assoc]
  let ROp : Csub.op ⟶ C.op := eSub.hom ≫ sOp ≫ eSec.inv
  let R : Csub ⟶ C := SSet.opEquivalence.fullyFaithfulFunctor.preimage ROp
  have hROp_eq : SSet.opFunctor.map R = ROp :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage ROp
  have hROpAdj : IsQuasicategoryLeftAdjoint ROp (SSet.opFunctor.map φB) := by
    let : C.op.Quasicategory := quasicategory_op
    let : Csub.op.Quasicategory := quasicategory_op
    exact hsOpAdj.of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso eSub.hom))
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso eSec.hom))
      (by
        dsimp only [ROp]
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id sOp]
        exact AreHomotopic.refl _)
      (by
        rw [hIntertwine]
        exact AreHomotopic.refl _)
  have hRAdj : IsQuasicategoryLeftAdjoint φB R :=
    isQuasicategoryLeftAdjoint_of_op_rev (hROp_eq.symm ▸ hROpAdj)
  have hRSec : R ≫ φB = 𝟙 Csub := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map (R ≫ φB) = SSet.opFunctor.map (𝟙 Csub)
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, hROp_eq]
    dsimp only [ROp]
    have hInt' : eSec.inv ≫ SSet.opFunctor.map φB =
        sectionSpaceRestriction (fullSubcategory (nerve A).op Pop).ι q (𝟙 (nerve A).op) ≫ eSub.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hIntertwine, Category.assoc, Iso.hom_inv_id,
        Category.comp_id (SSet.opFunctor.map φB)]
    rw [Category.assoc, Category.assoc, hInt', ← Category.assoc sOp, hsOpSec,
      Category.id_comp, Iso.hom_inv_id]
  -- Match `pointwiseRightKanObjects p B` with `pointwiseExtensionObjects Pop q (𝟙 _)` under `eSec`.
  have hObjMatch (v : C _⦋0⦌) :
      pointwiseRightKanObjects p B (HomotopyCategory.mk v) ↔
        pointwiseExtensionObjects Pop q (𝟙 (nerve A).op)
          (HomotopyCategory.mk (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm v))) := by
    rw [pointwiseRightKanObjects_mk,
      isPointwiseRelativeRightKanExtension_iff_opposite]
    have hMem : pointwiseExtensionObjects Pop q (𝟙 (nerve A).op)
        (HomotopyCategory.mk (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm v))) ↔
        IsPointwiseRelativeLeftKanExtension Pop
          ((fullSubcategory (nerve A).op Pop).ι ≫
            (strictSectionVertexEquiv q (𝟙 (nerve A).op)
              (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm v))).val)
          q (𝟙 (nerve A).op)
          (strictSectionVertexEquiv q (𝟙 (nerve A).op)
            (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm v))).val :=
      (mem_fullSubcategory_obj_zero _ _).symm.trans (mem_pointwiseExtensions_vertex Pop q (𝟙 (nerve A).op) _)
    rw [hMem]
    have hEq : (strictSectionVertexEquiv q (𝟙 (nerve A).op)
        (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm v))).val =
        SSet.opFunctor.map (strictSectionVertexEquiv p (𝟙 (nerve A)) v).val := by
      have hv := sectionSpaceOpIso_vertex_val p v
      have hcast : (sectionSpaceHomEquiv q (𝟙 (nerve A).op) Δ[0]
          (SSet.yonedaEquiv.symm (opObjEquiv.symm v) ≫ eSec.hom)).val =
          fst (nerve A).op Δ[0] ≫
            SSet.opFunctor.map (strictSectionVertexEquiv p (𝟙 (nerve A)) v).val := by
        dsimp only [eSec]
        rw [Iso.trans_hom, ← Category.assoc]
        have haux : ∀ {b₁ b₂ : (nerve A).op ⟶ (nerve A).op} (hb : b₁ = b₂)
            (f : (Δ[0] : SSet.{u + 1}) ⟶ sectionSpace q b₁),
            (sectionSpaceHomEquiv q b₂ Δ[0] (f ≫ (eqToIso (congrArg (sectionSpace q) hb)).hom)).val =
              (sectionSpaceHomEquiv q b₁ Δ[0] f).val := by
          intro _ _ hb _; subst hb; simp
        rw [haux (SSet.opFunctor.map_id (nerve A))]
        exact hv
      have hsec := strictSectionVertexEquiv_parameter q (𝟙 (nerve A).op)
        (SSet.yonedaEquiv.symm (opObjEquiv.symm v) ≫ eSec.hom) (stdSimplex.obj₀Equiv.symm 0)
      have hv0 : (SSet.yonedaEquiv.symm (opObjEquiv.symm v) ≫ eSec.hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm v) := by
        change eSec.hom.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm (opObjEquiv.symm v)).app (op ⦋0⦌) _) = _
        simp
      rw [hv0, sectionSpaceParameterFamily_eq, hcast] at hsec
      rw [hsec, ← Category.assoc, ← Category.assoc]
      have hId : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve A).op) ≫
          (β_ (Δ[0] : SSet.{u + 1}) (nerve A).op).hom) ≫ fst (nerve A).op Δ[0] = 𝟙 (nerve A).op := by
        rw [Category.assoc, braiding_hom_fst, lift_snd]
      rw [hId, Category.id_comp]
    have hBase : SSet.opFunctor.map (𝟙 (nerve A)) = 𝟙 (nerve A).op := SSet.opFunctor.map_id _
    simp only [hEq, hBase, oppositeFullSubcategoryDiagram, SSet.opFunctor.map_comp]
    have hInv : (fullSubcategoryOppositeIso P).inv ≫
        SSet.opFunctor.map (fullSubcategory (nerve A) P).ι =
        (fullSubcategory (nerve A).op Pop).ι := by
      rw [← fullSubcategoryOppositeIso_hom_ι P, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (fullSubcategoryOppositeIso P).inv, hInv]
  have hReplete : (pointwiseRightKanObjects p B).IsClosedUnderIsomorphisms := by
    refine ⟨fun {a b} e ha ↦ ?_⟩
    induction a using SSet.HomotopyCategory.rec with
    | mk a =>
      induction b using SSet.HomotopyCategory.rec with
      | mk b =>
        rw [hObjMatch b]
        rw [hObjMatch a] at ha
        let eOp0 : HomotopyCategory.mk (opObjEquiv.symm b) ≅
            HomotopyCategory.mk (opObjEquiv.symm a) :=
          Iso.unop (eqToIso (homotopyCategoryToOp_obj_mk C a).symm ≪≫
            (homotopyCategoryToOp C).mapIso e ≪≫
            eqToIso (homotopyCategoryToOp_obj_mk C b))
        let eOp : HomotopyCategory.mk (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm b)) ≅
            HomotopyCategory.mk (eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm a)) :=
          (SSet.mapHomotopyCategory eSec.hom).mapIso eOp0
        rw [← hsOpImg] at ha ⊢
        obtain ⟨z, ⟨hz⟩⟩ := ha
        exact ⟨z, ⟨hz.trans eOp.symm⟩⟩
  -- `R` lands in `CB`, and `CB.ι ≫ φB` is a trivial Kan fibration (dual of HTT Prop. 4.3.2.15).
  have hRRange : Subcomplex.range R ≤ CB := by
    refine range_le_fullSubcategory_of_vertices (pointwiseRightKanObjects p B) R fun v ↦ ?_
    rw [hObjMatch]
    have hv : eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm (R.app (op ⦋0⦌) v)) =
        sOp.app (op ⦋0⦌) (eSub.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) := by
      have h1 : opObjEquiv.symm (R.app (op ⦋0⦌) v) = ROp.app (op ⦋0⦌) (opObjEquiv.symm v) := by
        rw [← hROp_eq]; rfl
      rw [h1]
      dsimp only [ROp]
      simp
    rw [hv, ← hsOpImg]
    exact ⟨HomotopyCategory.mk (eSub.hom.app (op ⦋0⦌) (opObjEquiv.symm v)), ⟨Iso.refl _⟩⟩
  let R' : Csub ⟶ (CB : SSet.{u + 1}) := Subcomplex.lift R hRRange
  have hR'ι : R' ≫ CB.ι = R := Subcomplex.lift_ι R hRRange
  have hTrivRes : trivialKanFibrations (CB.ι ≫ φB) := by
    -- Dualize `trivialKanFibrations_pointwiseRestriction Pop q (𝟙 (nerve A).op) hqCat`.
    have hTrivOp := trivialKanFibrations_pointwiseRestriction Pop q (𝟙 (nerve A).op) hqCat
    -- Since `hExt` holds, `commaColimitDiagrams Pop q (𝟙 _)` is `⊤`, so its inclusion is an iso.
    have hTop : commaColimitDiagrams Pop q (𝟙 (nerve A).op) = ⊤ :=
      commaColimitDiagrams_eq_top Pop q (𝟙 (nerve A).op) hExt
    have hIsoComma : IsIso (commaColimitDiagrams Pop q (𝟙 (nerve A).op)).ι := by
      rw [hTop]
      exact inferInstance
    have hTrivOp' : trivialKanFibrations
        ((pointwiseExtensions Pop q (𝟙 (nerve A).op)).ι ≫
          sectionSpaceRestriction (fullSubcategory (nerve A).op Pop).ι q (𝟙 (nerve A).op)) := by
      rw [← pointwiseRestriction_ι]
      exact trivialKanFibrations.comp_mem _ _ hTrivOp (trivialKanFibrations.of_isIso _)
    -- Match `(CB.ι ≫ φB).op` with `pointwiseExtensions.ι ≫ restriction` via `eSec` and `eSub`.
    have hCBMatch : SSet.Subcomplex.range (SSet.opFunctor.map CB.ι ≫ eSec.hom) ≤
        pointwiseExtensions Pop q (𝟙 (nerve A).op) := by
      refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
      obtain ⟨w, rfl⟩ := opObjEquiv.symm.surjective v
      have hw := (mem_fullSubcategory_obj_zero (pointwiseRightKanObjects p B) w.val).1 w.property
      exact (hObjMatch w.val).1 hw
    have hCBMatchInv : SSet.Subcomplex.range
        ((pointwiseExtensions Pop q (𝟙 (nerve A).op)).ι ≫ eSec.inv) ≤
        fullSubcategory C.op (oppositeObjectProperty (pointwiseRightKanObjects p B)) := by
      refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
      have hv := (mem_fullSubcategory_obj_zero _ v.val).1 v.property
      obtain ⟨w, hw⟩ := opObjEquiv.symm.surjective (eSec.inv.app (op ⦋0⦌) v.val)
      change oppositeObjectProperty (pointwiseRightKanObjects p B)
        (HomotopyCategory.mk (eSec.inv.app (op ⦋0⦌) v.val))
      rw [← hw, oppositeObjectProperty_mk, hObjMatch]
      have hvw : eSec.hom.app (op ⦋0⦌) (opObjEquiv.symm w) = v.val := by
        rw [hw]; exact ConcreteCategory.congr_hom (NatTrans.congr_app eSec.inv_hom_id (op ⦋0⦌)) v.val
      rwa [hvw]
    let eCB : (CB : SSet.{u + 1}).op ≅ (pointwiseExtensions Pop q (𝟙 (nerve A).op) : SSet.{u + 1}) :=
      { hom := Subcomplex.lift (SSet.opFunctor.map CB.ι ≫ eSec.hom) hCBMatch
        inv := Subcomplex.lift ((pointwiseExtensions Pop q (𝟙 (nerve A).op)).ι ≫ eSec.inv) hCBMatchInv ≫
          (fullSubcategoryOppositeIso (pointwiseRightKanObjects p B)).inv
        hom_inv_id := by
          have : Mono (SSet.opFunctor.map CB.ι) :=
            inferInstanceAs (Mono (SSet.opEquivalence.{u + 1}.functor.map CB.ι))
          apply (cancel_mono (SSet.opFunctor.map CB.ι)).1
          rw [Category.assoc, Category.assoc, Category.id_comp]
          have h1 : (fullSubcategoryOppositeIso (pointwiseRightKanObjects p B)).inv ≫
              SSet.opFunctor.map CB.ι =
              (fullSubcategory C.op (oppositeObjectProperty (pointwiseRightKanObjects p B))).ι := by
            rw [← fullSubcategoryOppositeIso_hom_ι, Iso.inv_hom_id_assoc]
          rw [h1, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        inv_hom_id := by
          apply (cancel_mono (pointwiseExtensions Pop q (𝟙 (nerve A).op)).ι).1
          rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp, ← Category.assoc,
            Category.assoc (Subcomplex.lift _ _),
            show (fullSubcategoryOppositeIso (pointwiseRightKanObjects p B)).inv ≫
                SSet.opFunctor.map CB.ι =
                (fullSubcategory C.op (oppositeObjectProperty (pointwiseRightKanObjects p B))).ι by
              rw [← fullSubcategoryOppositeIso_hom_ι, Iso.inv_hom_id_assoc],
            Subcomplex.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
    have hSq : eCB.hom ≫ (pointwiseExtensions Pop q (𝟙 (nerve A).op)).ι ≫
          sectionSpaceRestriction (fullSubcategory (nerve A).op Pop).ι q (𝟙 (nerve A).op) =
        SSet.opFunctor.map (CB.ι ≫ φB) ≫ eSub.hom := by
      rw [← Category.assoc, Subcomplex.lift_ι, SSet.opFunctor.map_comp, Category.assoc,
        Category.assoc, hIntertwine]
    have hOpTriv : trivialKanFibrations (SSet.opFunctor.map (CB.ι ≫ φB)) :=
      (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk eCB eSub hSq)).2 hTrivOp'
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hOpTriv ⊢
    intro A₁ B₁ i hi
    let : Mono i := hi
    exact (SSet.opEquivalence.{u + 1}.functor.hasLiftingProperty_iff_of_isEquivalence i _).1
      (hOpTriv _ (inferInstanceAs (Mono (SSet.opEquivalence.{u + 1}.functor.map i))))
  have hR'Sec : R' ≫ (CB.ι ≫ φB) = 𝟙 Csub := by
    rw [← Category.assoc, hR'ι, hRSec]
  have hHom_res_R' : AreHomotopic ((CB.ι ≫ φB) ≫ R') (𝟙 (CB : SSet.{u + 1})) := by
    have hrlp : (monomorphisms SSet.{u + 1}).rlp (CB.ι ≫ φB) :=
      trivialKanFibrations_eq_rlp_monomorphisms ▸ hTrivRes
    obtain ⟨H, h0, h1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hrlp
      (show ((CB.ι ≫ φB) ≫ R') ≫ (CB.ι ≫ φB) = CB.ι ≫ φB by
        rw [Category.assoc, hR'Sec, Category.comp_id (CB.ι ≫ φB)])
      (Category.id_comp (CB.ι ≫ φB))
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H h0 h1)
  have hR'Adj : IsQuasicategoryLeftAdjoint R' (CB.ι ≫ φB) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (hR'Sec ▸ AreHomotopic.refl _) hHom_res_R'
  have hR'Cat : SSet.categoricalEquivalences R' :=
    SSet.categoricalEquivalences.of_postcomp R' (CB.ι ≫ φB)
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTrivRes))
      (hR'Sec.symm ▸ SSet.categoricalEquivalences.id_mem _)
  let L : C ⟶ (CB : SSet.{u + 1}) := φB ≫ R'
  have hLι : L ≫ CB.ι = φB ≫ R := by
    dsimp only [L]
    rw [Category.assoc, hR'ι]
  have hLAdj : IsQuasicategoryLeftAdjoint L CB.ι := by
    have hComp := isQuasicategoryLeftAdjoint_comp φB R' R (CB.ι ≫ φB) hRAdj hR'Adj
    have hRight : AreHomotopic ((CB.ι ≫ φB) ≫ R) CB.ι := by
      rw [← hR'ι, ← Category.assoc]
      simpa only [Category.id_comp] using hHom_res_R'.comp_right CB.ι
    exact hComp.of_areHomotopic_right hRight
  -- Prove `IsLeftExact φB` (finite limits in both section spaces are fiberwise), hence `IsLeftExact L`.
  have hCFin : AdmitsFiniteColimits C.op :=
    hp.isCocartesian.admitsFiniteColimits_op_sectionSpace p
      (fun s ↦ (hp.fiberTopos s).admitsFiniteColimits_op)
  have hφBLeft : IsLeftExact φB := by
    let pB := pullback.snd p ιB
    have hpB : IsToposFibration.{u, u + 1} pB := hp.pullback ιB
    let : InnerFibration pB := hpB.isCartesian.innerFibration
    let : (sectionSpace pB (𝟙 (fullSubcategory (nerve A) P : SSet.{u + 1}))).Quasicategory :=
      quasicategory_sectionSpace_of_innerFibration pB _
    -- Identify `Csub = sectionSpace p (ιB ≫ 𝟙 _)` with `sectionSpace pB (𝟙 _)`.
    let homPull : Csub ⟶ sectionSpace pB (𝟙 (fullSubcategory (nerve A) P : SSet.{u + 1})) :=
      (sectionSpaceHomEquiv pB (𝟙 _) Csub).symm
        ⟨pullback.lift (sectionSpaceHomEquiv p (ιB ≫ 𝟙 _) Csub (𝟙 Csub)).val
            (fst _ Csub) (by
              rw [(sectionSpaceHomEquiv p (ιB ≫ 𝟙 _) Csub (𝟙 Csub)).property,
                Category.comp_id]),
          by rw [pullback.lift_snd, Category.comp_id]⟩
    let invPull : sectionSpace pB (𝟙 (fullSubcategory (nerve A) P : SSet.{u + 1})) ⟶ Csub :=
      (sectionSpaceHomEquiv p (ιB ≫ 𝟙 _) _).symm
        ⟨(sectionSpaceHomEquiv pB (𝟙 _) _ (𝟙 _)).val ≫ pullback.fst p ιB,
          by rw [Category.assoc, pullback.condition,
            ← Category.assoc, (sectionSpaceHomEquiv pB (𝟙 _) _ (𝟙 _)).property,
            Category.comp_id, Category.comp_id]⟩
    let ePull : Csub ≅ sectionSpace pB (𝟙 (fullSubcategory (nerve A) P : SSet.{u + 1})) :=
      { hom := homPull
        inv := invPull
        hom_inv_id := by
          apply (sectionSpaceHomEquiv p (ιB ≫ 𝟙 _) Csub).injective
          apply Subtype.ext
          rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
          have hStep : ((fullSubcategory (nerve A) P).toSSet ◁ homPull) ≫
              (sectionSpaceHomEquiv pB (𝟙 _) _ (𝟙 _)).val =
              (sectionSpaceHomEquiv pB (𝟙 _) Csub homPull).val := by
            rw [← sectionSpaceHomEquiv_comp_parameter, Category.comp_id homPull]
          rw [hStep]
          dsimp only [homPull]
          rw [Equiv.apply_symm_apply, pullback.lift_fst]
        inv_hom_id := by
          apply (sectionSpaceHomEquiv pB (𝟙 _) _).injective
          apply Subtype.ext
          rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
              Category.comp_id invPull]
            dsimp only [invPull]
            rw [Equiv.apply_symm_apply]
          · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst,
              (sectionSpaceHomEquiv pB (𝟙 _) _ (𝟙 _)).property, Category.comp_id] }
    have hCompLeft : IsLeftExact (φB ≫ ePull.hom) := by
      refine (isLeftExact_iff_preservesFiniteLimitDiagrams hCFin _).2 fun J _ qLim hqLim ↦ ?_
      refine (hpB.isCocartesian.isLimitDiagram_sectionSpace_iff pB (qLim ≫ φB ≫ ePull.hom) fun s ↦
        admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (hpB.fiberTopos s).admitsFiniteColimits_op J _).2 fun s ↦ ?_
      have hEvEq : (φB ≫ ePull.hom) ≫ strictFiberSectionEvaluation pB s ≫
          (strictFiberPullbackIso p ιB s).hom =
          strictFiberSectionEvaluation p (ιB.app (op ⦋0⦌) s) := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, Category.assoc, strictFiberPullbackIso_hom_fst,
            ← Category.assoc (strictFiberSectionEvaluation pB s), ← Category.assoc ePull.hom,
            ← Category.assoc φB, comp_strictFiberSectionEvaluation_fst,
            ← Category.id_comp (strictFiberSectionEvaluation p _),
            Category.assoc (𝟙 C), comp_strictFiberSectionEvaluation_fst]
          dsimp only [ePull, homPull]
          rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst,
            ← Category.assoc, show φB ≫ lift (SSet.const s) (𝟙 Csub) =
              lift (SSet.const s) (𝟙 C) ≫ ((fullSubcategory (nerve A) P).toSSet ◁ φB) from by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, SSet.comp_const]
              · rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
                  Category.comp_id φB, Category.id_comp],
            Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id φB,
            ← Category.id_comp φB]
          dsimp only [φB]
          rw [sectionSpaceHomEquiv_comp_restriction, ← Category.assoc]
          refine congrArg (· ≫ (sectionSpaceHomEquiv p (𝟙 (nerve A)) C (𝟙 C)).val) ?_
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hEvLim : IsLimitDiagram (qLim ≫ strictFiberSectionEvaluation p (ιB.app (op ⦋0⦌) s)) :=
        (hp.isCocartesian.isLimitDiagram_sectionSpace_iff p qLim fun t ↦
          admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
            (hp.fiberTopos t).admitsFiniteColimits_op J _).1 hqLim (ιB.app (op ⦋0⦌) s)
      rw [← hEvEq, ← Category.assoc, ← Category.assoc] at hEvLim
      let : (pullback pB (SSet.const (X := (Δ[0] : SSet.{u + 1})) s)).Quasicategory :=
        (hpB.fiberTopos s).quasicategory
      let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (ιB.app (op ⦋0⦌) s))).Quasicategory :=
        (hp.fiberTopos _).quasicategory
      exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberPullbackIso p ιB s).hom)
        _).1 hEvLim
    have hInvLeft : IsLeftExact ePull.inv := by
      let : IsIso ePull.inv := Iso.isIso_inv ePull
      exact isLeftExact_of_isIso' ePull.inv
    have hEq : φB = (φB ≫ ePull.hom) ≫ ePull.inv := by simp
    rw [hEq]
    exact hCompLeft.comp hInvLeft
  have hR'Left : IsLeftExact R' :=
    isLeftExact_of_categoricalEquivalences' hR'Cat
  exact ⟨hReplete, R, L, hRAdj, hRSec, hLι, hLAdj, hφBLeft.comp hR'Left⟩

end

end HigherToposTheory.FilteredToposCartesianSections
