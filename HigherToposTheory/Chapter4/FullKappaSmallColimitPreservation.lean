module

public import HigherToposTheory.Chapter4.FullKappaSmallColimits
public import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.UndercategoryVertexChange
import LeanFormalizations.Quasicategories.CardinalSmallness

/-!
# Preservation of all κ-small colimits

[HTT Proposition 4.4.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=315),
April 9, 2017, printed p. 297. Lift the given colimit cone to the decomposition of the
skeletal diagram. Its sequential restriction is a colimit by Corollary 4.2.3.10.
Postcomposition preserves each stage colimit and the restriction to the one-dimensional
cofinal Nat spine. The same comparison in the target then gives preservation of the
original cone.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits IsKappaSmall)
open scoped Cardinal Simplicial

universe u v

namespace HigherToposTheory

namespace DiagramDecomposition

variable {K C : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

private theorem restriction_vertex {A B : SSet.{u}} {q : B ⟶ C} (k : A ⟶ B)
    {p : A ⟶ C} (hp : k ≫ q = p) (x : (simplicialUndercategory q) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv p
      ((simplicialUndercategoryChange q k (𝟙 C) (by rw [Category.comp_id, hp])).app
        (op ⦋0⦌) x)).val =
      simplicialRightConeFunctor.map k ≫ (simplicialUndercategoryVertexEquiv q x).val := by
  rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id]
  rfl

/-- Lift the given cone on the prefix through the actual prefix restriction.
The resulting cone extends the same decomposition diagram. -/
theorem exists_cone_over_prefix [C.Quasicategory]
    (q : decompositionSSet F ⟶ C) (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q))
    (c : simplicialRightCone K ⟶ C)
    (hp : prefixInclusion F ≫ q = simplicialRightConeDiagram.app K ≫ c) :
    ∃ b : simplicialRightCone (decompositionSSet F) ⟶ C,
      simplicialRightConeDiagram.app (decompositionSSet F) ≫ b = q ∧
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ b = c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hPrefix : trivialKanFibrations (prefixUndercategoryRestriction F p q hp) :=
    trivialKanFibrations_decompositionRestrict F p q hp hc
  obtain ⟨y, hy⟩ := trivialKanFibrations_surjective_zero hPrefix x
  let b := simplicialUndercategoryVertexEquiv q y
  refine ⟨b.val, b.property, ?_⟩
  have h := restriction_vertex (prefixInclusion F) hp y
  change (simplicialUndercategoryVertexEquiv p
    ((prefixUndercategoryRestriction F p q hp).app (op ⦋0⦌) y)).val = _ at h
  have hx : (simplicialUndercategoryVertexEquiv p x).val = c := by
    dsimp only [x]
    rw [Equiv.apply_symm_apply]
  exact h.symm.trans
    ((congrArg (fun w ↦ (simplicialUndercategoryVertexEquiv p w).val) hy).trans hx)

/-- The prefix and nerve restrictions of the same cone are colimits together.
This is the actual-cone comparison given by the two trivial Kan fibrations of
HTT Corollary 4.2.3.10. -/
theorem isColimitDiagram_prefix_iff_nerve [C.Quasicategory]
    (q : decompositionSSet F ⟶ C) (hc : ∀ i, IsColimitDiagram (coneMap F i ≫ q))
    (hn : IsRightAnodyne (nerveInclusion F))
    (b : simplicialRightCone (decompositionSSet F) ⟶ C)
    (hb : simplicialRightConeDiagram.app (decompositionSSet F) ≫ b = q) :
    IsColimitDiagram (simplicialRightConeFunctor.map (prefixInclusion F) ≫ b) ↔
      IsColimitDiagram (simplicialRightConeFunctor.map (nerveInclusion F) ≫ b) := by
  let p := prefixInclusion F ≫ q
  let s := nerveInclusion F ≫ q
  let y := (simplicialUndercategoryVertexEquiv q).symm ⟨b, hb⟩
  let x := (prefixUndercategoryRestriction F p q rfl).app (op ⦋0⦌) y
  let z := (nerveUndercategoryRestriction F q).app (op ⦋0⦌) y
  have hx : (simplicialUndercategoryVertexEquiv p x).val =
      simplicialRightConeFunctor.map (prefixInclusion F) ≫ b := by
    rw [show b = (simplicialUndercategoryVertexEquiv q y).val by
      simp only [y, Equiv.apply_symm_apply]]
    exact restriction_vertex (prefixInclusion F) rfl y
  have hz : (simplicialUndercategoryVertexEquiv s z).val =
      simplicialRightConeFunctor.map (nerveInclusion F) ≫ b := by
    rw [show b = (simplicialUndercategoryVertexEquiv q y).val by
      simp only [y, Equiv.apply_symm_apply]]
    exact restriction_vertex (nerveInclusion F) rfl y
  obtain ⟨hPrefix, hNerve⟩ := isHInitial_colimitComparison_iff F p q rfl hc hn y
  calc
    IsColimitDiagram (simplicialRightConeFunctor.map (prefixInclusion F) ≫ b) ↔
        SimplicialMap.IsHInitial x :=
      (congrArg (IsColimitDiagram (K := K)) hx).symm.to_iff.trans
        ((isInfinityColimit_iff_isColimitDiagram p x).symm.trans
          (isInfinityColimit_iff_isHInitial p x))
    _ ↔ SimplicialMap.IsHInitial z := hPrefix.symm.trans hNerve
    _ ↔ IsColimitDiagram (simplicialRightConeFunctor.map (nerveInclusion F) ≫ b) :=
      (isInfinityColimit_iff_isHInitial s z).symm.trans
        ((isInfinityColimit_iff_isColimitDiagram s z).trans
          (congrArg (IsColimitDiagram (K := nerve I)) hz).to_iff)

end DiagramDecomposition

open DiagramDecomposition

/-- The preservation tests imply preservation of every actual `κ`-small colimit
diagram. The cardinal bound is independent of the simplicial universe. -/
theorem isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts
    {C D : SSet.{u}} [D.Quasicategory] {κ : Cardinal.{v}} (hC : IsKappaClosed C κ)
    {f : C ⟶ D} (hfPush : PreservesPushouts f) (hfC : PreservesKappaSmallCoproducts f κ)
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ f) := by
  let := hC.quasicategory
  have hPush : AdmitsPushouts C := fun p ↦ hC.exists_colimitDiagram
    (hasCardinalLT_of_finite _ κ hC.isRegular.aleph0_le) p
  have hCoproducts : AdmitsKappaSmallCoproducts C κ := fun A hA X ↦
    hC.exists_colimit (hasCardinalLT_discreteNerve_nonDegenerate hA) (discreteDiagram X)
  rcases le_or_gt κ ℵ₀ with hκ | hκ
  · let : K.Finite := ⟨(hasCardinalLT_aleph0_iff K.N).1 (hK.of_le hκ)⟩
    obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
    exact isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT
      hPush hCoproducts hfPush hfC hK d c hc
  let F := natSkeletalDiagram K
  let p := simplicialRightConeDiagram.app K ≫ c
  have hSmall (i : ULift.{u} ℕ) : HasCardinalLT (F.obj i).left.N κ :=
    IsKappaSmall.subcomplex hK (natSkeleta K i)
  have hStages (i : ULift.{u} ℕ) := hC.exists_colimitDiagram (hSmall i) ((F.obj i).hom ≫ p)
  choose stage hStage hColimit using hStages
  obtain ⟨q, hPrefix, hConeMap⟩ := exists_decomposition_extension F p stage hStage hColimit
  have hq (i : ULift.{u} ℕ) : IsColimitDiagram (coneMap F i ≫ q) := hConeMap i ▸ hColimit i
  have hqImage (i : ULift.{u} ℕ) : IsColimitDiagram (coneMap F i ≫ (q ≫ f)) := by
    let : (F.obj i).left.HasDimensionLT (i.down + 1) := hasDimensionLT_skeleton K _
    have hImage := isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT
      hPush hCoproducts hfPush hfC (hSmall i) (i.down + 1) (stage i) (hColimit i)
    have hStageImage : coneMap F i ≫ (q ≫ f) = stage i ≫ f :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (hConeMap i))
    exact (congrArg (IsColimitDiagram (K := (F.obj i).left)) hStageImage).mpr hImage
  obtain ⟨b, hb, hbc⟩ := exists_cone_over_prefix F q hq c hPrefix
  have hn := isRightAnodyne_nerveInclusion_natSkeletalDiagram K
  let e := simplicialRightConeFunctor.map (nerveInclusion F) ≫ b
  have he : IsColimitDiagram e :=
    (isColimitDiagram_prefix_iff_nerve F q hq hn b hb).1 (hbc.symm ▸ hc)
  have hSpine : IsColimitDiagram (simplicialRightConeFunctor.map natSpine.ι ≫ e) :=
    (isCofinal_natSpine_ι.isColimitDiagram_reindex_iff e).2 he
  have hSpineImage := isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT
    hPush hCoproducts hfPush hfC (hasCardinalLT_natSpine hκ) 2 _ hSpine
  have heImage : IsColimitDiagram (e ≫ f) :=
    (isCofinal_natSpine_ι.isColimitDiagram_reindex_iff (e ≫ f)).1
      ((congrArg (IsColimitDiagram (K := (natSpine : SSet.{u})))
        (Category.assoc (simplicialRightConeFunctor.map natSpine.ι) e f)).mp hSpineImage)
  have hbcImage : simplicialRightConeFunctor.map (prefixInclusion F) ≫ (b ≫ f) = c ≫ f := by
    rw [← Category.assoc, hbc]
  refine (congrArg (IsColimitDiagram (K := K)) hbcImage).mp
    ((isColimitDiagram_prefix_iff_nerve F (q ≫ f) hqImage hn (b ≫ f)
      (by rw [← Category.assoc, hb])).2 ?_)
  exact (congrArg (IsColimitDiagram (K := nerve (ULift.{u} ℕ)))
    (Category.assoc (simplicialRightConeFunctor.map (nerveInclusion F)) b f)).mp heImage

/-- **HTT Proposition 4.4.2.7.** For a regular cardinal `κ`, a functor from a
quasicategory admitting `κ`-small colimits preserves those colimits exactly when
it preserves pushout squares and `κ`-small coproducts. -/
theorem preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts
    {C D : SSet.{u}} [D.Quasicategory] {κ : Cardinal.{v}} (hC : IsKappaClosed C κ)
    (f : C ⟶ D) :
    PreservesKappaSmallColimits f κ ↔ PreservesPushouts f ∧ PreservesKappaSmallCoproducts f κ := by
  constructor
  · intro hf
    exact ⟨preservesPushouts_of_preservesKappaSmallColimits hf hC.isRegular.aleph0_le,
      fun _ hA _ c ↦ isCoproductDiagram_postcomp_of_preservesKappaSmallColimits hf hA c⟩
  · rintro ⟨hfPush, hfC⟩ K hK p c hc
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌))).2 c
    have hb := (isInfinityColimit_iff_isColimitCocone p b).2 hc
    have hi := isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts hC hfPush hfC hK _
      ((isInfinityColimit_iff_isColimitDiagram p b).1 hb)
    let bImage := (simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) b
    have hbImage : IsInfinityColimit (p ≫ f) bImage := by
      rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    have hMap := ConcreteCategory.congr_hom
      (congr_app (simplicialUndercategoryIsoShared_postcomp p f) (op ⦋0⦌)) b
    exact hMap ▸ (isInfinityColimit_iff_isColimitCocone (p ≫ f) bImage).1 hbImage

end HigherToposTheory
