module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter7.FrameSheafTopos
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PosetRestrictionAdjoint
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
# Generators of the ∞-category of sheaves on a space

Let `B` be a set of open subsets of `X` such that `F(U)` is the limit of `F` over the members of `B`
contained in `U`, for every sheaf of spaces `F` and every open subset `U`. This holds if `B` is a
basis closed under binary intersections, and also if every point of `X` has a finite open
neighbourhood and `B` consists of the smallest open neighbourhoods of the points. We show that
`Shv(X)` is generated under small colimits by objects `h_U` with `U` in `B`, where
`π₀ Map(h_U, F) = π₀ F(U)`.

The restriction of sheaves to presheaves on `B` is fully faithful by [HTT Proposition
4.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302), and it has a left adjoint: the
left Kan extension from `B` to all open subsets, followed by sheafification. The objects `h_U` are
the images of the representable presheaves on `B`, which generate the presheaves by [HTT Corollary
5.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=346).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

private theorem mapHomotopyCategory_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem fullyFaithful_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : Nonempty (mapHomotopyCategory f).FullyFaithful)
    (hg : Nonempty (mapHomotopyCategory g).FullyFaithful) :
    Nonempty (mapHomotopyCategory (f ≫ g)).FullyFaithful := by
  rw [mapHomotopyCategory_comp]
  exact hf.elim fun hf ↦ hg.elim fun hg ↦ ⟨hf.comp hg⟩

private theorem fullyFaithful_of_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Nonempty (mapHomotopyCategory (f ≫ g)).FullyFaithful)
    (hg : Nonempty (mapHomotopyCategory g).FullyFaithful) :
    Nonempty (mapHomotopyCategory f).FullyFaithful := by
  rw [mapHomotopyCategory_comp] at h
  obtain ⟨h⟩ := h
  obtain ⟨hg⟩ := hg
  have := hg.faithful
  exact ⟨CategoryTheory.Functor.FullyFaithful.ofCompFaithful (G := mapHomotopyCategory g) h⟩

private theorem fullyFaithful_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    Nonempty (mapHomotopyCategory f).FullyFaithful := by
  have h (D : SSet.{u}) : mapHomotopyCategory (𝟙 D) = 𝟭 _ :=
    congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_id D)
  have h₁ := (mapHomotopyCategory_comp f (inv f)).symm.trans
    ((congrArg mapHomotopyCategory (IsIso.hom_inv_id f)).trans (h A))
  have h₂ := (mapHomotopyCategory_comp (inv f) f).symm.trans
    ((congrArg mapHomotopyCategory (IsIso.inv_hom_id f)).trans (h B))
  exact ⟨(CategoryTheory.Equivalence.mk (mapHomotopyCategory f) (mapHomotopyCategory (inv f))
    (eqToIso h₁.symm) (eqToIso h₂)).fullyFaithfulFunctor⟩

private theorem fullyFaithful_pre_iso {A B : SSet.{u}} (e : A ≅ B) (C : SSet.{u}) :
    Nonempty (mapHomotopyCategory ((pre e.hom).app C)).FullyFaithful :=
  have : IsIso ((pre e.hom).app C) := ⟨(pre e.inv).app C, by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]⟩
  fullyFaithful_of_isIso _

section Poset

variable {P : Type (u + 1)} [PartialOrder P]

/-- Let `T` be a full subcategory of the presheaves of spaces on `P` which consists of right Kan
extensions from a full subcategory `Q`. Then restriction to `Q` is fully faithful on `T`. -/
private theorem fullyFaithful_restriction_of_le
    {T : ObjectProperty ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).HomotopyCategory}
    {Q : ObjectProperty (nerve Pᵒᵖ).HomotopyCategory}
    (hle : fullSubcategory _ T ≤ pointwiseRightExtensions (nerve Pᵒᵖ) Q spaces.{u}) :
    Nonempty (mapHomotopyCategory ((fullSubcategory _ T).ι ≫
      (pre (fullSubcategory (nerve Pᵒᵖ) Q).ι).app spaces.{u})).FullyFaithful := by
  let N := nerve Pᵒᵖ
  let : ((ihom N).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory N Q : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hR : (fullSubcategory _ T).ι ≫ (pre (fullSubcategory (nerve Pᵒᵖ) Q).ι).app spaces.{u} =
      Subcomplex.homOfLE hle ≫ pointwiseRightRestriction N Q spaces.{u} ≫
        (commaLimitDiagrams N Q spaces.{u}).ι := by
    rw [pointwiseRightRestriction_ι, ← Category.assoc, Subcomplex.homOfLE_ι]
  have h₁ : Nonempty (mapHomotopyCategory (Subcomplex.homOfLE hle)).FullyFaithful :=
    fullyFaithful_of_comp (g := (pointwiseRightExtensions N Q spaces.{u}).ι)
      (by rw [Subcomplex.homOfLE_ι]; exact (isFullyFaithful_fullSubcategory_ι T).ordinary)
      (isFullyFaithful_fullSubcategory_ι _).ordinary
  rw [hR]
  exact fullyFaithful_comp h₁ (fullyFaithful_comp
    (fullyFaithful_homotopyCategory_of_trivialKanFibrations _
      (trivialKanFibrations_pointwiseRightRestriction N Q spaces.{u}))
    (isFullyFaithful_fullSubcategory_ι _).ordinary)

/-- **Restriction to a subset is fully faithful.** Let `T` be a full subcategory of the presheaves
of spaces on `P` and `B` a subset of `P`. Suppose that for `F` in `T` and `p` in `P` the value
`F(p)` is the limit of `F` over the elements of `B` below `p`. Then restriction to `B` is fully
faithful on `T`. -/
private theorem fullyFaithful_restriction
    (T : ObjectProperty ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).HomotopyCategory) (B : Set P)
    (hB : ∀ F : nerve Pᵒᵖ ⟶ spaces.{u}, T (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) →
      ∀ p, IsLimitDiagram (posetCone (· ∈ B) p ≫ F)) :
    Nonempty (mapHomotopyCategory ((fullSubcategory _ T).ι ≫
      (pre (nerveMap (posetSubIncl (· ∈ B)))).app spaces.{u})).FullyFaithful := by
  let N := nerve Pᵒᵖ
  let Q := posetObjProp (fun p : P ↦ p ∈ B)
  have hle : fullSubcategory _ T ≤ pointwiseRightExtensions N Q spaces.{u} := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    let F := (functionSpaceVertexEquiv N spaces.{u}).symm
      (((ihom N).obj spaces.{u}).map v.op x)
    have hF := hB F (by rw [Equiv.apply_symm_apply]; exact hx v)
    change IsPointwiseRightKanExtension Q ((fullSubcategory N Q).ι ≫ F) F
    rw [isPointwiseRightKanExtension_iff]
    refine ⟨rfl, fun x ↦ ?_⟩
    obtain ⟨p, rfl⟩ := nerveVertex_surjective x
    exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone _ F p.unop).2 (hF p.unop)
  have h : (pre (nerveMap (posetSubIncl (· ∈ B)))).app spaces.{u} =
      (pre (fullSubcategory N Q).ι).app spaces.{u} ≫
        (pre (posetFullIso (P := P) (· ∈ B)).hom).app spaces.{u} := by
    rw [← NatTrans.comp_app, ← pre_map, posetFullIso_hom_ι]
  rw [h, ← Category.assoc]
  exact fullyFaithful_comp (fullyFaithful_restriction_of_le hle) (fullyFaithful_pre_iso _ _)

/-- The nerve of a small partially ordered set, replaced by a simplicial set in the smaller
universe. -/
private noncomputable def nerveShrinkIso (Q : Type (u + 1)) [PartialOrder Q] [Small.{u} Q] :
    nerve Qᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Shrink.{u} Q)).op :=
  nerveOpLiftIso (orderIsoShrink Q) ≪≫ (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso _)

private theorem nerveShrinkIso_inv_vertex {Q : Type (u + 1)} [PartialOrder Q] [Small.{u} Q]
    (q : Shrink.{u} Q) : (nerveShrinkIso Q).inv.app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveEquiv.symm q)) =
        posetOpVertex ((orderIsoShrink Q).symm q) :=
  ComposableArrows.ext₀ rfl

/-- **Generators of a localization of presheaves.** Let `T` be a full subcategory of the presheaves
of spaces on a small partially ordered set `P`, whose inclusion has a left adjoint. Let `B` be a
subset of `P` such that `F(p)` is the limit of `F` over the elements of `B` below `p`, for `F` in
`T` and `p` in `P`. Then `T` is generated under small colimits by objects which corepresent the
functors `F ↦ π₀ F(b)` with `b` in `B`. -/
theorem exists_generators_of_leftAdjoint_ι [Small.{u} P]
    (T : ObjectProperty ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).HomotopyCategory)
    {L : (ihom (nerve Pᵒᵖ)).obj spaces.{u} ⟶ (fullSubcategory _ T : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory _ T).ι) (B : Set P)
    (hB : ∀ F : nerve Pᵒᵖ ⟶ spaces.{u}, T (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) →
      ∀ p, IsLimitDiagram (posetCone (· ∈ B) p ≫ F)) :
    ∃ h : B → (fullSubcategory _ T : SSet.{u + 1}) _⦋0⦌,
      GeneratesUnderSmallColimits.{u} (Set.range h) ∧ ∀ b, Nonempty
        ((mapHomotopyCategory ((fullSubcategory _ T).ι ≫
          evalAtVertex (posetOpVertex b.1) spaces.{u}) ⋙
            spacesπ₀).CorepresentableBy (HomotopyCategory.mk (h b))) := by
  let A : SSet.{u} := nerve (Shrink.{u} B)
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Bᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let e : printedPresheaves A ≅ (ihom (nerve Bᵒᵖ)).obj spaces.{u} :=
    (internalHom.mapIso (nerveShrinkIso B).op).app spaces.{u}
  obtain ⟨E, hE⟩ := exists_leftAdjoint_pre_nerveMap
    (⟨Subtype.val, fun _ _ h ↦ h⟩ : B →o P) (fun _ _ h ↦ h) (D := spaces.{u})
    fun d ↦ exists_colimitDiagram_spaces d
  let r := (pre (nerveMap (posetSubIncl (· ∈ B)))).app spaces.{u}
  let R := ((fullSubcategory _ T).ι ≫ r) ≫ e.inv
  have hER : IsQuasicategoryLeftAdjoint (e.hom ≫ E ≫ L) R := by
    have : ((fullSubcategory _ T : SSet.{u + 1})).Quasicategory := hL.choose.targetQuasicategory
    exact (isQuasicategoryLeftAdjoint_comp _ _ _ _ hE hL).of_endpointIso e (Iso.refl _) (by simp)
      (by rw [Category.assoc, e.inv_hom_id, Category.comp_id]; exact Category.id_comp _)
  obtain ⟨hR⟩ := fullyFaithful_comp (fullyFaithful_restriction T B hB)
    (fullyFaithful_of_isIso e.inv)
  have := hR.full
  have := hR.faithful
  obtain ⟨adj⟩ := hER.nonempty_adjunction
  let v (b : B) : A _⦋0⦌ := nerveEquiv.symm (orderIsoShrink B b)
  let y (b : B) : (printedPresheaves A) _⦋0⦌ := printedYonedaVertex (v b)
  refine ⟨fun b ↦ (e.hom ≫ E ≫ L).app (op ⦋0⦌) (y b), ?_, fun b ↦ ?_⟩
  · have h : Set.range y =
        Set.range ((printedYonedaEmbedding A).app (op ⦋0⦌)) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun b ↦ ⟨_, rfl⟩)
        (Set.range_subset_iff.2 fun ⟨a⟩ ↦ ?_)
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective a
      exact ⟨(orderIsoShrink B).symm b, congrArg (fun c ↦ printedYonedaVertex (A := A)
        (nerveEquiv.symm c)) ((orderIsoShrink B).apply_symm_apply b)⟩
    have hg := (h ▸ printedYonedaEmbedding_generatesUnderSmallColimits A :
      GeneratesUnderSmallColimits.{u} (Set.range y)).image_leftAdjoint hER
    rwa [← Set.range_comp] at hg
  · obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex
      (A := A) (v b)
    let ev := evalAtVertex (printedYonedaEvaluationVertex (A := A) (v b))
      spaces.{u}
    let Z : (mapHomotopyCategory R ⋙ mapHomotopyCategory ev ⋙ spacesπ₀).CorepresentableBy
        ((mapHomotopyCategory (e.hom ≫ E ≫ L)).obj (HomotopyCategory.mk (y b))) :=
      { homEquiv {F} := (adj.homEquiv _ F).trans Y.homEquiv
        homEquiv_comp g f := by
          refine (congrArg Y.homEquiv (adj.homEquiv_naturality_right f g)).trans ?_
          exact Y.homEquiv_comp _ _ }
    have hev : R ≫ ev = (fullSubcategory _ T).ι ≫
        evalAtVertex (posetOpVertex b.1) spaces.{u} := by
      have h : e.inv ≫ ev = evalAtVertex (posetOpVertex b) spaces.{u} := by
        refine (pre_app_comp_evalAtVertex _ _ _).trans ?_
        exact congrArg (evalAtVertex · spaces.{u}) ((nerveShrinkIso_inv_vertex _).trans
          (congrArg posetOpVertex ((orderIsoShrink B).symm_apply_apply b)))
      rw [Category.assoc, h, Category.assoc, pre_app_comp_evalAtVertex]
      exact congrArg (fun v ↦ _ ≫ evalAtVertex v spaces.{u}) (ComposableArrows.ext₀ rfl)
    refine ⟨Z.ofIso (eqToIso ?_)⟩
    rw [← hev]
    exact congrArg (· ⋙ spacesπ₀)
      (congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp R ev)).symm

end Poset

/-- **Generators of `Shv(X)`.** Let `B` be a set of open subsets of a small space `X` such that, for
every sheaf of spaces `F`, the value `F(U)` is the limit of `F` over the members of `B` contained in
`U`. Then `Shv(X)` is generated under small colimits by objects `h V` with `V` in `B`, such that
morphisms from `h V` to a sheaf `F` in the homotopy category are the path components of `F(V)`. -/
theorem exists_generators_sheavesOfSpace {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (B : Set (Opens X)) (hB : ∀ F : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}, IsSheaf F →
      ∀ U, IsLimitDiagram (posetCone (· ∈ B) U ≫ F)) :
    ∃ h : B → (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      GeneratesUnderSmallColimits.{u} (Set.range h) ∧ ∀ V, Nonempty
        ((mapHomotopyCategory (sheafEvaluation spaces.{u} V.1) ⋙
          spacesπ₀).CorepresentableBy (HomotopyCategory.mk (h V))) := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have hL : ∃ L : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
        IsQuasicategoryLeftAdjoint L (sheavesOfSpace X spaces.{u}).ι := by
    rw [sheavesOfSpace, sheafObjects_eq_latticeSheafObjects]
    exact (exists_leftAdjoint_latticeSheafObjects_ι (Opens X)).imp fun _ h ↦ h.1
  obtain ⟨L, hL⟩ := hL
  exact exists_generators_of_leftAdjoint_ι (sheafObjects X spaces.{u}) hL B fun F hF ↦
    hB F ((mem_sheavesOfSpace_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF))

end HigherToposTheory
