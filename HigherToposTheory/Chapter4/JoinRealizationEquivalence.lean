/-
The earlier mixed-simplex argument (now replaced by public endpoint uniqueness) used
private helpers from
LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean at
add9228c0df77a23adcc9653d123929c556bdde1, following the block-factorization argument in
`respectsPure_splice` of LeanFormalizations/Quasicategories/SimplicialJoinRecognition.lean.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.CoherentRealizationJoin
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.FatJoinGeneral

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.JoinEndpointAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Join categorical equivalences and coherent realization of joins

[HTT Corollaries 4.2.1.3 and 4.2.1.4, April 9, 2017, printed pp. 240–241](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=258).

## Contents

- **Corollary 4.2.1.3** (`isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence`):
  For categorical equivalences `f : S ⟶ T` and `g : S' ⟶ T'` of simplicial sets in the sense of
  HTT Definition 1.1.5.14 (`SimplicialMap.IsCategoricalEquivalence`), the induced map
  `S ⋆ S' ⟶ T ⋆ T'` is a categorical equivalence. Uses the full equivalence of HTT Proposition
  2.2.5.8 (`SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences`) together with
  `isCategoricalEquivalence_simplicialJoin_map`.
- **Corollary 4.2.1.4** (`isEquivalence_coherentRealizationJoinComparison`, together with
  `isFullyFaithful_coherentRealizationJoinComparison`,
  `isEssentiallySurjective_coherentRealizationJoinComparison`, and the CG-realized equivalence
  `isGeometricEquivalence_coherentRealizationJoinComparison`):
  For arbitrary simplicial sets `X` and `Y`, the canonical comparison
  `coherentRealizationJoinComparison X Y : C[X ⋆ Y] ⟶ C[X] ⋆ C[Y]` is an equivalence of
  simplicial categories. Following Lurie's proof, Corollary 4.2.1.3 and quasicategory replacement
  reduce to the case where `X` and `Y` are quasicategories. In that case `X ⋆ Y` is a
  quasicategory (`quasicategory_simplicialJoin`), the two pure blocks and backward homs are
  isomorphisms (`coherentRealizationJoinFull`, `coherentRealizationJoinBackward`), and each
  forward hom `C[X ⋆ Y](x, y)` is weakly equivalent via Proposition 2.2.4.1
  (`forall_simplicialGeometricWeakEquivalences_rightMappingComparison`) to the right mapping space
  `Hom^R_{X ⋆ Y}(x, y)`, which is terminal (`isTerminal_rightMappingSpace_simplicialJoin`).

All simplicial sets live in a single universe `u`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents (componentFunctor of)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: HTT Corollary 4.2.1.3 -/

/-- **HTT Corollary 4.2.1.3.** Let `f : S ⟶ T` and `g : S' ⟶ T'` be categorical equivalences of
simplicial sets (Definition 1.1.5.14). Then the induced map `S ⋆ S' ⟶ T ⋆ T'` on simplicial joins
is a categorical equivalence. -/
theorem isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence
    {S T S' T' : SSet.{u}} {f : S ⟶ T} {g : S' ⟶ T'}
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (simplicialJoinBifunctor.map (f ×ₘ g)) :=
  isCategoricalEquivalence_simplicialJoin_map
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1 hf)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences g).1 hg)

/-! ### Section 2: Enriched join preserves equivalences of simplicial categories -/

/-- The simplicial category join bifunctor preserves full faithfulness of simplicial functors. -/
theorem isFullyFaithful_simplicialCategoryJoin_map
    {C C' D D' : SmallSimplicialCategory.{u}} {F : C ⟶ C'} {G : D ⟶ D'}
    (hF : SimplicialFunctor.IsFullyFaithful F) (hG : SimplicialFunctor.IsFullyFaithful G) :
    SimplicialFunctor.IsFullyFaithful
      (simplicialCategoryJoinBifunctor.map (F ×ₘ G)) := by
  rintro (a | b) (a' | b')
  · change IsIso (simplicialGeometricWeakEquivalences.Q.map (F.map a a' ≫ 𝟙 _))
    rw [Category.comp_id]
    exact hF a a'
  · have hIso : IsIso ((simplicialCategoryJoinBifunctor.map (F ×ₘ G)).map
        (EnrichedJoin.left a) (EnrichedJoin.right b')) :=
      isIso_of_isTerminal (EnrichedJoin.simplicialPresentation.{u} C D |>.forward a b')
        (EnrichedJoin.simplicialPresentation.{u} C' D' |>.forward (F.obj a) (G.obj b')) _
    exact Functor.map_isIso _ _
  · have hIso : IsIso ((simplicialCategoryJoinBifunctor.map (F ×ₘ G)).map
        (EnrichedJoin.right b) (EnrichedJoin.left a')) :=
      isIso_of_isInitial (EnrichedJoin.simplicialPresentation.{u} C D |>.backward b a')
        (EnrichedJoin.simplicialPresentation.{u} C' D' |>.backward (G.obj b) (F.obj a')) _
    exact Functor.map_isIso _ _
  · change IsIso (simplicialGeometricWeakEquivalences.Q.map (G.map b b' ≫ 𝟙 _))
    rw [Category.comp_id]
    exact hG b b'

/-- The simplicial category join bifunctor preserves essential surjectivity of simplicial
functors. -/
theorem isEssentiallySurjective_simplicialCategoryJoin_map
    {C C' D D' : SmallSimplicialCategory.{u}} {F : C ⟶ C'} {G : D ⟶ D'}
    (hF : SimplicialFunctor.IsEssentiallySurjective F)
    (hG : SimplicialFunctor.IsEssentiallySurjective G) :
    SimplicialFunctor.IsEssentiallySurjective
      (simplicialCategoryJoinBifunctor.map (F ×ₘ G)) := by
  constructor
  rintro (a' | b')
  · obtain ⟨a, ⟨e⟩⟩ := hF.mem_essImage (of.{u} a')
    refine ⟨of.{u} (EnrichedJoin.left (a : C)), ⟨?_⟩⟩
    exact (componentFunctor (simplicialCategoryJoinInl C' D')).mapIso e
  · obtain ⟨b, ⟨e⟩⟩ := hG.mem_essImage (of.{u} b')
    refine ⟨of.{u} (EnrichedJoin.right (b : D)), ⟨?_⟩⟩
    exact (componentFunctor (simplicialCategoryJoinInr C' D')).mapIso e

/-- The simplicial category join bifunctor preserves geometric equivalences of simplicial
categories. -/
theorem isEquivalence_simplicialCategoryJoin_map
    {C C' D D' : SmallSimplicialCategory.{u}} {F : C ⟶ C'} {G : D ⟶ D'}
    (hF : EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor F))
    (hG : EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor G)) :
    EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor (simplicialCategoryJoinBifunctor.map (F ×ₘ G))) := by
  rw [SimplicialFunctor.isGeometricEquivalence_iff] at hF hG ⊢
  exact ⟨isFullyFaithful_simplicialCategoryJoin_map hF.1 hG.1,
    isEssentiallySurjective_simplicialCategoryJoin_map hF.2 hG.2⟩

/-! ### Section 3: Cross-block right mapping spaces of a join are terminal -/

/-- A map out of a join of standard simplices that carries each block to the corresponding
summand is the join of its restrictions. First determine the map to Δ[1] on the two blocks. -/
private theorem eq_join_map_of_blocks {X Y : SSet.{u}} {p q : ℕ}
    (f : Δ[p] ⟶ X) (g : Δ[q] ⟶ Y)
    (a : LeanFormalizations.Quasicategories.simplicialJoin Δ[p] Δ[q] ⟶
      LeanFormalizations.Quasicategories.simplicialJoin X Y)
    (hl : LeanFormalizations.Quasicategories.simplicialJoinInl Δ[p] Δ[q] ≫ a =
      f ≫ LeanFormalizations.Quasicategories.simplicialJoinInl X Y)
    (hr : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[p] Δ[q] ≫ a =
      g ≫ LeanFormalizations.Quasicategories.simplicialJoinInr X Y) :
    a = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g) := by
  refine JoinEndpoint.hom_ext_of_endpointPullbacks _ _ _
    (isPullback_simplicialJoinInl_color Δ[p] Δ[q]) (isPullback_simplicialJoinInr_color Δ[p] Δ[q])
    ?_ (simplicialJoinColor_naturality f g) (hl.trans (simplicialJoinInl_naturality f g).symm)
    (hr.trans (simplicialJoinInr_naturality f g).symm)
  apply simplicialJoinStd_hom_ext
  · rw [← Category.assoc, hl, Category.assoc, simplicialJoinInl_color, simplicialJoinInl_color,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) _]
  · rw [← Category.assoc, hr, Category.assoc, simplicialJoinInr_color, simplicialJoinInr_color,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (g ≫ _) _]

/-- The right mapping space `Hom^R_{X ⋆ Y}(x, y)` from a vertex of `X` to a vertex of `Y` in the
simplicial join `X ⋆ Y` is terminal (a single point `Δ[0]`). -/
def isTerminal_rightMappingSpace_simplicialJoin {X Y : SSet.{u}}
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    IsTerminal (rightMappingSpace
      ((simplicialJoinInl X Y).app (op ⦋0⦌) x)
      ((simplicialJoinInr X Y).app (op ⦋0⦌) y)) := by
  let x' := (simplicialJoinInl X Y).app (op ⦋0⦌) x
  let y' := (simplicialJoinInr X Y).app (op ⦋0⦌) y
  have hSub : ∀ (n : ℕ), Unique ((Δ[n] : SSet.{u}) ⟶ rightMappingSpace x' y') := fun n ↦ by
    let e := rightMappingSpaceStdSimplexEquiv x' y' n
    have hx' : (SSet.const x' : (Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y) =
        SSet.const x ≫ simplicialJoinInl X Y := (SSet.const_comp x (simplicialJoinInl X Y)).symm
    have hy' : (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ simplicialJoin X Y) =
        SSet.const y ≫ simplicialJoinInr X Y := (SSet.const_comp y (simplicialJoinInr X Y)).symm
    -- Join the two constant maps and transport along Δ[n] ⋆ Δ[0] ≅ Δ[n+1].
    let i := simplicialJoinStdIso.{u} n 0
    let f : (Δ[n] : SSet.{u}) ⟶ X := SSet.const x
    let g : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
    let s₀ := i.inv ≫ simplicialJoinBifunctor.map (f ×ₘ g)
    let a₀ : { a : (Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin X Y //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const x' ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const y' } := by
      refine ⟨s₀, ?_, ?_⟩
      · simp only [s₀, i, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
          simplicialJoinInl_naturality]
        exact hx'.symm
      · simp only [s₀, i, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
          simplicialJoinInr_naturality]
        exact hy'.symm
    exact
      { default := e.symm a₀
        uniq := fun z ↦ by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          generalize e z = w
          obtain ⟨a, hl, hr⟩ := w
          apply i.eq_inv_comp.mpr
          refine eq_join_map_of_blocks f g _ ?_ ?_
          · rw [← simplicialJoinStdIso_inl, Category.assoc] at hl
            exact hl.trans hx'
          · rw [← simplicialJoinStdIso_inr, Category.assoc] at hr
            exact hr.trans hy' }
  have hIso : IsIso (stdSimplex.isTerminalObj₀.from (rightMappingSpace x' y')) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨n⟩⟩
    rw [isIso_iff_bijective]
    constructor
    · intro u v _
      exact SSet.yonedaEquiv.symm.injective ((hSub n).uniq _ |>.trans ((hSub n).uniq _).symm)
    · intro t
      refine ⟨SSet.yonedaEquiv (hSub n).default, ?_⟩
      apply ULift.ext
      apply SimplexCategory.Hom.ext
      ext j
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  exact stdSimplex.isTerminalObj₀.ofIso (asIso (stdSimplex.isTerminalObj₀.from _)).symm

/-! ### Section 4: HTT Corollary 4.2.1.4 -/

/-- If `I ≫ F = K` for simplicial functors and both `I` and `K` are isomorphisms on `(a, a')`,
then `F` is an isomorphism on `(I.obj a, I.obj a')`. -/
private theorem isIso_enrichedMap_of_comp_eq {A B C : SmallSimplicialCategory.{u}}
    {I : A ⟶ B} {F : B ⟶ C} {K : A ⟶ C} (h : I ≫ F = K)
    (a a' : A) [IsIso (I.map a a')] [hK : IsIso (K.map a a')] :
    IsIso (F.map (I.obj a) (I.obj a')) := by
  subst h
  have : IsIso (I.map a a' ≫ F.map (I.obj a) (I.obj a')) := hK
  exact IsIso.of_isIso_comp_left (I.map a a') (F.map (I.obj a) (I.obj a'))

/-- For quasicategories `X` and `Y`, the canonical comparison `C[X ⋆ Y] ⟶ C[X] ⋆ C[Y]` is fully
faithful in the simplicial homotopy sense. -/
private theorem isFullyFaithful_coherentRealizationJoinComparison_of_quasicategory
    (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    SimplicialFunctor.IsFullyFaithful (coherentRealizationJoinComparison X Y) := by
  let F := coherentRealizationJoinComparison X Y
  let i := coherentRealization.map (simplicialJoinInl X Y)
  let j := coherentRealization.map (simplicialJoinInr X Y)
  have hFull := coherentRealizationJoinFull X Y
  have hQ : (simplicialJoin X Y).Quasicategory := quasicategory_simplicialJoin X Y
  intro u v
  obtain ⟨u', rfl⟩ := (coherentRealizationJoinObjectEquiv X Y).surjective u
  obtain ⟨v', rfl⟩ := (coherentRealizationJoinObjectEquiv X Y).surjective v
  cases u' with
  | inl a =>
    cases v' with
    | inl a' =>
      change IsIso (simplicialGeometricWeakEquivalences.Q.map (F.map (i.obj a) (i.obj a')))
      have : IsIso (i.map a a') := hFull.1 a a'
      have : IsIso ((simplicialCategoryJoinInl (coherentRealization.obj X)
          (coherentRealization.obj Y)).map a a') :=
        inferInstanceAs (IsIso (𝟙 (a ⟶[SSet.{u}] a')))
      have : IsIso (F.map (i.obj a) (i.obj a')) :=
        isIso_enrichedMap_of_comp_eq (coherentRealizationJoinComparison_inl X Y) a a'
      exact Functor.map_isIso _ _
    | inr b =>
      change IsIso (simplicialGeometricWeakEquivalences.Q.map (F.map (i.obj a) (j.obj b)))
      -- Identify `inl a` and `inr b` with vertices of `X ⋆ Y` via `coherentRealizationObjectsIso`.
      let x₀ : X _⦋0⦌ := (coherentRealizationObjectsIso.app X).hom a
      let y₀ : Y _⦋0⦌ := (coherentRealizationObjectsIso.app Y).hom b
      let x' : (simplicialJoin X Y) _⦋0⦌ := (simplicialJoinInl X Y).app (op ⦋0⦌) x₀
      let y' : (simplicialJoin X Y) _⦋0⦌ := (simplicialJoinInr X Y).app (op ⦋0⦌) y₀
      have hx : (coherentRealizationObjectsIso.app (simplicialJoin X Y)).inv x' = i.obj a := by
        have hNat := congrArg (fun f ↦ f x₀)
          (coherentRealizationObjectsIso.inv.naturality (simplicialJoinInl X Y))
        change (coherentRealizationObjectsIso.app (simplicialJoin X Y)).inv x' =
          i.obj ((coherentRealizationObjectsIso.app X).inv x₀) at hNat
        rw [hNat]
        exact congrArg i.obj (congrArg (fun f ↦ f a)
          (Iso.hom_inv_id (coherentRealizationObjectsIso.app X)))
      have hy : (coherentRealizationObjectsIso.app (simplicialJoin X Y)).inv y' = j.obj b := by
        have hNat := congrArg (fun f ↦ f y₀)
          (coherentRealizationObjectsIso.inv.naturality (simplicialJoinInr X Y))
        change (coherentRealizationObjectsIso.app (simplicialJoin X Y)).inv y' =
          j.obj ((coherentRealizationObjectsIso.app Y).inv y₀) at hNat
        rw [hNat]
        exact congrArg j.obj (congrArg (fun f ↦ f b)
          (Iso.hom_inv_id (coherentRealizationObjectsIso.app Y)))
      have hTermR : IsTerminal (rightMappingSpace x' y') :=
        isTerminal_rightMappingSpace_simplicialJoin x₀ y₀
      have hTermTgt : IsTerminal (F.obj (i.obj a) ⟶[SSet.{u}] F.obj (j.obj b)) := by
        rw [coherentRealizationJoinComparison_obj_inl X Y a,
          coherentRealizationJoinComparison_obj_inr X Y b]
        exact (EnrichedJoin.simplicialPresentation.{u} _ _).forward a b
      let x₁ : coherentRealization.obj (simplicialJoin X Y) :=
        (coherentRealizationObjectsIso.app (simplicialJoin X Y)).inv x'
      let y₁ : coherentRealization.obj (simplicialJoin X Y) :=
        (coherentRealizationObjectsIso.app (simplicialJoin X Y)).inv y'
      let eHom : LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
            coherentRealization coherentRealizationObjectsIso x' y' ≅
          (i.obj a ⟶[SSet.{u}] j.obj b) :=
        eqToIso (by
          change (x₁ ⟶[SSet.{u}] y₁) = (i.obj a ⟶[SSet.{u}] j.obj b)
          rw [show x₁ = i.obj a from hx, show y₁ = j.obj b from hy])
      have hCompW : simplicialGeometricWeakEquivalences (rightMappingComparison x' y') :=
        forall_simplicialGeometricWeakEquivalences_rightMappingComparison (simplicialJoin X Y) x' y'
      have hProjW : simplicialGeometricWeakEquivalences
          (coherentRightMappingProjection.app (rightMappingSpace x' y')) :=
        coherentRightMappingProjection_geometricWeakEquivalence (rightMappingSpace x' y')
      let eTerm : rightMappingSpace x' y' ≅ (F.obj (i.obj a) ⟶[SSet.{u}] F.obj (j.obj b)) :=
        hTermR.uniqueUpToIso hTermTgt
      have hTri : rightMappingComparison x' y' ≫ eHom.hom ≫ F.map (i.obj a) (j.obj b) =
          coherentRightMappingProjection.app (rightMappingSpace x' y') ≫ eTerm.hom :=
        hTermTgt.hom_ext _ _
      let Q := simplicialGeometricWeakEquivalences.{u}.Q
      have hQComp : IsIso (Q.map (rightMappingComparison x' y')) :=
        Localization.inverts Q simplicialGeometricWeakEquivalences _ hCompW
      have hQProj : IsIso (Q.map (coherentRightMappingProjection.app (rightMappingSpace x' y'))) :=
        Localization.inverts Q simplicialGeometricWeakEquivalences _ hProjW
      have hQAll : IsIso (Q.map (rightMappingComparison x' y' ≫ eHom.hom ≫ F.map (i.obj a) (j.obj b))) := by
        rw [hTri, Q.map_comp]
        infer_instance
      rw [Q.map_comp, Q.map_comp] at hQAll
      have hQ2 : IsIso (Q.map eHom.hom ≫ Q.map (F.map (i.obj a) (j.obj b))) :=
        IsIso.of_isIso_comp_left (Q.map (rightMappingComparison x' y')) _
      exact IsIso.of_isIso_comp_left (Q.map eHom.hom) (Q.map (F.map (i.obj a) (j.obj b)))
  | inr b =>
    cases v' with
    | inl a =>
      change IsIso (simplicialGeometricWeakEquivalences.Q.map (F.map (j.obj b) (i.obj a)))
      have hInitSrc : IsInitial (j.obj b ⟶[SSet.{u}] i.obj a) :=
        coherentRealizationJoinBackward X Y b a
      have hInitTgt : IsInitial (F.obj (j.obj b) ⟶[SSet.{u}] F.obj (i.obj a)) := by
        rw [coherentRealizationJoinComparison_obj_inr X Y b,
          coherentRealizationJoinComparison_obj_inl X Y a]
        exact (EnrichedJoin.simplicialPresentation.{u} _ _).backward b a
      have : IsIso (F.map (j.obj b) (i.obj a)) := isIso_of_isInitial hInitSrc hInitTgt _
      exact Functor.map_isIso _ _
    | inr b' =>
      change IsIso (simplicialGeometricWeakEquivalences.Q.map (F.map (j.obj b) (j.obj b')))
      have : IsIso (j.map b b') := hFull.2 b b'
      have : IsIso ((simplicialCategoryJoinInr (coherentRealization.obj X)
          (coherentRealization.obj Y)).map b b') :=
        inferInstanceAs (IsIso (𝟙 (b ⟶[SSet.{u}] b')))
      have : IsIso (F.map (j.obj b) (j.obj b')) :=
        isIso_enrichedMap_of_comp_eq (coherentRealizationJoinComparison_inr X Y) b b'
      exact Functor.map_isIso _ _

/-- For arbitrary simplicial sets `X` and `Y`, the canonical comparison `C[X ⋆ Y] ⟶ C[X] ⋆ C[Y]`
is essentially surjective (in fact bijective on objects). -/
theorem isEssentiallySurjective_coherentRealizationJoinComparison (X Y : SSet.{u}) :
    SimplicialFunctor.IsEssentiallySurjective (coherentRealizationJoinComparison X Y) := by
  constructor
  rintro (a | b)
  · refine ⟨of.{u} ((coherentRealization.map (simplicialJoinInl X Y)).obj a), ⟨eqToIso ?_⟩⟩
    exact congrArg of.{u} (coherentRealizationJoinComparison_obj_inl X Y a)
  · refine ⟨of.{u} ((coherentRealization.map (simplicialJoinInr X Y)).obj b), ⟨eqToIso ?_⟩⟩
    exact congrArg of.{u} (coherentRealizationJoinComparison_obj_inr X Y b)

/-- **HTT Corollary 4.2.1.4.** For any simplicial sets `X` and `Y`, the canonical comparison
`C[X ⋆ Y] ⟶ C[X] ⋆ C[Y]` is an equivalence of simplicial categories (its `H`-enriched homotopy
functor is an enriched equivalence). -/
theorem isEquivalence_coherentRealizationJoinComparison (X Y : SSet.{u}) :
    EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor (coherentRealizationJoinComparison X Y)) := by
  let rX := quasicategoryReplacementUnit.app X
  let rY := quasicategoryReplacementUnit.app Y
  let X' := quasicategoryReplacement.obj X
  let Y' := quasicategoryReplacement.obj Y
  have hX : SimplicialMap.IsCategoricalEquivalence rX :=
    SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit X
  have hY : SimplicialMap.IsCategoricalEquivalence rY :=
    SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit Y
  have hJoin : SimplicialMap.IsCategoricalEquivalence
      (simplicialJoinBifunctor.map (rX ×ₘ rY)) :=
    isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence hX hY
  have hBot : EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor (coherentRealizationJoinComparison X' Y')) :=
    (SimplicialFunctor.isGeometricEquivalence_iff _).2
      ⟨isFullyFaithful_coherentRealizationJoinComparison_of_quasicategory X' Y',
        isEssentiallySurjective_coherentRealizationJoinComparison X' Y'⟩
  have hRight : EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor
        (simplicialCategoryJoinBifunctor.map
          (coherentRealization.map rX ×ₘ coherentRealization.map rY))) :=
    isEquivalence_simplicialCategoryJoin_map hX hY
  have hNat :
      (coherentRealization.map (simplicialJoinBifunctor.map (rX ×ₘ rY))).comp SSet.{u}
          (coherentRealizationJoinComparison X' Y') =
        (coherentRealizationJoinComparison X Y).comp SSet.{u}
          (simplicialCategoryJoinBifunctor.map
            (coherentRealization.map rX ×ₘ coherentRealization.map rY)) :=
    coherentRealizationJoinComparison_naturality rX rY
  have hComp : EnrichedEquivalence.IsEquivalence
      (simplicialGeometricHomotopyFunctor
        ((coherentRealizationJoinComparison X Y).comp SSet.{u}
          (simplicialCategoryJoinBifunctor.map
            (coherentRealization.map rX ×ₘ coherentRealization.map rY)))) := by
    rw [← hNat]
    rw [SimplicialFunctor.isGeometricEquivalence_iff] at hBot ⊢
    have hPre := SimplicialFunctor.precomp_geometricEquivalence_iff
      (coherentRealization.map (simplicialJoinBifunctor.map (rX ×ₘ rY)))
      (coherentRealizationJoinComparison X' Y') hJoin
    exact ⟨hPre.1.2 hBot.1, hPre.2.2 hBot.2⟩
  rw [SimplicialFunctor.isGeometricEquivalence_iff] at hComp ⊢
  have hPost := SimplicialFunctor.postcomp_geometricEquivalence_iff
    (coherentRealizationJoinComparison X Y)
    (simplicialCategoryJoinBifunctor.map
      (coherentRealization.map rX ×ₘ coherentRealization.map rY)) hRight
  exact ⟨hPost.1.1 hComp.1, hPost.2.1 hComp.2⟩

/-- **HTT Corollary 4.2.1.4 (full faithfulness).** For any simplicial sets `X` and `Y`, the
canonical comparison `C[X ⋆ Y] ⟶ C[X] ⋆ C[Y]` induces a weak homotopy equivalence on every hom
simplicial set. -/
theorem isFullyFaithful_coherentRealizationJoinComparison (X Y : SSet.{u}) :
    SimplicialFunctor.IsFullyFaithful (coherentRealizationJoinComparison X Y) :=
  ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (isEquivalence_coherentRealizationJoinComparison X Y)).1

/-- **HTT Corollary 4.2.1.4 (CG-realized topological equivalence form).** Realizing homs into
compactly generated weak Hausdorff spaces, `|C[X ⋆ Y]| ⟶ |C[X] ⋆ C[Y]|` is an equivalence of
topological categories (HTT Definition 1.1.3.6). -/
theorem isGeometricEquivalence_coherentRealizationJoinComparison (X Y : SSet.{u}) :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (cgRealizationEnrichedFunctor
        (coherentRealizationJoinComparison X Y))) :=
  (SimplicialFunctor.isGeometricEquivalence_iff_realization _).1
    (isEquivalence_coherentRealizationJoinComparison X Y)

end

end HigherToposTheory
