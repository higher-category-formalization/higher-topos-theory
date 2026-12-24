module

public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafCompactness
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedSpaceTensor
import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.InfinityConnectiveLifting
import all HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CoherentSquareShapes
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Localization of presheaf ∞-categories at a small set of morphisms

Formalization of [HTT Proposition 5.5.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=498)
(April 9, 2017, printed p. 480) for `presheaves A` (`A : SSet.{u}`):

For any `u`-small set `S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)` (clause numbers follow the
source):

- (1) `exists_local_in_stronglySaturatedClosure_presheaves`: every presheaf `x ∈ presheaves A`
  admits a morphism `f : x ⟶ y` in `stronglySaturatedClosure.{u + 1, u} S` with `y` `S`-local.
- (3) `isReflectiveSubcategory_localObjects_presheaves`: the full subcategory of `S`-local
  presheaves is a reflective subcategory of `presheaves A`.
- (4), (i) ⇔ (ii) `isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves`: the `S`-local
  equivalences coincide with `stronglySaturatedClosure.{u + 1, u} S`.
- (4), (ii) ⇔ (iii) `invertedArrows_eq_stronglySaturatedClosure_presheaves`: any localization functor
  `L : presheaves A ⟶ fullSubcategory (presheaves A) (localObjectProperty S)` inverts precisely
  `stronglySaturatedClosure.{u + 1, u} S`.

Clause (2), presentability of the local subcategory, and the statement for a general presentable
∞-category are not proved here. `localObjectProperty` and the characterization of localization
morphisms are the shared ones from `Chapter5/LocalObjectsAndEquivalences` (HTT Definition 5.5.4.1).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsPullbackSquare rightMappingSpace
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 0: Small public and private helpers -/

/-- The `Edge` associated to a 1-simplex `f : Δ[1] ⟶ X` with explicit source `edgeSource f` and
target `edgeTarget f`. -/
@[expose] def simplicialEdge {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    Edge (edgeSource f) (edgeTarget f) :=
  Edge.mk (SSet.yonedaEquiv f)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const])

private theorem edgeSource_eq_yonedaEquiv_δ₁ {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeSource f = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem edgeTarget_eq_yonedaEquiv_δ₀ {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeTarget f = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- The morphism in `hX` represented by `f : Δ[1] ⟶ X`, transported along endpoint equalities. -/
private def homOfEdgeEq {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) {a b : X _⦋0⦌}
    (ha : edgeSource f = a) (hb : edgeTarget f = b) :
    HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
  homMk ((simplicialEdge f).ofEq ha hb)

private theorem homOfEdgeEq_eq_homMk {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    homOfEdgeEq f rfl rfl = homMk (simplicialEdge f) := rfl

private theorem homOfEdgeEq_eq_of_eq {X : SSet.{u}} {f g : (Δ[1] : SSet.{u}) ⟶ X} (h : f = g)
    {a b : X _⦋0⦌} (ha : edgeSource f = a) (hb : edgeTarget f = b)
    (ha' : edgeSource g = a) (hb' : edgeTarget g = b) :
    homOfEdgeEq f ha hb = homOfEdgeEq g ha' hb' := by
  subst h; rfl

private theorem eqToHom_comp_homOfEdgeEq_comp_eqToHom {X : SSet.{u}}
    {f g : (Δ[1] : SSet.{u}) ⟶ X} (h : f = g)
    {a b a' b' : X _⦋0⦌} (ha : edgeSource f = a) (hb : edgeTarget f = b)
    (ha' : edgeSource g = a') (hb' : edgeTarget g = b') :
    eqToHom (congrArg HomotopyCategory.mk (ha.symm.trans ((congrArg edgeSource h).trans ha'))) ≫
      homOfEdgeEq g ha' hb' ≫
      eqToHom (congrArg HomotopyCategory.mk (hb'.symm.trans ((congrArg edgeTarget h.symm).trans hb))) =
      homOfEdgeEq f ha hb := by
  subst h; subst ha; subst hb; subst ha'; subst hb'; simp

private theorem isIso_homMk_iff_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (he : e.edge = e'.edge) :
    IsIso (homMk e) ↔ IsIso (homMk e') := by
  obtain rfl : a = a' := by rw [← e.src_eq, he, e'.src_eq]
  obtain rfl : b = b' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext he
  rfl

private theorem homMk_comp_of_triangle {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X)
    {a b c : X _⦋0⦌} {f g h : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = f)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = g)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ σ = h)
    (ha : edgeSource f = a) (hb : edgeTarget f = b)
    (hb' : edgeSource g = b) (hc : edgeTarget g = c)
    (ha' : edgeSource h = a) (hc' : edgeTarget h = c) :
    homOfEdgeEq f ha hb ≫ homOfEdgeEq g hb' hc = homOfEdgeEq h ha' hc' := by
  apply HomotopyCategory.homMk_comp_homMk
  exact
    { simplex := SSet.yonedaEquiv σ
      d₂ := by
        change X.δ 2 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv f
        rw [← stdSimplex.yonedaEquiv_δ_comp, hf]
      d₀ := by
        change X.δ 0 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv g
        rw [← stdSimplex.yonedaEquiv_δ_comp, hg]
      d₁ := by
        change X.δ 1 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv h
        rw [← stdSimplex.yonedaEquiv_δ_comp, hh] }

private theorem const_app_zero {X : SSet.{u}} (x : X _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.const x).app (op ⦋0⦌) t = x := by
  rw [SSet.const_app]
  have h0 : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  change (X.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op) x = x
  rw [h0]; simp

private theorem δ_comp_opIso_inv {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.δ.{u} i ≫ (stdSimplex.opIso ⦋n + 1⦌).inv =
      (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ i)
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
    apply SimplexCategory.Hom.ext
    ext j
    change ((i.succAbove j.rev).rev : ℕ) = (i.rev.succAbove j : ℕ)
    rw [Fin.rev_succAbove, Fin.rev_rev]
  rw [hrev] at h
  exact h

private theorem δ₁_comp_joinStdIso_0_0_inv :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u}).symm

private theorem δ₀_comp_joinStdIso_0_0_inv :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u}).symm

private theorem δ₂_comp_joinStdIso_1_0_inv :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 1 0
  have hmap : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext j; fin_cases j <;> rfl
  rw [hmap] at h
  exact h.symm

private theorem δ₀_comp_joinStdIso_0_1_inv :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
  rw [Iso.comp_inv_eq]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 1
  have hmap : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
    ext j; fin_cases j <;> rfl
  rw [hmap] at h
  exact h.symm

private theorem δ_castSucc_comp_joinStdIso_1_0_inv (i : Fin 2) :
    stdSimplex.δ.{u} i.castSucc ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  symm
  rw [Iso.inv_comp_eq]
  have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    ext j; fin_cases i <;> fin_cases j <;> rfl
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  exact hnat

private theorem δ_succ_comp_joinStdIso_0_1_inv (i : Fin 2) :
    stdSimplex.δ.{u} i.succ ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  symm
  rw [Iso.inv_comp_eq]
  have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  have hδ : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by
    ext j; fin_cases i <;> fin_cases j <;> rfl
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  exact hnat

private theorem edgeOfArrowVertex_app_zero_eq {X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry F =
      edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h1]
  have hinj : ∀ a b : (Δ[1] : SSet.{u}) ⟶ X, arrowVertex a = arrowVertex b → a = b := by
    intro a b hab
    have := congrArg edgeOfArrowVertex hab
    rwa [edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex] at this
  apply hinj
  rw [arrowVertex_edgeOfArrowVertex]
  apply SSet.yonedaEquiv.symm.injective
  have hLHS : SSet.yonedaEquiv.symm (arrowVertex
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry F)) =
      curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry F) :=
    Equiv.symm_apply_apply _ _
  have hRHS : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ F := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [hLHS, hRHS]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, ← Category.assoc]
  congr 1

private theorem arrowEndpoint_app_eq {X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i j : Fin 2) :
    (F ≫ arrowEndpoint X j).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm j) := by
  rw [NatTrans.comp_app, types_comp_apply, ← LocalEquivalences.arrowEndpoint_arrowVertex _ j,
    arrowVertex_edgeOfArrowVertex]

private theorem arrowSquare_comm {X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    {a b c d : X _⦋0⦌}
    {u v t r : (Δ[1] : SSet.{u}) ⟶ X}
    (hu : edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = u)
    (hv : edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = v)
    (ht : F ≫ arrowEndpoint X 0 = t)
    (hr : F ≫ arrowEndpoint X 1 = r)
    (hua : edgeSource u = a) (hub : edgeTarget u = b)
    (hrb : edgeSource r = b) (hrd : edgeTarget r = d)
    (hta : edgeSource t = a) (htc : edgeTarget t = c)
    (hvc : edgeSource v = c) (hvd : edgeTarget v = d) :
    homOfEdgeEq u hua hub ≫ homOfEdgeEq r hrb hrd =
      homOfEdgeEq t hta htc ≫ homOfEdgeEq v hvc hvd := by
  let sq := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry F
  let diag := squareDiagonal ≫ sq
  have hT0_2 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 ≫ sq = u := by
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, h1, edgeOfArrowVertex_app_zero_eq, hu]
  have hT0_0 : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 0 ≫ sq = r := by
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 0 =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, h1, ← hr]
    dsimp only [sq]
    rw [← Category.assoc,
      show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) from by
        apply CartesianMonoidalCategory.hom_ext <;> simp]
    exact (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) F).symm
  have hT0_1 : stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 0 ≫ sq = diag := by
    rw [← Category.assoc, triangle_diagonal]
  have hT1_2 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 ≫ sq = t := by
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, h1, ← ht]
    dsimp only [sq]
    rw [← Category.assoc,
      show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) from by
        apply CartesianMonoidalCategory.hom_ext <;> simp]
    exact (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) F).symm
  have hT1_0 : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 1 ≫ sq = v := by
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 1 =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, h1, edgeOfArrowVertex_app_zero_eq, hv]
  have hT1_1 : stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 ≫ sq = diag := by
    rw [← Category.assoc, triangle_diagonal]
  have hda : edgeSource diag = a := by
    have h1 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← hua, ← hT0_2, ← hT0_1, edgeSource_eq_yonedaEquiv_δ₁, edgeSource_eq_yonedaEquiv_δ₁,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, h1]
    dsimp only [sq]; simp only [Category.assoc]
  have hdd : edgeTarget diag = d := by
    have h1 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← hrd, ← hT0_0, ← hT0_1, edgeTarget_eq_yonedaEquiv_δ₀, edgeTarget_eq_yonedaEquiv_δ₀,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, h1]
    dsimp only [sq]; simp only [Category.assoc]
  exact (homMk_comp_of_triangle (squareTriangle 0 ≫ sq) hT0_2 hT0_0 hT0_1 hua hub hrb hrd hda hdd).trans
    (homMk_comp_of_triangle (squareTriangle 1 ≫ sq) hT1_2 hT1_0 hT1_1 hta htc hvc hvd hda hdd).symm

/-! ### Section 1: Precomposition equivalence bridge and local object property -/

/-- Precomposition with an edge `f : Δ[1] ⟶ X` on the enriched geometric Hom objects into `z` is
invertible in `H` if and only if the represented edge `representedEdge z f` in `spaces` is an
equivalence. -/
theorem isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge
    {X : SSet.{u}} [X.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
      (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentVertex X z))) ↔
    IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let p := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
  let q := leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
  have hp : rightFibrations p :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection _
  have hw : (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).inv ≫ p = q := by
    have h : (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).hom ≫ q = p :=
      simplicialOvercategoryIsoShared_projection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
    rw [← h, Iso.inv_hom_id_assoc]
  rw [← map_edgePrecomp_eq_eHomWhiskerRight,
    isIso_map_edgePrecomp_iff_representableSectionRestriction,
    LocalEquivalences.geometric_restrict_iff_of_right hp f (stdSimplex.δ (1 : Fin 2))]
  have hIsoSec :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p f) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) q f) :=
    (geometric_sectionSpaceRestriction_iff_of_targetIso
      (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).symm hw f
      (stdSimplex.δ (1 : Fin 2))).symm
  rw [hIsoSec, ← LocalEquivalences.isIso_reverseEdgeTransport_iff_geometricRestriction q hq f]
  exact LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge z f

/-- Any left adjoint `L` to the inclusion of `localObjectProperty S` inverts precisely the
`S`-local equivalences. -/
theorem mem_invertedArrows_localObjectProperty_iff {X : SSet.{u}} [X.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X))
    {L : X ⟶ (fullSubcategory X (localObjectProperty S) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (localObjectProperty S)).ι)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ invertedArrows L ↔ LocalEquivalences.IsLocalEquivalence S f := by
  let P := localObjectProperty S
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L
    (fullSubcategory X P).ι).1 hL
  let e := edgeOfSimplicialMap f
  have h1 : SimplicialMap.homotopyEnrichmentEdge f = homotopyEnrichmentEdge e :=
    (homotopyEnrichmentEdge_raw f).symm
  have h2 : SimplicialMap.homotopyEnrichmentEdge (f ≫ L) = homotopyEnrichmentEdge (e.map L) := by
    have hm : (e.map L).edge = (edgeOfSimplicialMap (f ≫ L)).edge :=
      (SSet.yonedaEquiv_comp f L).symm
    have heq : e.map L = edgeOfSimplicialMap (f ≫ L) := Edge.ext hm
    rw [heq, homotopyEnrichmentEdge_raw]
  have hIsoAt (z : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentEdge (f ≫ L)))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex _ z))) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentEdge f))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex X z.val))) := by
    rw [h1, h2]
    let := η.isIso_geometricHomMap hη (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) z
    let := η.isIso_geometricHomMap hη (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) z
    have hnat := LocalizationLeftAdjoints.unitHom_precomp η e z
    change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge (e.map L))
        (eVertex _ z)) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex X z.val))
    rw [← isIso_comp_right_iff _ (η.geometricHomMap (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) z),
      hnat]
    exact isIso_comp_left_iff _ _
  have hInv_iff : f ∈ invertedArrows L ↔ IsIso (homMk (edgeOfSimplicialMap (f ≫ L))) := by
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).InvStruct ↔ _
    rw [← isIso_homMk_iff_nonempty_invStruct]
    have hm : (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (edgeOfSimplicialMap (f ≫ L)).edge := rfl
    exact isIso_homMk_iff_of_edge_eq hm
  rw [hInv_iff]
  constructor
  · intro hf z hz
    have hzP : z ∈ (fullSubcategory X P).obj (op ⦋0⦌) :=
      (mem_fullSubcategory_obj_zero P z).2 ((localObjectProperty_mk S z).2 hz)
    let z' : (fullSubcategory X P : SSet.{u}) _⦋0⦌ := ⟨z, hzP⟩
    rw [← isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge]
    refine (hIsoAt z').1 ?_
    have : IsIso (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentEdge (f ≫ L))) := by
      rw [← homotopyEnrichmentEdge_raw (f ≫ L)]
      exact (isIso_eEdge_iff (edgeOfSimplicialMap (f ≫ L))).2 hf
    exact isIso_preHom _ _
  · intro hf
    let eL := edgeOfSimplicialMap (f ≫ L)
    have hpre (z : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
        IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge eL) (eVertex _ z)) := by
      change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory (homotopyEnrichmentEdge eL))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex _ z)))
      rw [homotopyEnrichmentEdge_raw (f ≫ L)]
      refine (hIsoAt z).2 ((isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge f z.val).2 ?_)
      exact hf z.val ((localObjectProperty_mk S z.val).1 ((mem_fullSubcategory_obj_zero P z.val).1 z.property))
    have := hpre ((f ≫ L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have := hpre ((f ≫ L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    exact (isIso_eEdge_iff eL).1 (isIso_of_preHom (eEdge eL))

/-! ### Section 2: Sphere-cotensor lifting arrows and locality criterion -/

private theorem small_stdSimplex_ulift (n : SimplexCategory) :
    FunctorToTypes.Small.{u} (SSet.stdSimplex.{u + 1}.obj n) := by
  intro d
  let : Finite ((SSet.stdSimplex.{u + 1}.obj n).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem small_boundary (n : ℕ) :
    FunctorToTypes.Small.{u} (∂Δ[n] : SSet.{u + 1}) := by
  intro d
  let : Small.{u} ((Δ[n] : SSet.{u + 1}).obj d) := small_stdSimplex_ulift ⦋n⦌ d
  exact small_of_injective ((mono_iff_injective ((SSet.boundary n).ι.app d)).1 inferInstance)

private theorem small_boundary_rightCone (n : ℕ) :
    FunctorToTypes.Small.{u} (simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}) Δ[0]) := by
  intro d
  let m : simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}) Δ[0] ⟶ (Δ[n + 1 + 0 + 1] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso (n + 1) 0).hom
  let : Mono (simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) :=
    simplicialJoin_map_mono (SSet.boundary (n + 1)).ι (𝟙 Δ[0])
  let : Mono m := mono_comp _ _
  let : Small.{u} ((Δ[n + 1 + 0 + 1] : SSet.{u + 1}).obj d) := small_stdSimplex_ulift _ d
  exact small_of_injective ((mono_iff_injective (m.app d)).1 inferInstance)

private theorem simplicialOvercategoryChange_comp_inv {K K' C : SSet.{u}}
    (e : K' ≅ K) (p : K ⟶ C) :
    simplicialOvercategoryChange p e.hom (𝟙 C) (by simp) ≫
      simplicialOvercategoryChange (e.hom ≫ p) e.inv (𝟙 C) (by simp) =
      𝟙 (simplicialOvercategory p) := by
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_change,
    ← Category.id_comp (simplicialOvercategoryChange p e.hom (𝟙 C) (by simp)),
    simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, show (𝟙 (simplicialOvercategory p) ×ₘ e.inv) ≫
      (𝟙 (simplicialOvercategory p) ×ₘ e.hom) = 𝟙 _ from by ext <;> simp,
    CategoryTheory.Functor.map_id, Category.id_comp]

private theorem isLimitDiagram_of_precomp_iso {K K' C : SSet.{u}}
    (e : K' ≅ K) (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q) :
    IsLimitDiagram (simplicialLeftConeFunctor.map e.hom ≫ q) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let p' := e.hom ≫ p
  let φ : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryChange p e.hom (𝟙 C) (by simp [p'])
      inv := simplicialOvercategoryChange p' e.inv (𝟙 C) (by simp [p'])
      hom_inv_id := simplicialOvercategoryChange_comp_inv e p
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv p' _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change,
          ← Category.id_comp (simplicialOvercategoryChange p' e.inv (𝟙 C) (by simp [p'])),
          simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, show (𝟙 (simplicialOvercategory p') ×ₘ e.hom) ≫
            (𝟙 (simplicialOvercategory p') ×ₘ e.inv) = 𝟙 _ from by ext <;> simp,
          CategoryTheory.Functor.map_id, Category.id_comp] }
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hc : IsFinal (simplicialOvercategory p) c :=
    (isInfinityLimit_iff_isLimitDiagram p c).2 (by
      have hv : (simplicialOvercategoryVertexEquiv p c).val = q :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rwa [hv])
  have hc' : IsFinal (simplicialOvercategory p') (φ.hom.app (op ⦋0⦌) c) := hc.map_iso φ
  have hval : (simplicialOvercategoryVertexEquiv p' (φ.hom.app (op ⦋0⦌) c)).val =
      simplicialLeftConeFunctor.map e.hom ≫ q := by
    have hy : SSet.yonedaEquiv.symm (φ.hom.app (op ⦋0⦌) c) = SSet.yonedaEquiv.symm c ≫ φ.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, hy, simplicialOvercategoryHomEquiv_change,
      ← simplicialOvercategoryVertexEquiv_apply_val, Category.comp_id]
    have hv : (simplicialOvercategoryVertexEquiv p c).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hv]; rfl
  have hlim := (isInfinityLimit_iff_isLimitDiagram p' (φ.hom.app (op ⦋0⦌) c)).1 hc'
  rwa [hval] at hlim

/-- In `X.op` (for `X = presheaves A`), every `u`-small diagram admits a limit cone. -/
private theorem exists_limitDiagram_presheaves_op {A : SSet.{u}} {K : SSet.{u + 1}}
    (hK : FunctorToTypes.Small.{u} K) (p : K ⟶ (presheaves A).op) :
    ∃ q : simplicialLeftCone K ⟶ (presheaves A).op,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : FunctorToTypes.Small.{u} K.op := fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))
  let p' : K.op ⟶ presheaves A :=
    opFunctor.map p ≫ (opFunctorCompOpFunctorIso.app (presheaves A)).hom
  obtain ⟨c0, hc, hcolim⟩ := printedPresheaves_admitsSmallColimits A p'
  let c : simplicialJoin K.op (Δ[0] : SSet.{u + 1}) ⟶ presheaves A := c0
  let eK := (opFunctorCompOpFunctorIso.app K).symm
  let q : simplicialLeftCone K ⟶ (presheaves A).op :=
    simplicialLeftConeFunctor.map eK.hom ≫ oppositeCoconeDiagram c
  have hq_lim : IsLimitDiagram q :=
    isLimitDiagram_of_precomp_iso eK (oppositeCoconeDiagram c)
      ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hcolim)
  have hq_base : simplicialLeftConeDiagram.app K ≫ q = p := by
    dsimp only [q, eK, Iso.symm_hom]
    have hnat_cone : simplicialLeftConeDiagram.app K ≫
        simplicialLeftConeFunctor.map (opFunctorCompOpFunctorIso.app K).inv =
        (opFunctorCompOpFunctorIso.app K).inv ≫ simplicialLeftConeDiagram.app K.op.op :=
      (simplicialLeftConeDiagram.naturality (opFunctorCompOpFunctorIso.app K).inv).symm
    rw [← Category.assoc, hnat_cone, Category.assoc]
    change (opFunctorCompOpFunctorIso.app K).inv ≫
      (simplicialJoinInr Δ[0] K.op.op ≫ oppositeCoconeDiagram c) = p
    rw [oppositeCoconeDiagram_restrict]
    have hc' : simplicialJoinInl K.op (Δ[0] : SSet.{u + 1}) ≫ c = p' := hc
    rw [hc']
    dsimp only [p']
    rw [opFunctor.map_comp, ← Category.assoc]
    have hnat := (opFunctorCompOpFunctorIso.{u + 1}).inv.naturality p
    change p ≫ (opFunctorCompOpFunctorIso.app (presheaves A).op).inv =
      (opFunctorCompOpFunctorIso.app K).inv ≫ opFunctor.map (opFunctor.map p) at hnat
    rw [← hnat, Category.assoc]
    have hid : (opFunctorCompOpFunctorIso.app (presheaves A).op).inv ≫
        opFunctor.map (opFunctorCompOpFunctorIso.app (presheaves A)).hom = 𝟙 (presheaves A).op := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hid, Category.comp_id]
  exact ⟨q, hq_base, hq_lim⟩

private theorem opEdge_src {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    X.op.δ 1 (SSet.yonedaEquiv (edgeOp f)) = opObjEquiv.symm (edgeTarget f) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]
  change (edgeOp f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
  rw [edgeOp, NatTrans.comp_app, types_comp_apply]
  have h0 : (stdSimplex.opIso ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1) := by
    apply opObjEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h0]; rfl

private theorem opEdge_tgt {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    X.op.δ 0 (SSet.yonedaEquiv (edgeOp f)) = opObjEquiv.symm (edgeSource f) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]
  change (edgeOp f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
  rw [edgeOp, NatTrans.comp_app, types_comp_apply]
  have h1 : (stdSimplex.opIso ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0) := by
    apply opObjEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h1]; rfl

private def opEdgeOf {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    Edge (opObjEquiv.symm (edgeTarget f)) (opObjEquiv.symm (edgeSource f)) :=
  Edge.mk (SSet.yonedaEquiv (edgeOp f)) (opEdge_src f) (opEdge_tgt f)

/-- Data of the `(n + 1)`-st sphere cotensor of `overcategoryVertex (opEdgeOf f)` in
`(presheaves A).op_{/op(edgeSource f)}`. -/
private structure SphereCotensorData {A : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ) where
  q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const (opObjEquiv.symm (edgeSource f)) :
        (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op)
  κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const (opObjEquiv.symm (edgeSource f)) :
        (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op)
  hconst : IsConstantConeMorphism (overcategoryVertex (opEdgeOf f)) q κ
  hlim : IsLimitDiagram q

private def chooseSphereCotensorData {A : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ) :
    SphereCotensorData f n := by
  let : (presheaves A).op.Quasicategory := quasicategory_op
  let p : (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op :=
    SSet.const (opObjEquiv.symm (edgeSource f))
  let D := simplicialOvercategory p
  let : D.Quasicategory := quasicategory_simplicialOvercategory p
  let v : D _⦋0⦌ := overcategoryVertex (opEdgeOf f)
  let k : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ D := SSet.const v
  let r_ex := exists_limitDiagram_presheaves_op (small_boundary_rightCone n)
    (overcategoryJoinDiagram p k)
  let q_ex := exists_limitDiagram_overcategory p k r_ex.choose_spec.1 r_ex.choose_spec.2
  let κ_ex := q_ex.choose_spec.2.2.exists_isConstantConeMorphism q_ex.choose_spec.1
  exact ⟨q_ex.choose, κ_ex.choose, κ_ex.choose_spec, q_ex.choose_spec.2.2⟩

/-- Convert an edge in `X.op` back to an edge in `X`. -/
private def unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) : (Δ[1] : SSet.{u}) ⟶ X :=
  edgeOp e ≫ (opFunctorCompOpFunctorIso.app X).hom

private theorem edgeOp_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    edgeOp (unopEdge e) = e := by
  unfold unopEdge
  have h : edgeOp (edgeOp e ≫ (opFunctorCompOpFunctorIso.app X).hom) =
      edgeOp (edgeOp e) ≫ (opFunctorCompOpFunctorIso.app X.op).hom := by
    rw [edgeOp, Functor.map_comp, ← Category.assoc]; rfl
  rw [h]
  exact edgeOp_edgeOp e

private theorem unopEdge_edgeOp {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    unopEdge (edgeOp f) = f :=
  edgeOp_edgeOp f

/-- The family of sphere-cotensor lifting arrows associated to `f : Δ[1] ⟶ presheaves A`:
- at `n = 0`, it is `f` itself;
- at `n + 1`, it is the opposite of the constant-cone edge `v ⟶ v ^ ∂Δ[n + 1]` in
  `(presheaves A).op_{/op(edgeSource f)}` projected to `(presheaves A).op`. -/
def sphereLiftArrow {A : SSet.{u}} (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
  match n with
  | 0 => f
  | n + 1 =>
    let d := chooseSphereCotensorData f n
    let π := simplicialOvercategoryProjection
      (SSet.const (opObjEquiv.symm (edgeSource f)) : (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op)
    unopEdge (SSet.yonedaEquiv.symm (d.hconst.apexEdge.map π).edge)

/-- Canonical isomorphism `(X.op_{/op x}).op ≅ X_{x/}` and its action on undercategory edges. -/
private noncomputable def overOpToUnderIso {X : SSet.{u}} (x : X _⦋0⦌) :
    (simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op)).op ≅
      simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
  let pOp : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
  let pX : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have hcompat : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map pOp ≫
      (opFunctorCompOpFunctorIso.app X).hom = pX := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp]
    change opObjEquiv (pOp.app (op ⦋0⦌) (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv))) = x
    rw [const_app_zero, Equiv.apply_symm_apply]
  have hcompat_inv : (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ pX ≫
      (opFunctorCompOpFunctorIso.app X).inv = opFunctor.map pOp := by
    rw [← hcompat, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact simplicialOvercategoryOpIso pOp ≪≫
    { hom := simplicialUndercategoryChange (opFunctor.map pOp)
        (stdSimplex.opIso ⦋0⦌).inv (opFunctorCompOpFunctorIso.app X).hom hcompat
      inv := simplicialUndercategoryChange pX
        (stdSimplex.opIso ⦋0⦌).hom (opFunctorCompOpFunctorIso.app X).inv hcompat_inv
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv (opFunctor.map pOp) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (opFunctor.map pOp) _ _ _),
          simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          show ((stdSimplex.opIso ⦋0⦌).hom ×ₘ 𝟙 _) ≫
            ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) = 𝟙 _ from by ext <;> simp,
          CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv pX _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange pX _ _ _),
          simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          show ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) ≫
            ((stdSimplex.opIso ⦋0⦌).hom ×ₘ 𝟙 _) = 𝟙 _ from by ext; simp,
          CategoryTheory.Functor.map_id, Category.id_comp] }

private theorem op_delta0_eval {w : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op} :
    stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ w))) =
      (opObjEquiv (SSet.yonedaEquiv w)) (0 : Fin 2) := by
  rw [stdSimplex.yonedaEquiv_δ_comp]; rfl

private theorem op_delta1_eval {w : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op} :
    stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ w))) =
      (opObjEquiv (SSet.yonedaEquiv w)) (1 : Fin 2) := by
  rw [stdSimplex.yonedaEquiv_δ_comp]; rfl

private theorem eq_of_δ0_δ1_op {u v : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op}
    (hδ0 : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (0 : Fin 2) ≫ v)
    (hδ1 : stdSimplex.δ (1 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ v) :
    u = v := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.ext; intro j; fin_cases j
  · exact op_delta0_eval.symm.trans
      ((congrArg (fun f ↦ stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv f))) hδ0).trans
        op_delta0_eval)
  · exact op_delta1_eval.symm.trans
      ((congrArg (fun f ↦ stdSimplex.obj₀Equiv (opObjEquiv (SSet.yonedaEquiv f))) hδ1).trans
        op_delta1_eval)

private theorem simplicialJoinStdIso_zero_zero_op :
    (simplicialJoinStdIso.{u} 0 0).hom ≫
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso 0 0).inv =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv := by
  rw [← Iso.eq_inv_comp]
  change (stdSimplex.opIso ⦋1⦌).inv ≫ (opFunctor.mapIso (simplicialJoinStdIso 0 0)).inv = _
  rw [Iso.comp_inv_eq]
  apply eq_of_δ0_δ1_op
  · rw [δ_comp_opIso_inv (0 : Fin 2), show (0 : Fin 2).rev = 1 from rfl,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, δ₀_comp_joinStdIso_0_0_inv,
      simplicialJoinInr_naturality, Category.assoc, Category.assoc]
    refine congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ?_
    rw [← Category.assoc]
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u}).op Δ[0].op ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv =
        opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
      (Iso.comp_inv_eq _).2 (simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) Δ[0]).symm
    rw [hInr]
    change opFunctor.map (stdSimplex.δ 1) =
      opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) ≫
        opFunctor.map (simplicialJoinStdIso 0 0).hom
    rw [← opFunctor.map_comp,
      show simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (1 : Fin 2) from
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
  · rw [δ_comp_opIso_inv (1 : Fin 2), show (1 : Fin 2).rev = 0 from rfl,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, δ₁_comp_joinStdIso_0_0_inv,
      simplicialJoinInl_naturality, Category.assoc, Category.assoc]
    refine congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ?_
    rw [← Category.assoc]
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u}).op Δ[0].op ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv =
        opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
      (Iso.comp_inv_eq _).2 (simplicialJoinOpIso_inr (Δ[0] : SSet.{u}) Δ[0]).symm
    rw [hInl]
    change opFunctor.map (stdSimplex.δ 0) =
      opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
        opFunctor.map (simplicialJoinStdIso 0 0).hom
    rw [← opFunctor.map_comp,
      show simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) from
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]

private theorem undercategoryEdge_overOpToUnderIso {X : SSet.{u}} (x : X _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌) :
    LocalEquivalences.undercategoryEdge ((overOpToUnderIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      unopEdge ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryVertexEquiv (SSet.const (opObjEquiv.symm x)) v).val) := by
  let pOp : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
  unfold LocalEquivalences.undercategoryEdge
  change (simplicialJoinStdIso 0 0).inv ≫ _ = _
  have hv1 : SSet.yonedaEquiv.symm ((overOpToUnderIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm v) ≫
        (overOpToUnderIso x).hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_map_op,
      Equiv.apply_symm_apply]
  rw [simplicialUndercategoryVertexEquiv_apply_val, hv1]
  dsimp only [overOpToUnderIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, simplicialUndercategoryHomEquiv_change,
    ← Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  have hsplit : (𝟙 (opFunctor.obj (Δ[0] : SSet.{u})) ×ₘ
      ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm v))) =
      (𝟙 (opFunctor.obj Δ[0]) ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (𝟙 (opFunctor.obj Δ[0]) ×ₘ opFunctor.map (SSet.yonedaEquiv.symm v)) := by
    ext <;> simp
  rw [hsplit, CategoryTheory.Functor.map_comp,
    Category.assoc (simplicialJoinBifunctor.map (𝟙 (opFunctor.obj Δ[0]) ×ₘ (stdSimplex.opIso ⦋0⦌).inv)),
    ← simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryOpIso_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val]
  dsimp only [unopEdge, edgeOp]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (opFunctorCompOpFunctorIso.app X).hom) ?_
  have hL : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}).op ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso 0 0).inv := by
    have h2 : simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) =
        simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}).op ×ₘ (stdSimplex.opIso ⦋0⦌).inv) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← h2, ← simplicialJoinStdIso_zero_zero_op,
      Iso.inv_hom_id_assoc]
  rw [← hL]
  simp only [Category.assoc]

/-- Every sphere-cotensor lifting arrow `sphereLiftArrow f n` belongs to the strongly saturated
closure of `S` whenever `f ∈ S`. -/
theorem sphereLiftArrow_mem_stronglySaturatedClosure {A : SSet.{u}}
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)}
    {f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A} (hf : f ∈ S) (n : ℕ) :
    sphereLiftArrow f n ∈ stronglySaturatedClosure.{u + 1, u} S := by
  let W := stronglySaturatedClosure.{u + 1, u} S
  have hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W :=
    isStronglySaturated_stronglySaturatedClosure S
  cases n with
  | zero => exact subset_stronglySaturatedClosure S hf
  | succ n =>
    let X := presheaves A
    let : X.op.Quasicategory := quasicategory_op
    let d := chooseSphereCotensorData f n
    let x := edgeSource f
    let pOp : (Δ[0] : SSet.{u + 1}) ⟶ X.op := SSet.const (opObjEquiv.symm x)
    let pX : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const x
    let D := simplicialOvercategory pOp
    let : D.Quasicategory := quasicategory_simplicialOvercategory pOp
    let : D.op.Quasicategory := quasicategory_op
    let : (simplicialUndercategory pX).Quasicategory := quasicategory_simplicialUndercategory pX
    let π := simplicialOvercategoryProjection pOp
    let eD : (Δ[1] : SSet.{u + 1}) ⟶ D := SSet.yonedaEquiv.symm d.hconst.apexEdge.edge
    let σOp : (Δ[2] : SSet.{u + 1}) ⟶ X.op :=
      (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv pOp Δ[1] eD).val
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ X :=
      (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map σOp ≫ (opFunctorCompOpFunctorIso.app X).hom
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = sphereLiftArrow f (n + 1) := by
      have hface : stdSimplex.δ (2 : Fin 3) ≫ σOp = eD ≫ π := by
        dsimp only [σOp]
        rw [← Category.assoc, δ₂_comp_joinStdIso_1_0_inv, ← simplicialOvercategoryProjection_homEquiv]
      dsimp only [σ, sphereLiftArrow, unopEdge, edgeOp]
      rw [← Category.assoc, δ_comp_opIso_inv (0 : Fin 3), Category.assoc,
        ← opFunctor.map_comp_assoc, show (0 : Fin 3).rev = 2 from rfl, hface, Category.assoc]
      refine congrArg ((stdSimplex.opIso ⦋1⦌).inv ≫ · ≫ (opFunctorCompOpFunctorIso.app X).hom)
        (congrArg opFunctor.map ?_)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = f := by
      have hface : stdSimplex.δ (1 : Fin 3) ≫ σOp = edgeOp f := by
        dsimp only [σOp]
        rw [← Category.assoc, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc,
          ← simplicialOvercategoryHomEquiv_naturality]
        have hv : stdSimplex.δ (1 : Fin 2) ≫ eD = SSet.const (overcategoryVertex (opEdgeOf f)) := by
          dsimp only [eD]
          rw [d.hconst.apexEdge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
        rw [hv, ← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
          simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
        exact Equiv.symm_apply_apply _ _
      dsimp only [σ]
      rw [← Category.assoc, δ_comp_opIso_inv (1 : Fin 3), Category.assoc,
        ← opFunctor.map_comp_assoc, show (1 : Fin 3).rev = 1 from rfl, hface]
      exact unopEdge_edgeOp f
    have hδ2_mem : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ W := by
      let eD_to_under : D.op ≅ simplicialUndercategory pX := overOpToUnderIso x
      let qX : simplicialRightCone (∂Δ[n + 1] : SSet.{u + 1}).op ⟶ simplicialUndercategory pX :=
        oppositeLimitConeDiagram d.q ≫ eD_to_under.hom
      have hqX_colim : IsColimitDiagram qX :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso eD_to_under.hom) (oppositeLimitConeDiagram d.q)).2
          ((isLimitDiagram_iff_isColimitDiagram_opposite d.q).1 d.hlim)
      have hInitX : HasInitialObject X :=
        hasInitialObject_of_admitsSmallColimits (printedPresheaves_admitsSmallColimits A)
      have hKsmall : FunctorToTypes.Small.{u} (∂Δ[n + 1] : SSet.{u + 1}).op :=
        fun m ↦ small_boundary (n + 1) (op (SimplexCategory.rev.obj m.unop))
      have hApex_mem := hW.undercategory_colimit hInitX hKsmall qX hqX_colim (fun k ↦ by
        have hdiag : simplicialRightConeDiagram.app (∂Δ[n + 1] : SSet.{u + 1}).op ≫ qX =
            opFunctor.map (simplicialLeftConeDiagram.app (∂Δ[n + 1] : SSet.{u + 1}) ≫ d.q) ≫
              eD_to_under.hom := by
          dsimp only [qX]
          rw [← Category.assoc, oppositeLimitConeDiagram, ← Category.assoc,
            simplicialLeftConeOpIso_inv_diagram, opFunctor.map_comp]
        rw [hdiag]
        have hbase : simplicialLeftConeDiagram.app (∂Δ[n + 1] : SSet.{u + 1}) ≫ d.q =
            SSet.const (overcategoryVertex (opEdgeOf f)) := d.hconst.inr_comp_target
        rw [hbase]
        have hv : (opFunctor.map (SSet.const (overcategoryVertex (opEdgeOf f))) ≫
            eD_to_under.hom).app (op ⦋0⦌) k =
            eD_to_under.hom.app (op ⦋0⦌) (opObjEquiv.symm (overcategoryVertex (opEdgeOf f))) := by
          rw [NatTrans.comp_app, types_comp_apply]
          congr 1
          apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]
          change (SSet.const (X := (∂Δ[n + 1] : SSet.{u + 1})) (overcategoryVertex (opEdgeOf f))).app
            (op ⦋0⦌) (opObjEquiv k) = _
          rw [SSet.const_app]
          have h0 : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
          change (D.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op) _ = _
          rw [h0]; simp
        change LocalEquivalences.undercategoryEdge
          ((opFunctor.map (SSet.const (overcategoryVertex (opEdgeOf f))) ≫ eD_to_under.hom).app
            (op ⦋0⦌) k) ∈ W
        rw [hv, undercategoryEdge_overOpToUnderIso x,
          simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
        have hf_eq : unopEdge (SSet.yonedaEquiv.symm (opEdgeOf f).edge) = f := by
          change unopEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f))) = f
          rw [Equiv.symm_apply_apply]
          exact unopEdge_edgeOp f
        rw [hf_eq]
        exact subset_stronglySaturatedClosure S hf)
      have hApex_eq : LocalEquivalences.undercategoryEdge
          (qX.app (op ⦋0⦌) (simplicialRightConeVertex (∂Δ[n + 1] : SSet.{u + 1}).op)) =
          stdSimplex.δ (2 : Fin 3) ≫ σ := by
        let w : D _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫ d.q)
        have hw_q : qX.app (op ⦋0⦌) (simplicialRightConeVertex (∂Δ[n + 1] : SSet.{u + 1}).op) =
            eD_to_under.hom.app (op ⦋0⦌) (opObjEquiv.symm w) := by
          have hapex_q : simplicialRightConePoint.app (∂Δ[n + 1] : SSet.{u + 1}).op ≫ qX =
              (stdSimplex.opIso ⦋0⦌).inv ≫
                opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫ d.q) ≫
                  eD_to_under.hom := by
            have hpt : simplicialRightConePoint.app (∂Δ[n + 1] : SSet.{u + 1}).op ≫
                (simplicialLeftConeOpIso (∂Δ[n + 1] : SSet.{u + 1})).inv =
                (stdSimplex.opIso ⦋0⦌).inv ≫
                  opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) := by
              rw [Iso.comp_inv_eq, Category.assoc]
              change LeanFormalizations.Quasicategories.simplicialJoinInr
                (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0] =
                (stdSimplex.opIso ⦋0⦌).inv ≫
                  (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0]
                    (∂Δ[n + 1] : SSet.{u + 1})) ≫
                    (simplicialJoinOpIso Δ[0] _).hom) ≫
                    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                      (𝟙 _ ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
              rw [simplicialJoinOpIso_inl,
                LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
                ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
            dsimp only [qX, oppositeLimitConeDiagram]
            rw [← Category.assoc, ← Category.assoc, hpt, Category.assoc, Category.assoc,
              ← opFunctor.map_comp_assoc]
          have hq_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ d.q =
              SSet.const w :=
            (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero w)
          rw [hq_inl] at hapex_q
          have hy := congrArg SSet.yonedaEquiv hapex_q
          rw [SSet.yonedaEquiv_comp] at hy
          dsimp only [simplicialRightConeVertex]
          rw [hy, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
          congr 1
          apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]
          exact const_app_zero w (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv))
        rw [hw_q, undercategoryEdge_overOpToUnderIso x]
        have hface : stdSimplex.δ (0 : Fin 3) ≫ σOp =
            (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv pOp w).val := by
          dsimp only [σOp]
          rw [← Category.assoc, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
            δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc,
            ← simplicialOvercategoryHomEquiv_naturality]
          have hv : stdSimplex.δ (0 : Fin 2) ≫ eD = SSet.const w := by
            dsimp only [eD, w]
            rw [d.hconst.apexEdge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
          rw [hv, ← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val]
        symm
        dsimp only [σ, unopEdge, edgeOp]
        rw [← Category.assoc, δ_comp_opIso_inv (2 : Fin 3), Category.assoc,
          ← opFunctor.map_comp_assoc, show (2 : Fin 3).rev = 0 from rfl, hface, Category.assoc]
      rwa [hApex_eq] at hApex_mem
    have h23 := (hW.twoOfThree σ).2.1 hδ2_mem (hδ1.symm ▸ subset_stronglySaturatedClosure S hf)
    rwa [hδ0] at h23

/-- Helper: if every `rightMappingSpace d (overcategoryVertex (opEdgeOf f))` over `V` is a
contractible Kan complex in `(presheaves A).op_{/op(edgeSource f)}`, then
`cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const V)` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_of_sliceFibers {X : SSet.{u}}
    [X.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ X) (V : X.op _⦋0⦌)
    (htriv_right : ∀ d : (simplicialOvercategory (SSet.const (opObjEquiv.symm (edgeSource f)) :
        (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌,
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) d = V →
      trivialKanFibrations (terminal.from (rightMappingSpace d (overcategoryVertex (opEdgeOf f))))) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const V)) := by
  let C := X.op
  let : C.Quasicategory := quasicategory_op
  let s : Edge (opObjEquiv.symm (edgeTarget f)) (opObjEquiv.symm (edgeSource f)) := opEdgeOf f
  let pOp : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (opObjEquiv.symm (edgeSource f))
  let D := simplicialOvercategory pOp
  let : D.Quasicategory := quasicategory_simplicialOvercategory pOp
  let π := simplicialOvercategoryProjection pOp
  let r₀ := cartesianEdgeFiberSquareTop (edgeOp f) (SSet.const V)
  have hr₀_rf : rightFibrations r₀ :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl _)
  have hδ0_eq : stdSimplex.δ (0 : Fin 2) ≫ edgeOp f = pOp := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
    exact opEdge_tgt f
  let e_tgt : simplicialOvercategory (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f) ≅ D :=
    eqToIso (congrArg simplicialOvercategory hδ0_eq)
  let k : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (overcategoryVertex s)
  have hk_diag : overcategoryJoinDiagram pOp k = (simplicialJoinStdIso 0 0).hom ≫ edgeOp f := by
    change (simplicialOvercategoryHomEquiv pOp Δ[0] (SSet.const (overcategoryVertex s))).val = _
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    change (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f)) = _
    rw [Equiv.symm_apply_apply]
  let e_src : simplicialOvercategory k ≅ simplicialOvercategory (edgeOp f) :=
    iteratedOvercategoryJoinIso pOp k ≪≫
      eqToIso (congrArg simplicialOvercategory hk_diag) ≪≫
        { hom := simplicialOvercategoryChange ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f)
            (simplicialJoinStdIso 0 0).inv (𝟙 C) (by simp [C])
          inv := simplicialOvercategoryChange (edgeOp f)
            (simplicialJoinStdIso 0 0).hom (𝟙 C) (by simp [C])
          hom_inv_id := by
            apply (simplicialOvercategoryHomEquiv ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f) _).injective
            apply Subtype.ext
            rw [simplicialOvercategoryHomEquiv_change,
              ← Category.id_comp (simplicialOvercategoryChange
                ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f) _ _ _),
              simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id,
              ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              show (𝟙 (simplicialOvercategory ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f)) ×ₘ
                  (simplicialJoinStdIso 0 0).hom) ≫
                (𝟙 (simplicialOvercategory ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f)) ×ₘ
                  (simplicialJoinStdIso 0 0).inv) = 𝟙 _ from by
                ext <;> simp,
              CategoryTheory.Functor.map_id, Category.id_comp]
          inv_hom_id := by
            apply (simplicialOvercategoryHomEquiv (edgeOp f) _).injective
            apply Subtype.ext
            rw [simplicialOvercategoryHomEquiv_change,
              ← Category.id_comp (simplicialOvercategoryChange (edgeOp f) _ _ _),
              simplicialOvercategoryHomEquiv_change, Category.comp_id, Category.comp_id,
              ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              show (𝟙 (simplicialOvercategory (edgeOp f)) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
                (𝟙 (simplicialOvercategory (edgeOp f)) ×ₘ (simplicialJoinStdIso 0 0).hom) = 𝟙 _ from by
                ext <;> simp,
              CategoryTheory.Functor.map_id, Category.id_comp] }
  have hsq : e_src.hom ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl ≫
      e_tgt.hom = simplicialOvercategoryProjection k := by
    apply (simplicialOvercategoryHomEquiv pOp _).injective
    apply Subtype.ext
    have hproj_eq : ∀ {T : SSet.{u}} (g : T ⟶ simplicialOvercategory k),
        overcategoryJoinDiagram pOp (g ≫ simplicialOvercategoryProjection k) =
          simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            overcategoryJoinDiagram (edgeOp f) (g ≫ e_src.hom) := by
      intro T g
      have h1 : overcategoryJoinDiagram (edgeOp f) (g ≫ e_src.hom) =
          simplicialJoinBifunctor.map (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
            (simplicialJoinAssociator T Δ[0] Δ[0]).inv ≫
              overcategoryJoinDiagram pOp (overcategoryJoinDiagram k g) := by
        dsimp only [e_src, Iso.trans_hom]
        rw [← Category.assoc, ← Category.assoc]
        have hchg := simplicialOvercategoryHomEquiv_change (r := edgeOp f)
          ((simplicialJoinStdIso 0 0).hom ≫ edgeOp f) (simplicialJoinStdIso 0 0).inv (𝟙 C)
          (by simp [C]) (g ≫ (iteratedOvercategoryJoinIso pOp k).hom ≫
            (eqToIso (congrArg simplicialOvercategory hk_diag)).hom)
        change (simplicialOvercategoryHomEquiv (edgeOp f) T _).val = _
        rw [Category.assoc g, hchg, Category.comp_id]
        have heq_aux : ∀ {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C} (h : q₁ = q₂)
            (u : T ⟶ simplicialOvercategory q₁),
            (simplicialOvercategoryHomEquiv q₂ T
              (u ≫ (eqToIso (congrArg simplicialOvercategory h)).hom)).val =
              overcategoryJoinDiagram q₁ u := by
          rintro q _ rfl u; simp [overcategoryJoinDiagram]
        have heq := heq_aux hk_diag (g ≫ (iteratedOvercategoryJoinIso pOp k).hom)
        rw [Category.assoc g] at heq
        rw [heq, overcategoryJoinDiagram_iteratedOvercategoryJoinIso]
      rw [h1, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
        δ₀_comp_joinStdIso_0_0_inv]
      have hassoc : simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
          (simplicialJoinAssociator T Δ[0] Δ[0]).inv =
          simplicialJoinBifunctor.map (simplicialJoinInl T Δ[0] ×ₘ 𝟙 Δ[0]) := by
        rw [Iso.comp_inv_eq]
        exact (simplicialJoinMapInl_comp_associator T Δ[0] Δ[0]).symm
      rw [hassoc, ← overcategoryJoinDiagram_comp, simplicialJoinInl_overcategoryJoinDiagram]
    have hcomm := hproj_eq (𝟙 (simplicialOvercategory k))
    rw [Category.id_comp, Category.id_comp] at hcomm
    change overcategoryJoinDiagram pOp (e_src.hom ≫
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl ≫ e_tgt.hom) = _
    have he_tgt : ∀ {T : SSet.{u}} (u : T ⟶ simplicialOvercategory (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)),
        overcategoryJoinDiagram pOp (u ≫ e_tgt.hom) =
          overcategoryJoinDiagram (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f) u := by
      intro T u
      generalize h : (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f) = q at hδ0_eq e_tgt u ⊢
      subst hδ0_eq; simp [e_tgt]
    rw [← Category.assoc, he_tgt]
    dsimp only [overcategoryJoinDiagram]
    rw [simplicialOvercategoryHomEquiv_restrict]
    exact hcomm.symm
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers r₀ hr₀_rf fun t ↦ ?_
  let t_D : (Δ[0] : SSet.{u}) ⟶ D := t ≫ pullback.fst _ _ ≫ e_tgt.hom
  let d : D _⦋0⦌ := SSet.yonedaEquiv t_D
  have hd_eq : t_D = SSet.const d := (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero d)
  have hd_π : π.app (op ⦋0⦌) d = V := by
    have h1 : t_D ≫ π = SSet.const V := by
      dsimp only [t_D]
      have hp_eq : ∀ {q₁ q₂ : (Δ[0] : SSet.{u}) ⟶ C} (h : q₁ = q₂),
          (eqToIso (congrArg simplicialOvercategory h)).hom ≫
            simplicialOvercategoryProjection q₂ = simplicialOvercategoryProjection q₁ := by
        rintro q _ rfl; simp
      rw [Category.assoc, Category.assoc, hp_eq hδ0_eq, pullback.condition, SSet.comp_const]
      exact SSet.comp_const t V
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [hd_eq, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hpb_r₀ : IsPullback (pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V))
      r₀ (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl)
      (pullback.fst (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V)) := by
    have hbig : IsPullback (pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V))
        (r₀ ≫ pullback.snd (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V))
        (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl ≫
          simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f))
        (SSet.const V) := by
      have hr_snd : r₀ ≫ pullback.snd (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V) =
          pullback.snd (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V) :=
        simplicialOvercategoryFiberRestrict_snd (stdSimplex.δ (0 : Fin 2)) rfl (SSet.const V)
      rw [hr_snd, simplicialOvercategoryRestrict_projection]
      exact IsPullback.of_hasPullback (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V)
    exact IsPullback.of_bot hbig (by rw [simplicialOvercategoryFiberRestrict_fst])
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V))
  have hpb_t : IsPullback
      (pullback.fst r₀ t ≫ pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V))
      (pullback.snd r₀ t)
      (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) rfl)
      (t ≫ pullback.fst (simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ edgeOp f)) (SSet.const V)) :=
    (IsPullback.of_hasPullback r₀ t).paste_horiz hpb_r₀
  have hpb_rm : IsPullback
      (pullback.fst r₀ t ≫ pullback.fst (simplicialOvercategoryProjection (edgeOp f)) (SSet.const V) ≫ e_src.inv)
      (pullback.snd r₀ t) (simplicialOvercategoryProjection k) (SSet.const d) :=
    hpb_t.of_iso (Iso.refl _) e_src.symm (Iso.refl _) e_tgt
      (by simp) (by simp) (by rw [← hsq]; simp) (by simp [hd_eq, t_D])
  let i_fib : pullback r₀ t ≅ rightMappingSpace d (overcategoryVertex s) := hpb_rm.isoPullback
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk i_fib (Iso.refl _) (terminal.hom_ext _ _))).2 (htriv_right d hd_π)

/-- **Sphere-cotensor locality criterion.** If an object `z ∈ presheaves A` satisfies the
homotopy-category extension property with respect to `sphereLiftArrow f n` for every `n : ℕ`,
then precomposition by `f` into `z` is an equivalence in `spaces`. -/
theorem isEquivalenceEdge_representedEdge_of_sphereLiftArrow_extensions {A : SSet.{u}}
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (z : (presheaves A) _⦋0⦌)
    (hExt : ∀ (n : ℕ)
      (φ : HomotopyCategory.mk (edgeSource (sphereLiftArrow f n)) ⟶ HomotopyCategory.mk z),
      ∃ ψ : HomotopyCategory.mk (edgeTarget (sphereLiftArrow f n)) ⟶ HomotopyCategory.mk z,
        homMk (simplicialEdge (sphereLiftArrow f n)) ≫ ψ = φ) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let X := presheaves A
  let C := X.op
  let : C.Quasicategory := quasicategory_op
  let V : C _⦋0⦌ := opObjEquiv.symm z
  let x := edgeSource f
  let y := edgeTarget f
  let s : Edge (opObjEquiv.symm y) (opObjEquiv.symm x) := opEdgeOf f
  let pOp : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const (opObjEquiv.symm x)
  let D := simplicialOvercategory pOp
  let : D.Quasicategory := quasicategory_simplicialOvercategory pOp
  let π := simplicialOvercategoryProjection pOp
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection pOp
  have hLiftOp : ∀ {a b : C _⦋0⦌} (e : Edge a b)
      (he : ∀ φ : HomotopyCategory.mk (edgeSource (unopEdge (SSet.yonedaEquiv.symm e.edge))) ⟶
          HomotopyCategory.mk z,
        ∃ ψ, homMk (simplicialEdge (unopEdge (SSet.yonedaEquiv.symm e.edge))) ≫ ψ = φ)
      (g : HomotopyCategory.mk V ⟶ HomotopyCategory.mk b),
      ∃ l : HomotopyCategory.mk V ⟶ HomotopyCategory.mk a, l ≫ homMk e = g := by
    intro a b e he g
    obtain ⟨ge, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    let eX := unopEdge (SSet.yonedaEquiv.symm e.edge)
    let gX := unopEdge (SSet.yonedaEquiv.symm ge.edge)
    have hsrc_gX : edgeSource gX = opObjEquiv b := by
      have h := opEdge_tgt gX
      rw [edgeOp_unopEdge, Equiv.apply_symm_apply] at h
      exact opObjEquiv.symm.injective (h.symm.trans ge.tgt_eq)
    have htgt_gX : edgeTarget gX = z := by
      have h := opEdge_src gX
      rw [edgeOp_unopEdge, Equiv.apply_symm_apply] at h
      exact opObjEquiv.symm.injective (h.symm.trans ge.src_eq)
    have hsrc_eX : edgeSource eX = opObjEquiv b := by
      have h := opEdge_tgt eX
      rw [edgeOp_unopEdge, Equiv.apply_symm_apply] at h
      exact opObjEquiv.symm.injective (h.symm.trans e.tgt_eq)
    let gEdge : Edge (edgeSource eX) z :=
      (simplicialEdge gX).ofEq (hsrc_gX.trans hsrc_eX.symm) htgt_gX
    obtain ⟨ψ, hψ⟩ := he (homMk gEdge)
    obtain ⟨ψe, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hψ
    let τOp : (Δ[2] : SSet.{u + 1}) ⟶ C :=
      (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm cs.simplex)
    have hτOp_0 : stdSimplex.δ (0 : Fin 3) ≫ τOp = SSet.yonedaEquiv.symm e.edge := by
      dsimp only [τOp]
      rw [← Category.assoc, δ_comp_opIso_inv (0 : Fin 3), Category.assoc,
        ← opFunctor.map_comp, show (0 : Fin 3).rev = 2 from rfl]
      have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm cs.simplex = eX := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₂]
        rfl
      rw [h2]
      exact edgeOp_unopEdge (SSet.yonedaEquiv.symm e.edge)
    have hτOp_1 : stdSimplex.δ (1 : Fin 3) ≫ τOp = SSet.yonedaEquiv.symm ge.edge := by
      dsimp only [τOp]
      rw [← Category.assoc, δ_comp_opIso_inv (1 : Fin 3), Category.assoc,
        ← opFunctor.map_comp, show (1 : Fin 3).rev = 1 from rfl]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm cs.simplex = gX := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₁]
        rfl
      rw [h1]
      exact edgeOp_unopEdge (SSet.yonedaEquiv.symm ge.edge)
    let le : Edge V a := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τOp))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
          Category.assoc, hτOp_1, ge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.yonedaEquiv_const]; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
          Category.assoc, hτOp_0, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.yonedaEquiv_const])
    refine ⟨homMk le, ?_⟩
    apply HomotopyCategory.homMk_comp_homMk
    exact
      { simplex := SSet.yonedaEquiv τOp
        d₂ := by
          change C.δ 2 (SSet.yonedaEquiv τOp) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
        d₀ := by
          change C.δ 0 (SSet.yonedaEquiv τOp) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτOp_0, Equiv.apply_symm_apply]; rfl
        d₁ := by
          change C.δ 1 (SSet.yonedaEquiv τOp) = _
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτOp_1, Equiv.apply_symm_apply]; rfl }
  have hrlp_left (g : Edge V (opObjEquiv.symm x)) :
      (monomorphisms SSet.{u + 1}).rlp
        (terminal.from (leftMappingSpace (overcategoryVertex g) (overcategoryVertex s))) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {φ φ'} _ ↦ ?_⟩
    suffices ∃ ψ : (Δ[n] : SSet.{u + 1}) ⟶
        leftMappingSpace (overcategoryVertex g) (overcategoryVertex s),
        (SSet.boundary n).ι ≫ ψ = φ by
      obtain ⟨ψ, hψ⟩ := this
      exact ⟨⟨ψ, hψ, terminal.hom_ext _ _⟩⟩
    cases n with
    | zero =>
      have hf_eq : unopEdge (SSet.yonedaEquiv.symm s.edge) = f := by
        change unopEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f))) = f
        rw [Equiv.symm_apply_apply]
        exact unopEdge_edgeOp f
      have hExt0 : ∀ φ : HomotopyCategory.mk (edgeSource (unopEdge (SSet.yonedaEquiv.symm s.edge))) ⟶
          HomotopyCategory.mk z,
        ∃ ψ, homMk (simplicialEdge (unopEdge (SSet.yonedaEquiv.symm s.edge))) ≫ ψ = φ := by
        have h0 := hExt 0
        change ∀ φ : HomotopyCategory.mk (edgeSource f) ⟶ HomotopyCategory.mk z,
          ∃ ψ, homMk (simplicialEdge f) ≫ ψ = φ at h0
        revert h0
        generalize unopEdge (SSet.yonedaEquiv.symm s.edge) = u at hf_eq ⊢
        subst hf_eq
        exact id
      obtain ⟨l, hl⟩ := hLiftOp s hExt0 (homMk g)
      obtain ⟨l, rfl⟩ := exists_edge_of_homotopyCategory_hom l
      obtain ⟨e, -⟩ := exists_edge_overcategoryVertex hl
      have h₁ : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge =
            SSet.const (overcategoryVertex g) := by
        rw [← Category.assoc,
          show simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (1 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
          e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      have h₂ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge =
            SSet.const (overcategoryVertex s) := by
        rw [← Category.assoc,
          show simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (0 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
          e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      refine ⟨(leftMappingSpaceHomEquiv _ _ _).symm ⟨_, h₁, h₂⟩, ?_⟩
      ext
    | succ n =>
      let d := chooseSphereCotensorData f n
      let e := leftMappingSpaceHomEquiv (X := D) (∂Δ[n + 1] : SSet.{u + 1})
        (overcategoryVertex g) (overcategoryVertex s)
      obtain ⟨G, hG, hG'⟩ := d.hconst.exists_cone_extension hπ (SSet.boundary (n + 1)).ι d.hlim
        (e φ).val (e φ).property.2 (a := V) (by
          refine (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ π) (e φ).property.1).trans ((SSet.const_comp _ _).trans ?_))
          exact congrArg _ (simplicialOvercategoryProjection_overcategoryVertex g))
        (hLiftOp (d.hconst.apexEdge.map π) (hExt (n + 1)))
      refine ⟨(leftMappingSpaceHomEquiv (X := D) _ _ _).symm ⟨G, ?_, hG⟩, ?_⟩
      · refine Eq.trans ?_ (e φ).property.1
        refine Eq.trans ?_ (congrArg (simplicialJoinInl _ _ ≫ ·) hG')
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact congrArg (· ≫ G) ((Category.id_comp _).symm.trans
          (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.boundary (n + 1)).ι).symm)
      · apply e.injective
        apply Subtype.ext
        refine (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_naturality _ _ _ _).trans ?_
        rw [Equiv.apply_symm_apply]
        exact hG'
  have htriv_right (d : D _⦋0⦌) (hd : π.app (op ⦋0⦌) d = V) :
      trivialKanFibrations (terminal.from (rightMappingSpace d (overcategoryVertex s))) := by
    let g : Edge V (opObjEquiv.symm x) := (overVertexEdgeStruct (opObjEquiv.symm x) d).ofEq hd rfl
    have hg : overcategoryVertex g = d := by
      have h1 := overcategoryVertex_overVertexEdgeStruct (opObjEquiv.symm x) d
      have h2 : g.edge = (overVertexEdgeStruct (opObjEquiv.symm x) d).edge := rfl
      rw [← h1]
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
        simplicialOvercategoryVertexEquiv_overcategoryVertex, h2]
    have h := hrlp_left g
    rw [hg] at h
    obtain ⟨m, hm⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace d
      (overcategoryVertex s)
    have := rightMappingSpace_kanComplex d (overcategoryVertex s)
    have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex d (overcategoryVertex s)
    rw [← trivialKanFibrations_eq_rlp_monomorphisms,
      ← simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations] at h
    exact (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _).1
      ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hm)).2 h)
  have hcart := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_sliceFibers f V htriv_right
  rw [← isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge,
    ← map_edgePrecomp_eq_eHomWhiskerRight,
    isIso_map_edgePrecomp_iff_representableSectionRestriction,
    ← coneFiberRestriction_iff_representableSectionRestriction,
    hasSimplicialHomotopyInverse_under_iff_overOp]
  exact hasSimplicialHomotopyInverse_of_trivialKanFibrations hcart

/-! ### Section 3: Smallness of `h(presheaves A)` hom-sets and one-step small-object pushout -/

/-- Every hom-set in the homotopy category of `presheaves A` is `u`-small. -/
theorem small_hom_presheaves_homotopyCategory {A : SSet.{u}}
    (x y : (presheaves A) _⦋0⦌) :
    Small.{u} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  obtain ⟨K, hK, _, g, hg⟩ := locallySmall_printedPresheaves A x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  obtain ⟨g', -, hgg'⟩ := (hasSimplicialHomotopyInverse_iff_geometric g).2 hg
  let edgeOfVert (v : (rightMappingSpace x y) _⦋0⦌) : Edge x y :=
    let e : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A :=
      (simplicialJoinStdIso 0 0).inv ≫
        (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y (SSet.const v)).val
    Edge.mk (SSet.yonedaEquiv e)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        dsimp only [e]
        rw [← Category.assoc, δ₁_comp_joinStdIso_0_0_inv,
          (rightMappingSpaceHomEquiv _ x y (SSet.const v)).property.1, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        dsimp only [e]
        rw [← Category.assoc, δ₀_comp_joinStdIso_0_0_inv,
          (rightMappingSpaceHomEquiv _ x y (SSet.const v)).property.2, SSet.yonedaEquiv_const])
  have hsame (γ : (Δ[1] : SSet.{u + 1}) ⟶ rightMappingSpace x y) :
      homMk (edgeOfVert (edgeSource γ)) = homMk (edgeOfVert (edgeTarget γ)) := by
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves A :=
      (simplicialJoinStdIso 1 0).inv ≫ (rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 1}) x y γ).val
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const x := by
      dsimp only [σ]
      rw [← Category.assoc, δ₂_comp_joinStdIso_1_0_inv,
        (rightMappingSpaceHomEquiv _ x y γ).property.1]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (edgeOfVert (edgeSource γ)).edge := by
      dsimp only [σ, edgeOfVert]
      change stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫ _ =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
      rw [Equiv.symm_apply_apply, ← Category.assoc,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc]
      congr 1
      have hn := rightMappingSpaceHomEquiv_naturality x y (stdSimplex.δ (1 : Fin 2)) γ
      rw [← hn, stdSimplex.δ_one_eq_const, SSet.const_comp]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (edgeOfVert (edgeTarget γ)).edge := by
      dsimp only [σ, edgeOfVert]
      change stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫ _ =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
      rw [Equiv.symm_apply_apply, ← Category.assoc,
        show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        δ_castSucc_comp_joinStdIso_1_0_inv, Category.assoc]
      congr 1
      have hn := rightMappingSpaceHomEquiv_naturality x y (stdSimplex.δ (0 : Fin 2)) γ
      rw [← hn, stdSimplex.δ_zero_eq_const, SSet.const_comp]
    have hcomp : homMk (Edge.id x) ≫ homMk (edgeOfVert (edgeTarget γ)) =
        homMk (edgeOfVert (edgeSource γ)) := by
      apply HomotopyCategory.homMk_comp_homMk
      exact
        { simplex := SSet.yonedaEquiv σ
          d₂ := by
            change (presheaves A).δ 2 (SSet.yonedaEquiv σ) = (presheaves A).σ 0 x
            rw [← stdSimplex.yonedaEquiv_δ_comp, h2]
            change ((SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A).app (op ⦋1⦌))
              (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (presheaves A).σ 0 x
            rw [SSet.const_app]
            exact congrArg (fun u : ⦋1⦌ ⟶ ⦋0⦌ ↦ (presheaves A).map u.op x) (Subsingleton.elim _ _)
          d₀ := by
            change (presheaves A).δ 0 (SSet.yonedaEquiv σ) = _
            rw [← stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply]; rfl
          d₁ := by
            change (presheaves A).δ 1 (SSet.yonedaEquiv σ) = _
            rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply]; rfl }
    rw [← hcomp, HomotopyCategory.homMk_id, Category.id_comp]
  let : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
  apply small_of_surjective (f := fun k : K _⦋0⦌ ↦ homMk (edgeOfVert (g.app (op ⦋0⦌) k)))
  intro φ
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  let a : { m : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ presheaves A //
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ m = SSet.const x ∧
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ m = SSet.const y } :=
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge,
      by
        rw [← Category.assoc,
          show simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (1 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
          e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl,
      by
        rw [← Category.assoc,
          show simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (0 : Fin 2) from
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
          e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl⟩
  let v : (rightMappingSpace x y) _⦋0⦌ :=
    SSet.yonedaEquiv ((rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y).symm a)
  have hv_edge : edgeOfVert v = e := by
    apply Edge.ext
    dsimp only [edgeOfVert]
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y (SSet.const v)).val) = e.edge
    have hc : SSet.const v = (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 1}) x y).symm a := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact Equiv.symm_apply_apply _ _
    rw [hc, Equiv.apply_symm_apply]
    dsimp only [a]
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  obtain ⟨H⟩ := hgg'
  let γ : (Δ[1] : SSet.{u + 1}) ⟶ rightMappingSpace x y :=
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.h
  have hγ0 : edgeSource γ = g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) v) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ γ = SSet.const (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) v)) := by
      dsimp only [γ]
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
          SSet.const v ≫ SSet.ι₀ from by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const],
        Category.assoc, H.h₀, SSet.const_comp]
      rfl
    rw [edgeSource_eq_yonedaEquiv_δ₁, h1, SSet.yonedaEquiv_const]
  have hγ1 : edgeTarget γ = v := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.const v := by
      dsimp only [γ]
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
          SSet.const v ≫ SSet.ι₁ from by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const],
        Category.assoc, H.h₁, Category.comp_id]
    rw [edgeTarget_eq_yonedaEquiv_δ₀, h1, SSet.yonedaEquiv_const]
  refine ⟨g'.app (op ⦋0⦌) v, ?_⟩
  change homMk (edgeOfVert (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) v))) = homMk e
  rw [← hγ0, hsame γ, hγ1, hv_edge]

/-- The cone poset `Option (ULift J)` with `some j < none`. -/
private abbrev ConePoset (J : Type u) := Option (ULift.{u + 1, u} J)

private instance (J : Type u) : PartialOrder (ConePoset J) where
  le a b := a = b ∨ b = none
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact hbc
    · rcases hbc with rfl | rfl <;> exact Or.inr rfl
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rfl
    · rcases hba with rfl | h
      · rfl
      · exact h

private theorem small_nerve_discrete (J : Type u) :
    FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{u + 1, u} J))) := by
  intro d
  rcases d with ⟨m⟩
  apply small_of_injective (f := fun s : (nerve (Discrete (ULift.{u + 1, u} J))).obj (op m) ↦
    (s.obj 0).as.down)
  intro s₁ s₂ h
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have h₁ : (s₁.obj 0).as = (s₁.obj i).as :=
    Discrete.eq_of_hom (s₁.map (homOfLE (Fin.zero_le i)))
  have h₂ : (s₂.obj 0).as = (s₂.obj i).as :=
    Discrete.eq_of_hom (s₂.map (homOfLE (Fin.zero_le i)))
  exact Discrete.ext (h₁.symm.trans ((ULift.ext h).trans h₂))

private def joinToConePosetFunctor (J : Type u) :
    Join (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1)) ⥤ ConePoset J where
  obj x := match x with
    | .left a => some a.as
    | .right _ => none
  map {x y} f := by
    cases x with
    | left a =>
      cases y with
      | left b =>
        exact homOfLE (Or.inl (congrArg some (Discrete.eq_of_hom f.down)))
      | right _ => exact homOfLE (Or.inr rfl)
    | right _ =>
      cases y with
      | left _ => exact False.elim f.elim
      | right _ => exact homOfLE (Or.inr rfl)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem joinDiscreteFin1_hom_subsingleton (J : Type u)
    (a b : Join (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))) :
    Subsingleton (a ⟶ b) := by
  cases a with
  | left a => cases b with
    | left b => exact ⟨fun f g ↦ congrArg ULift.up (Subsingleton.elim f.down g.down)⟩
    | right b => exact ⟨fun _ _ ↦ rfl⟩
  | right a => cases b with
    | left b => exact ⟨fun f _ ↦ f.elim⟩
    | right b => exact ⟨fun f g ↦ congrArg ULift.up (Subsingleton.elim f.down g.down)⟩

private def conePosetToJoinFunctor (J : Type u) :
    ConePoset J ⥤ Join (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1)) :=
  letI := joinDiscreteFin1_hom_subsingleton J
  { obj := fun x ↦ match x with
      | some a => Join.left ⟨a⟩
      | none => Join.right ⟨(0 : Fin 1)⟩
    map := fun {x y} f ↦ by
      cases x with
      | some a =>
        cases y with
        | some b =>
          have hab : a = b := by
            rcases leOfHom f with h | h
            · exact Option.some.inj h
            · cases h
          exact ULift.up (eqToHom (congrArg Discrete.mk hab))
        | none => exact Join.edge _ _
      | none =>
        cases y with
        | some _ => exact False.elim (by rcases leOfHom f with h | h <;> cases h)
        | none => exact 𝟙 _
    map_id := fun _ ↦ Subsingleton.elim _ _
    map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Canonical isomorphism `simplicialRightCone (nerve (Discrete (ULift J))) ≅ nerve (ConePoset J)`. -/
private def discreteRightConeIso (J : Type u) :
    simplicialRightCone (nerve (Discrete (ULift.{u + 1, u} J))) ≅ nerve (ConePoset J) :=
  letI := joinDiscreteFin1_hom_subsingleton J
  let hnerve : nerve (Join (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))) ≅
      nerve (ConePoset J) :=
    { hom := nerveMap (joinToConePosetFunctor J)
      inv := nerveMap (conePosetToJoinFunctor J)
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show (conePosetToJoinFunctor J).obj ((joinToConePosetFunctor J).obj (s.obj i)) = s.obj i
        cases h : s.obj i with
        | left a => rfl
        | right u => rcases u with ⟨u⟩; fin_cases u; rfl
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show (joinToConePosetFunctor J).obj ((conePosetToJoinFunctor J).obj (s.obj i)) = s.obj i
        cases h : s.obj i <;> rfl }
  simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (stdSimplex.isoNerve 0)) ≪≫
    (nerveJoinIso (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))).symm ≪≫ hnerve

private theorem discreteRightConeIso_inl (J : Type u) :
    simplicialRightConeDiagram.app (nerve (Discrete (ULift.{u + 1, u} J))) ≫
      (discreteRightConeIso J).hom =
        nerveMap (Join.inclLeft (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1)) ⋙
          joinToConePosetFunctor J) := by
  dsimp only [discreteRightConeIso, Iso.trans_hom]
  change simplicialJoinInl _ _ ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve 0).hom) ≫
    (nerveJoinIso (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))).inv ≫
    nerveMap (joinToConePosetFunctor J) = _
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc]
  have hInl : simplicialJoinInl (nerve (Discrete (ULift.{u + 1, u} J)))
        (nerve (ULift.{u + 1} (Fin 1))) ≫
      (nerveJoinIso (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))).inv =
      nerveMap (Join.inclLeft (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))) :=
    nerveJoinIso_inl _ _
  rw [hInl]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem discreteRightConeIso_inr (J : Type u) :
    simplicialRightConePoint.app (nerve (Discrete (ULift.{u + 1, u} J))) ≫
      (discreteRightConeIso J).hom =
        SSet.const (ComposableArrows.mk₀ (none : ConePoset J) : (nerve (ConePoset J)) _⦋0⦌) := by
  dsimp only [discreteRightConeIso, Iso.trans_hom]
  change simplicialJoinInr _ _ ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve 0).hom) ≫
    (nerveJoinIso (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))).inv ≫
    nerveMap (joinToConePosetFunctor J) = _
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _)]
  have hInr : simplicialJoinInr (nerve (Discrete (ULift.{u + 1, u} J)))
        (nerve (ULift.{u + 1} (Fin 1))) ≫
      (nerveJoinIso (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))).inv =
      nerveMap (Join.inclRight (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1))) :=
    nerveJoinIso_inr _ _
  rw [hInr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-- Build a cocone `nerve (ConePoset J) ⟶ X` from a family of edges `e : J → (Δ[1] ⟶ X)` all
having the same target `x`. -/
private def coneOfEdges {X : SSet.{u + 1}} {J : Type u} (x : X _⦋0⦌)
    (e : J → ((Δ[1] : SSet.{u + 1}) ⟶ X)) (htgt : ∀ j, edgeTarget (e j) = x) :
    nerve (ConePoset J) ⟶ X where
  app d := TypeCat.ofHom fun s ↦
    match s.obj 0 with
    | none =>
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    | some j =>
      let f : d.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if s.obj i = none then 1 else 0, by
        intro a b hab
        by_cases ha : s.obj a = none
        · have hb : s.obj b = none := by
            rcases leOfHom (s.map (homOfLE hab)) with h | h
            · rw [← h, ha]
            · exact h
          simp [ha, hb]
        · simp [ha]⟩
      (e j.down).app d (stdSimplex.objEquiv.symm f)
  naturality := by
    intro d₁ d₂ u
    apply ConcreteCategory.hom_ext; intro s
    dsimp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    have hconst_edge (j : J) (f : d₂.unop ⟶ ⦋1⦌) (hf : ∀ i, f.toOrderHom i = 1) :
        (e j).app d₂ (stdSimplex.objEquiv.symm f) =
          (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X).app d₂
            (stdSimplex.objEquiv.symm (SimplexCategory.const d₂.unop ⦋0⦌ 0)) := by
      have hfac : f = SimplexCategory.const d₂.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        apply SimplexCategory.Hom.ext; ext i; exact congrArg Fin.val (hf i)
      have he0 : stdSimplex.δ (0 : Fin 2) ≫ e j = SSet.const x := by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
        exact congrArg SSet.const (htgt j)
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app he0 d₂) (stdSimplex.objEquiv.symm (SimplexCategory.const d₂.unop ⦋0⦌ 0))
      rw [NatTrans.comp_app, types_comp_apply] at hnat
      rw [← hnat]
      congr 1
      apply stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact hfac
    cases h0 : s.obj 0 with
    | none =>
      have h0' : ((nerve (ConePoset J)).map u s).obj 0 = none := by
        change s.obj (u.unop.toOrderHom 0) = none
        rcases leOfHom (s.map (homOfLE (Fin.zero_le (u.unop.toOrderHom 0)))) with h | h
        · rw [← h, h0]
        · exact h
      rw [h0']
      dsimp only
      have hnat := ConcreteCategory.congr_hom
        ((SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X).naturality u)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
      rw [types_comp_apply, types_comp_apply] at hnat
      rw [← hnat]
      exact congrArg _ (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    | some j =>
      cases h0' : ((nerve (ConePoset J)).map u s).obj 0 with
      | none =>
        have hnat := ConcreteCategory.congr_hom ((e j.down).naturality u)
          (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i ↦ if s.obj i = none then 1 else 0, by
            intro a b hab
            by_cases ha : s.obj a = none
            · have hb : s.obj b = none := by
                rcases leOfHom (s.map (homOfLE hab)) with h | h
                · rw [← h, ha]
                · exact h
              simp [ha, hb]
            · simp [ha]⟩))
        rw [types_comp_apply, types_comp_apply] at hnat
        rw [← hnat]
        symm
        apply hconst_edge j.down
        intro i
        have hi : s.obj (u.unop.toOrderHom i) = none := by
          have hle : u.unop.toOrderHom 0 ≤ u.unop.toOrderHom i := u.unop.toOrderHom.monotone (Fin.zero_le i)
          rcases leOfHom (s.map (homOfLE hle)) with h | h
          · rw [← h]; exact h0'
          · exact h
        change (if s.obj (u.unop.toOrderHom i) = none then (1 : Fin 2) else 0) = 1
        simp [hi]
      | some j' =>
        have hjj : j = j' := by
          have hle := leOfHom (s.map (homOfLE (Fin.zero_le (u.unop.toOrderHom 0))))
          change s.obj (u.unop.toOrderHom 0) = some j' at h0'
          rw [h0, h0'] at hle
          rcases hle with h | h
          · exact Option.some.inj h
          · cases h
        subst hjj
        have hnat := ConcreteCategory.congr_hom ((e j.down).naturality u)
          (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i ↦ if s.obj i = none then 1 else 0, by
            intro a b hab
            by_cases ha : s.obj a = none
            · have hb : s.obj b = none := by
                rcases leOfHom (s.map (homOfLE hab)) with h | h
                · rw [← h, ha]
                · exact h
              simp [ha, hb]
            · simp [ha]⟩))
        rw [types_comp_apply, types_comp_apply] at hnat
        dsimp only
        rw [← hnat]
        exact congrArg _ (stdSimplex.objEquiv.injective rfl)

private theorem coneOfEdges_leg {X : SSet.{u + 1}} {J : Type u} (x : X _⦋0⦌)
    (e : J → ((Δ[1] : SSet.{u + 1}) ⟶ X)) (htgt : ∀ j, edgeTarget (e j) = x) (j : J) :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map
        (SSet.const (ComposableArrows.mk₀ ⟨ULift.up j⟩ :
          (nerve (Discrete (ULift.{u + 1, u} J))) _⦋0⦌) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (discreteRightConeIso J).hom ≫ coneOfEdges x e htgt = e j := by
  let K : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1, u} J))
  let vj : K _⦋0⦌ := ComposableArrows.mk₀ ⟨ULift.up j⟩
  let legCone : (Δ[1] : SSet.{u + 1}) ⟶ nerve (ConePoset J) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const vj ×ₘ 𝟙 Δ[0]) ≫ (discreteRightConeIso J).hom
  have hleg_δ1 : stdSimplex.δ (1 : Fin 2) ≫ legCone =
      SSet.const (ComposableArrows.mk₀ (some (ULift.up j) : ConePoset J) :
        (nerve (ConePoset J)) _⦋0⦌) := by
    dsimp only [legCone]
    rw [← Category.assoc, ← Category.assoc, δ₁_comp_joinStdIso_0_0_inv,
      simplicialJoinInl_naturality, Category.assoc,
      show simplicialJoinInl K Δ[0] ≫ (discreteRightConeIso J).hom =
        simplicialRightConeDiagram.app K ≫ (discreteRightConeIso J).hom from rfl,
      discreteRightConeIso_inl J, SSet.const_comp]
    apply congrArg SSet.const
    exact ComposableArrows.ext₀ rfl
  have hleg_δ0 : stdSimplex.δ (0 : Fin 2) ≫ legCone =
      SSet.const (ComposableArrows.mk₀ (none : ConePoset J) : (nerve (ConePoset J)) _⦋0⦌) := by
    dsimp only [legCone]
    rw [← Category.assoc, ← Category.assoc, δ₀_comp_joinStdIso_0_0_inv,
      simplicialJoinInr_naturality, Category.id_comp]
    exact discreteRightConeIso_inr J
  have h0 : (SSet.yonedaEquiv legCone).obj 0 = some (ULift.up j) := by
    change ((nerve (ConePoset J)).δ 1 (SSet.yonedaEquiv legCone)).obj 0 = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, hleg_δ1, SSet.yonedaEquiv_const]
    rfl
  have h1' : (SSet.yonedaEquiv legCone).obj 1 = none := by
    change ((nerve (ConePoset J)).δ 0 (SSet.yonedaEquiv legCone)).obj 0 = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, hleg_δ0, SSet.yonedaEquiv_const]
    rfl
  rw [← Category.assoc, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (legCone ≫ coneOfEdges x e htgt) = SSet.yonedaEquiv (e j)
  rw [SSet.yonedaEquiv_comp]
  dsimp only [coneOfEdges, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw [h0]
  dsimp only
  have hid : SimplexCategory.Hom.mk ⟨fun t : Fin 2 ↦
      if (SSet.yonedaEquiv legCone).obj t = none then (1 : Fin 2) else 0, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [h0, h1'] at hab ⊢⟩ = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext t; fin_cases t <;> simp [h0, h1']
  rw [hid]; rfl

/-- Construct a coherent pushout square `F : Δ[1] ⟶ (ihom Δ[1]).obj (presheaves A)` of `u : a → b`
along `h : a → x`. -/
private theorem exists_pushout_arrowSquare {A : SSet.{u}}
    (u h : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (hs : edgeSource u = edgeSource h) :
    ∃ F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (presheaves A),
      IsColimitDiagram (arrowCoherentPushoutSquare F) ∧
      edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = u ∧
      F ≫ arrowEndpoint (presheaves A) 0 = h := by
  let X := presheaves A
  have hcomp : stdSimplex.δ (1 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ h := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const hs
  let span : (Λ[2, 0] : SSet.{u + 1}) ⟶ X := SSet.horn₂₀.isPushout.desc u h hcomp
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun d ↦ by
    let : Small.{u} ((Δ[2] : SSet.{u + 1}).obj d) := small_stdSimplex_ulift ⦋2⦌ d
    exact small_of_injective ((mono_iff_injective _).1
      (inferInstance : Mono ((Λ[2, 0] : (Δ[2] : SSet.{u + 1}).Subcomplex).ι.app d)))
  obtain ⟨q, hq_base, hq_colim⟩ := printedPresheaves_admitsSmallColimits A span
  let F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).inv ≫ cospanConeProductIso.inv ≫
      fiberCofiberSquareShapeIso.hom ≫ q)
  have hpush : arrowCoherentPushoutSquare F = q := by
    rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq]
    dsimp only [F]
    rw [uncurry_curry, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hq_eq : arrowCoherentSquare F = fiberCofiberSquareShapeIso.hom ≫ q := by
    rw [← hpush, arrowCoherentPushoutSquare, Iso.hom_inv_id_assoc]
  have hF0 : edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = u := by
    have htri : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
        uncurry F = edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) := by
        apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, edgeOfArrowVertex_app_zero_eq]
    rw [← htri, ← cospanConeProductIso_triangleZero, Category.assoc, ← arrowCoherentSquare_eq, hq_eq]
    change stdSimplex.δ (2 : Fin 3) ≫
      (cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫ fiberCofiberSquareShapeIso.hom) ≫ q = u
    rw [fiberCofiberSquareShapeIso_first_triangle]
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ spanCoconeTriangle SSet.horn₂₀.ι₀₁ =
        SSet.horn₂₀.ι₀₁ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) Δ[0] := by
      change (stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv) ≫
        simplicialJoinBifunctor.map (SSet.horn₂₀.ι₀₁ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) = _
      rw [δ₂_comp_joinStdIso_1_0_inv, simplicialJoinInl_naturality]
    rw [← Category.assoc, hδ2, Category.assoc,
      show simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) Δ[0] ≫ q = span from hq_base]
    exact SSet.horn₂₀.isPushout.inl_desc u h hcomp
  have hFh : F ≫ arrowEndpoint X 0 = h := by
    have htri : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
        uncurry F = F ≫ arrowEndpoint X 0 := by
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 =
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, ← Category.assoc,
        show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) from by
          apply CartesianMonoidalCategory.hom_ext <;> simp]
      exact (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) F).symm
    rw [← htri, ← cospanConeProductIso_triangleOne, Category.assoc, ← arrowCoherentSquare_eq, hq_eq]
    change stdSimplex.δ (2 : Fin 3) ≫
      (cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫ fiberCofiberSquareShapeIso.hom) ≫ q = h
    rw [fiberCofiberSquareShapeIso_second_triangle]
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ spanCoconeTriangle SSet.horn₂₀.ι₀₂ =
        SSet.horn₂₀.ι₀₂ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) Δ[0] := by
      change (stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv) ≫
        simplicialJoinBifunctor.map (SSet.horn₂₀.ι₀₂ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) = _
      rw [δ₂_comp_joinStdIso_1_0_inv, simplicialJoinInl_naturality]
    rw [← Category.assoc, hδ2, Category.assoc,
      show simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) Δ[0] ≫ q = span from hq_base]
    exact SSet.horn₂₀.isPushout.inr_desc u h hcomp
  exact ⟨F, hpush.symm ▸ hq_colim, hF0, hFh⟩

/-- **One-step small-object pushout** in `presheaves A`: given a `u`-small family `g : I → (Δ[1] ⟶ X)`
in a strongly saturated class `W` and an object `x`, there is an edge `s : x ⟶ x'` in `W` such
that every homotopy-category morphism `φ : edgeSource (g i) ⟶ x` extends along `g i` after
postcomposition with `s`. -/
private theorem exists_oneStep_extension_arrow {A : SSet.{u}} {I : Type u}
    (g : I → ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A))
    {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)}
    (hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W)
    (hg : ∀ i, g i ∈ W) (x : (presheaves A) _⦋0⦌) :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A,
      ∃ hs : edgeSource s = x, s ∈ W ∧
      ∀ (i : I) (φ : HomotopyCategory.mk (edgeSource (g i)) ⟶ HomotopyCategory.mk x),
        ∃ ψ : HomotopyCategory.mk (edgeTarget (g i)) ⟶ HomotopyCategory.mk (edgeTarget s),
          homMk (simplicialEdge (g i)) ≫ ψ = φ ≫ homOfEdgeEq s hs rfl := by
  let X := presheaves A
  let : ∀ i : I, Small.{u} (HomotopyCategory.mk (edgeSource (g i)) ⟶ HomotopyCategory.mk x) :=
    fun i ↦ small_hom_presheaves_homotopyCategory _ _
  let J : Type u := Σ i : I, Shrink.{u} (HomotopyCategory.mk (edgeSource (g i)) ⟶ HomotopyCategory.mk x)
  let K : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1, u} J))
  let : FunctorToTypes.Small.{u} K := small_nerve_discrete J
  let p_g : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    { app := fun d ↦ TypeCat.ofHom fun s ↦
        (SSet.const (arrowVertex (g (s.obj 0).as.down.1)) : (Δ[0] : SSet.{u + 1}) ⟶ _).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
      naturality := fun d₁ d₂ u ↦ by
        apply ConcreteCategory.hom_ext; intro s
        have h0 : (s.obj 0).as = (s.obj (u.unop.toOrderHom 0)).as :=
          Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))
        have h1 : (s.obj 0).as.down.1 = (((K.map u) s).obj 0).as.down.1 := by
          change (s.obj 0).as.down.1 = (s.obj (u.unop.toOrderHom 0)).as.down.1
          rw [h0]
        dsimp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
        rw [← h1]
        have hnat := ConcreteCategory.congr_hom
          ((SSet.const (arrowVertex (g (s.obj 0).as.down.1)) : (Δ[0] : SSet.{u + 1}) ⟶ _).naturality u)
          (stdSimplex.objEquiv.symm (SimplexCategory.const d₁.unop ⦋0⦌ 0))
        rw [types_comp_apply, types_comp_apply] at hnat
        rw [← hnat]
        exact congrArg _ (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) }
  obtain ⟨q, hq_base, hq_colim⟩ := exists_colimitDiagram_functorSimplicialSet p_g
    (fun s ↦ printedPresheaves_admitsSmallColimits A (p_g ≫ evalAtVertex s X))
  let u : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))
  have hu_mem : u ∈ W := hW.colimit (small_nerve_discrete J) hq_colim (fun k ↦ by
    rw [hq_base]
    have hkv : p_g.app (op ⦋0⦌) k = arrowVertex (g (k.obj 0).as.down.1) := by
      dsimp only [p_g, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      exact const_app_zero _ _
    change edgeOfArrowVertex (p_g.app (op ⦋0⦌) k) ∈ W
    rw [hkv, edgeOfArrowVertex_arrowVertex]
    exact hg _)
  have hq0_colim : IsColimitDiagram (q ≫ arrowEndpoint X 0) :=
    (isColimitDiagram_functorSimplicialSet_iff q
      (fun s ↦ by rw [hq_base]; exact printedPresheaves_admitsSmallColimits A _)).1 hq_colim
      (stdSimplex.obj₀Equiv.symm 0)
  let repEdge (j : J) : Edge (edgeSource (g j.1)) x :=
    (exists_edge_of_homotopyCategory_hom ((equivShrink _).symm j.2)).choose
  have hrepEdge (j : J) : homMk (repEdge j) = (equivShrink _).symm j.2 :=
    (exists_edge_of_homotopyCategory_hom ((equivShrink _).symm j.2)).choose_spec
  let eJ (j : J) : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm (repEdge j).edge
  have heJ_tgt (j : J) : edgeTarget (eJ j) = x := by
    rw [edgeTarget_eq_yonedaEquiv_δ₀]
    dsimp only [eJ]
    rw [(repEdge j).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]
  have heJ_src (j : J) : edgeSource (eJ j) = edgeSource (g j.1) := by
    rw [edgeSource_eq_yonedaEquiv_δ₁]
    dsimp only [eJ]
    rw [(repEdge j).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]
  let c_x : simplicialRightCone K ⟶ X := (discreteRightConeIso J).hom ≫ coneOfEdges x eJ heJ_tgt
  have hc_x_base : simplicialRightConeDiagram.app K ≫ c_x = p_g ≫ arrowEndpoint X 0 := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    have hinl_app : (simplicialRightConeDiagram.app K ≫ (discreteRightConeIso J).hom).app d s =
        (nerveMap (Join.inclLeft (Discrete (ULift.{u + 1, u} J)) (ULift.{u + 1} (Fin 1)) ⋙
          joinToConePosetFunctor J)).app d s := by
      rw [discreteRightConeIso_inl J]; rfl
    have hstep : ((simplicialRightConeDiagram.app K ≫ (discreteRightConeIso J).hom).app d s).obj 0 =
        some (s.obj 0).as := by
      rw [hinl_app]; rfl
    let t : (nerve (ConePoset J)).obj d :=
      (simplicialRightConeDiagram.app K ≫ (discreteRightConeIso J).hom).app d s
    have hne : ∀ i, t.obj i ≠ none := by
      intro i
      change ((simplicialRightConeDiagram.app K ≫ (discreteRightConeIso J).hom).app d s).obj i ≠ none
      rw [hinl_app]; exact Option.some_ne_none _
    have hL : (simplicialRightConeDiagram.app K ≫ c_x).app d s =
        (SSet.const (edgeSource (g (s.obj 0).as.down.1)) : (Δ[0] : SSet.{u + 1}) ⟶ X).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      dsimp only [c_x]
      rw [← Category.assoc, NatTrans.comp_app, types_comp_apply]
      change (coneOfEdges x eJ heJ_tgt).app d t = _
      dsimp only [coneOfEdges, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      rw [show t.obj 0 = some (s.obj 0).as from hstep]
      dsimp only
      have hfac : SimplexCategory.Hom.mk ⟨fun i ↦
          if t.obj i = none then (1 : Fin 2) else 0, by
            intro a b _
            dsimp only
            simp only [hne a, hne b, ↓reduceIte, le_refl]⟩ =
          SimplexCategory.const d.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        apply SimplexCategory.Hom.ext; ext i
        change (if t.obj i = none then (1 : Fin 2) else 0).val = 0
        simp only [hne i, ↓reduceIte]; rfl
      have he1 : stdSimplex.δ (1 : Fin 2) ≫ eJ (s.obj 0).as.down =
          SSet.const (edgeSource (g (s.obj 0).as.down.1)) := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
        exact congrArg SSet.const (heJ_src _)
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app he1 d)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
      rw [NatTrans.comp_app, types_comp_apply] at hnat
      rw [← hnat]
      congr 1
      apply stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact hfac
    have hR : (p_g ≫ arrowEndpoint X 0).app d s =
        (SSet.const (edgeSource (g (s.obj 0).as.down.1)) : (Δ[0] : SSet.{u + 1}) ⟶ X).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      have hconst_ep : (SSet.const (arrowVertex (g (s.obj 0).as.down.1)) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
          arrowEndpoint X 0 = SSet.const (edgeSource (g (s.obj 0).as.down.1)) := by
        rw [SSet.const_comp]
        exact congrArg SSet.const (LocalEquivalences.arrowEndpoint_arrowVertex (g (s.obj 0).as.down.1) 0)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hconst_ep d)
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
    exact hL.trans hR.symm
  let p0 := p_g ≫ arrowEndpoint X 0
  have hq0_base : simplicialRightConeDiagram.app K ≫ (q ≫ arrowEndpoint X 0) = p0 := by
    rw [← Category.assoc, hq_base]
  let vq := (simplicialUndercategoryVertexEquiv p0).symm ⟨q ≫ arrowEndpoint X 0, hq0_base⟩
  let vc := (simplicialUndercategoryVertexEquiv p0).symm ⟨c_x, hc_x_base⟩
  have hvq : IsInitial (simplicialUndercategory p0) vq :=
    (isInfinityColimit_iff_isColimitDiagram p0 vq).2 (by
      have hv : (simplicialUndercategoryVertexEquiv p0 vq).val = q ≫ arrowEndpoint X 0 :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rwa [hv])
  obtain ⟨α, hα1, hα0⟩ := hvq.exists_hom vc
  let αMap : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory p0 := SSet.yonedaEquiv.symm α
  let h : (Δ[1] : SSet.{u + 1}) ⟶ X := αMap ≫ simplicialUndercategoryProjection p0
  have hh_src : edgeSource h = edgeSource u := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ αMap = SSet.const vq := by
      change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.mk α hα1 hα0).edge = SSet.const vq
      rw [(Edge.mk α hα1 hα0).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ h =
        simplicialRightConePoint.app K ≫ q ≫ arrowEndpoint X 0 := by
      dsimp only [h]
      rw [← Category.assoc, h1, ← SSet.yonedaEquiv_symm_zero,
        simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      have hv : (simplicialUndercategoryVertexEquiv p0 vq).val = q ≫ arrowEndpoint X 0 :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hv]; rfl
    rw [edgeSource_eq_yonedaEquiv_δ₁, h2, SSet.yonedaEquiv_comp]
    exact LocalEquivalences.spaceTensorEdge_endpoint q 0
  have hh_tgt : edgeTarget h = x := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ αMap = SSet.const vc := by
      change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.mk α hα1 hα0).edge = SSet.const vc
      rw [(Edge.mk α hα1 hα0).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ h = simplicialRightConePoint.app K ≫ c_x := by
      dsimp only [h]
      rw [← Category.assoc, h1, ← SSet.yonedaEquiv_symm_zero,
        simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      have hv : (simplicialUndercategoryVertexEquiv p0 vc).val = c_x :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hv]; rfl
    rw [edgeTarget_eq_yonedaEquiv_δ₀, h2]
    dsimp only [c_x]
    rw [← Category.assoc, discreteRightConeIso_inr J, SSet.const_comp, SSet.yonedaEquiv_const]
    dsimp only [coneOfEdges, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    exact const_app_zero _ _
  obtain ⟨F, hF_push, hF0, hFh⟩ := exists_pushout_arrowSquare u h hh_src.symm
  let s : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  have hs_mem : s ∈ W := hW.pushout hF_push (hF0.symm ▸ hu_mem)
  have hs_src : edgeSource s = x := by
    have h1 : edgeSource s = edgeTarget (F ≫ arrowEndpoint X 0) :=
      (arrowEndpoint_app_eq F 1 0).symm
    rw [h1, hFh, hh_tgt]
  refine ⟨s, hs_src, hs_mem, fun i φ ↦ ?_⟩
  let j : J := ⟨i, equivShrink _ φ⟩
  let vj : K _⦋0⦌ := ComposableArrows.mk₀ ⟨ULift.up j⟩
  let legQ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const vj) ≫ q
  let leg0 : (Δ[1] : SSet.{u + 1}) ⟶ X := legQ ≫ arrowEndpoint X 0
  let leg1 : (Δ[1] : SSet.{u + 1}) ⟶ X := legQ ≫ arrowEndpoint X 1
  let botF : (Δ[1] : SSet.{u + 1}) ⟶ X := F ≫ arrowEndpoint X 1
  have hlegQ0 : edgeOfArrowVertex (legQ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = g i := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ legQ = SSet.const (arrowVertex (g i)) := by
      dsimp only [legQ]
      rw [← Category.assoc, δ₁_comp_joinStdIso_0_0_inv]
      change (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        simplicialJoinBifunctor.map (SSet.const vj ×ₘ 𝟙 Δ[0])) ≫ q = _
      rw [simplicialJoinInl_naturality, Category.assoc]
      change SSet.const vj ≫ simplicialRightConeDiagram.app K ≫ q = _
      rw [hq_base, SSet.const_comp]
      exact congrArg SSet.const (by dsimp only [p_g, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]; exact const_app_zero _ _)
    have h2 : edgeSource legQ = arrowVertex (g i) := by
      rw [edgeSource_eq_yonedaEquiv_δ₁, h1, SSet.yonedaEquiv_const]
    change edgeOfArrowVertex (edgeSource legQ) = g i
    rw [h2, edgeOfArrowVertex_arrowVertex]
  have hlegQ1 : edgeOfArrowVertex (legQ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = u := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ legQ =
        SSet.const (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      dsimp only [legQ]
      rw [← Category.assoc, δ₀_comp_joinStdIso_0_0_inv]
      change (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
        simplicialJoinBifunctor.map (SSet.const vj ×ₘ 𝟙 Δ[0])) ≫ q = _
      rw [simplicialJoinInr_naturality, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]; rfl
    have h2 : edgeTarget legQ = q.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      rw [edgeTarget_eq_yonedaEquiv_δ₀, h1, SSet.yonedaEquiv_const]
    change edgeOfArrowVertex (edgeTarget legQ) = u
    rw [h2]
  have hleg0_src : edgeSource leg0 = edgeSource (g i) := by
    rw [← hlegQ0]; exact arrowEndpoint_app_eq legQ 0 0
  have hleg0_tgt : edgeTarget leg0 = edgeSource u := by
    rw [← hlegQ1]; exact arrowEndpoint_app_eq legQ 1 0
  have hleg1_src : edgeSource leg1 = edgeTarget (g i) := by
    rw [← hlegQ0]; exact arrowEndpoint_app_eq legQ 0 1
  have hleg1_tgt : edgeTarget leg1 = edgeTarget u := by
    rw [← hlegQ1]; exact arrowEndpoint_app_eq legQ 1 1
  have hbotF_src : edgeSource botF = edgeTarget u := by
    rw [← hF0]; exact arrowEndpoint_app_eq F 0 1
  have hbotF_tgt : edgeTarget botF = edgeTarget s :=
    arrowEndpoint_app_eq F 1 1
  have hsq_leg :
      homOfEdgeEq (g i) rfl rfl ≫ homOfEdgeEq leg1 hleg1_src hleg1_tgt =
        homOfEdgeEq leg0 hleg0_src hleg0_tgt ≫ homOfEdgeEq u rfl rfl :=
    arrowSquare_comm legQ hlegQ0 hlegQ1 rfl rfl rfl rfl hleg1_src hleg1_tgt hleg0_src hleg0_tgt rfl rfl
  have hsq_F :
      homOfEdgeEq u rfl rfl ≫ homOfEdgeEq botF hbotF_src hbotF_tgt =
        homOfEdgeEq h hh_src hh_tgt ≫ homOfEdgeEq s hs_src rfl :=
    arrowSquare_comm F hF0 rfl hFh rfl rfl rfl hbotF_src hbotF_tgt hh_src hh_tgt hs_src rfl
  have htri_α :
      homOfEdgeEq leg0 hleg0_src hleg0_tgt ≫ homOfEdgeEq h hh_src hh_tgt =
        homOfEdgeEq (eJ j) (heJ_src j) (heJ_tgt j) := by
    let τ : (Δ[2] : SSet.{u + 1}) ⟶ X :=
      (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (SSet.const vj ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
          (simplicialUndercategoryHomEquiv p0 Δ[1] αMap).val
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ τ = leg0 := by
      dsimp only [τ]
      rw [← Category.assoc, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
        δ_succ_comp_joinStdIso_0_1_inv, Category.assoc,
        ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hsplit : (SSet.const (X := (Δ[0] : SSet.{u + 1})) vj) ×ₘ stdSimplex.δ (1 : Fin 2) =
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) vj ×ₘ 𝟙 Δ[0]) ≫
            (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
        ext <;> simp
      rw [hsplit, CategoryTheory.Functor.map_comp, Category.assoc,
        ← simplicialUndercategoryHomEquiv_naturality]
      have hv1 : stdSimplex.δ (1 : Fin 2) ≫ αMap = SSet.const vq := by
        change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.mk α hα1 hα0).edge = SSet.const vq
        rw [(Edge.mk α hα1 hα0).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rw [hv1, ← SSet.yonedaEquiv_symm_zero vq, ← simplicialUndercategoryVertexEquiv_apply_val]
      have hv : (simplicialUndercategoryVertexEquiv p0 vq).val = q ≫ arrowEndpoint X 0 :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hv]; rfl
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ τ = h := by
      dsimp only [τ]
      rw [← Category.assoc, δ₀_comp_joinStdIso_0_1_inv, ← Category.assoc,
        simplicialJoinInr_naturality, Category.id_comp, ← simplicialUndercategoryProjection_homEquiv]
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ τ = eJ j := by
      dsimp only [τ]
      rw [← Category.assoc, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
        δ_succ_comp_joinStdIso_0_1_inv, Category.assoc,
        ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hsplit : (SSet.const (X := (Δ[0] : SSet.{u + 1})) vj) ×ₘ stdSimplex.δ (0 : Fin 2) =
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) vj ×ₘ 𝟙 Δ[0]) ≫
            (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
        ext <;> simp
      rw [hsplit, CategoryTheory.Functor.map_comp, Category.assoc,
        ← simplicialUndercategoryHomEquiv_naturality]
      have hv0 : stdSimplex.δ (0 : Fin 2) ≫ αMap = SSet.const vc := by
        change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.mk α hα1 hα0).edge = SSet.const vc
        rw [(Edge.mk α hα1 hα0).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rw [hv0, ← SSet.yonedaEquiv_symm_zero vc, ← simplicialUndercategoryVertexEquiv_apply_val]
      have hv : (simplicialUndercategoryVertexEquiv p0 vc).val = c_x :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hv]
      exact coneOfEdges_leg x eJ heJ_tgt j
    exact homMk_comp_of_triangle τ hd2 hd0 hd1 hleg0_src hleg0_tgt hh_src hh_tgt (heJ_src j) (heJ_tgt j)
  have hφ_eq : homOfEdgeEq (eJ j) (heJ_src j) (heJ_tgt j) = φ := by
    have hr := hrepEdge j
    rw [Equiv.symm_apply_apply] at hr
    rw [← hr]
    apply congrArg homMk
    apply Edge.ext
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (repEdge j).edge) = (repEdge j).edge
    exact Equiv.apply_symm_apply _ _
  refine ⟨homOfEdgeEq leg1 hleg1_src hleg1_tgt ≫ homOfEdgeEq botF hbotF_src hbotF_tgt, ?_⟩
  rw [← homOfEdgeEq_eq_homMk, ← Category.assoc, hsq_leg, Category.assoc, hsq_F,
    ← Category.assoc, htri_α, hφ_eq]

/-! ### Section 4: Small object argument and HTT Proposition 5.5.4.15 for `presheaves A` -/

/-- **HTT Proposition 5.5.4.15 (1)** for `presheaves A`: for any `u`-small set `S` of morphisms
in `presheaves A`, every presheaf `x` admits a morphism `f : x ⟶ y` in
`stronglySaturatedClosure.{u + 1, u} S` with `y` `S`-local. -/
theorem exists_local_in_stronglySaturatedClosure_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S]
    (x : (presheaves A) _⦋0⦌) :
    ∃ f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A,
      edgeSource f = x ∧ f ∈ stronglySaturatedClosure.{u + 1, u} S ∧
      LocalEquivalences.IsLocal S (edgeTarget f) := by
  let X := presheaves A
  let W := stronglySaturatedClosure.{u + 1, u} S
  have hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W :=
    isStronglySaturated_stronglySaturatedClosure S
  let I : Type u := Shrink.{u} S × ULift.{u, 0} ℕ
  let g : I → ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
    fun ⟨s, n⟩ ↦ sphereLiftArrow ((equivShrink S).symm s).val n.down
  have hg_mem (i : I) : g i ∈ W :=
    sphereLiftArrow_mem_stronglySaturatedClosure ((equivShrink S).symm i.1).property i.2.down
  obtain ⟨κ, hκ, hcomp⟩ := exists_common_compact_cardinal_presheaves (fun i : I ↦ edgeSource (g i))
  let α : Ordinal.{u} := κ.ord
  let stepFn (β : Ordinal.{u}) (_ : β < α) (z : X _⦋0⦌) :
      { e : (Δ[1] : SSet.{u + 1}) ⟶ X // edgeSource e = z } :=
    ⟨(exists_oneStep_extension_arrow g hW hg_mem z).choose,
      (exists_oneStep_extension_arrow g hW hg_mem z).choose_spec.choose⟩
  have hstep_mem (β : Ordinal.{u}) (hβ : β < α) (z : X _⦋0⦌) :
      (stepFn β hβ z).val ∈ W :=
    (exists_oneStep_extension_arrow g hW hg_mem z).choose_spec.choose_spec.1
  have hstep_ext (β : Ordinal.{u}) (hβ : β < α) (z : X _⦋0⦌) (i : I)
      (φ : HomotopyCategory.mk (edgeSource (g i)) ⟶ HomotopyCategory.mk z) :
      ∃ ψ, homMk (simplicialEdge (g i)) ≫ ψ =
        φ ≫ homOfEdgeEq (stepFn β hβ z).val (stepFn β hβ z).property rfl :=
    (exists_oneStep_extension_arrow g hW hg_mem z).choose_spec.choose_spec.2 i φ
  obtain ⟨D, hD0, hDsucc, hDlim⟩ :=
    exists_transfiniteDiagram (printedPresheaves_admitsSmallColimits A) α x stepFn
  let v0 : Set.Iic α := ⟨0, Set.mem_Iic.2 (zero_le : (0 : Ordinal.{u}) ≤ α)⟩
  let vα : Set.Iic α := ⟨α, Set.mem_Iic.2 (le_refl α)⟩
  let f : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    nerveIicEdge (α := α) (β := v0) (γ := vα) (zero_le : (0 : Ordinal.{u}) ≤ α) ≫ D
  have hf_src : edgeSource f = x := by
    dsimp only [f]
    rw [edgeSource_nerveIicEdge_comp, hD0]
  have hf_mem : f ∈ W :=
    transfiniteDiagram_edge_mem_of_isStronglySaturated (printedPresheaves_admitsSmallColimits A)
      hW D (fun β hβ ↦ by rw [hDsucc β hβ]; exact hstep_mem β hβ _) hDlim
  have hα_lim : Order.IsSuccLimit α := Cardinal.isSuccLimit_ord hκ.aleph0_le
  have hColim_α : IsColimitDiagram ((nerveIicRightConeIso α).hom ≫ D) := by
    have hinc : nerveIicInclusion (le_refl α) = 𝟙 _ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have h := hDlim α (le_refl α) hα_lim
    rwa [hinc, Category.id_comp] at h
  have hFilt : HigherToposTheory.IsKappaFiltered (nerve (Set.Iio α)) κ :=
    isKappaFiltered_nerve_Iio hκ
  let : FunctorToTypes.Small.{u} (nerve (Set.Iio α)) := small_nerve_Iio α
  have hLocal : LocalEquivalences.IsLocal S (edgeTarget f) := by
    intro s hs
    apply isEquivalenceEdge_representedEdge_of_sphereLiftArrow_extensions s (edgeTarget f)
    intro n φ
    let i : I := ⟨equivShrink S ⟨s, hs⟩, ULift.up n⟩
    have hgi : g i = sphereLiftArrow s n := by
      dsimp only [g, i]; rw [Equiv.symm_apply_apply]
    have htgt_f : edgeTarget f = D.app (op ⦋0⦌) (nerveIicVertex α vα) :=
      edgeTarget_nerveIicEdge_comp _ D
    obtain ⟨φe, hφe⟩ := exists_edge_of_homotopyCategory_hom φ
    have hy_cone : simplicialRightConePoint.app (nerve (Set.Iio α)) ≫
        ((nerveIicRightConeIso α).hom ≫ D) = SSet.const (edgeTarget f) := by
      rw [← Category.assoc, nerveIicRightConeIso_inr, SSet.const_comp, htgt_f]
    have hgi_comp : IsKappaCompactObject.{u + 1, u, u} κ (edgeSource (sphereLiftArrow s n)) :=
      hgi ▸ hcomp i
    obtain ⟨k, T, hT0, hT1⟩ := hgi_comp.exists_triangle_along_filteredConeLeg hFilt
      ((nerveIicRightConeIso α).hom ≫ D) hColim_α hy_cone φe
    let β : Ordinal.{u} := (k.obj 0).1
    have hβ : β < α := (k.obj 0).2
    let vβ : Set.Iic α := ⟨β, Set.mem_Iic.2 hβ.le⟩
    have hT0_eq : stdSimplex.δ (0 : Fin 3) ≫ T = nerveIicEdge (α := α) (β := vβ) (γ := vα) hβ.le ≫ D := by
      rw [hT0, ← Category.assoc, ← Category.assoc]
      congr 1
      let legIic : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Set.Iic α) :=
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫
          (nerveIicRightConeIso α).hom
      have hleg1 : stdSimplex.δ (1 : Fin 2) ≫ legIic = SSet.const (nerveIicVertex α vβ) := by
        dsimp only [legIic]
        rw [← Category.assoc, ← Category.assoc, δ₁_comp_joinStdIso_0_0_inv]
        change (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
          simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 Δ[0])) ≫ (nerveIicRightConeIso α).hom = _
        rw [simplicialJoinInl_naturality, Category.assoc,
          show simplicialJoinInl (nerve (Set.Iio α)) Δ[0] ≫ (nerveIicRightConeIso α).hom =
            simplicialRightConeDiagram.app (nerve (Set.Iio α)) ≫ (nerveIicRightConeIso α).hom from rfl,
          nerveIicRightConeIso_inl α, SSet.const_comp]
        apply congrArg SSet.const
        exact ComposableArrows.ext₀ rfl
      have hleg0 : stdSimplex.δ (0 : Fin 2) ≫ legIic = SSet.const (nerveIicVertex α vα) := by
        dsimp only [legIic]
        rw [← Category.assoc, ← Category.assoc, δ₀_comp_joinStdIso_0_0_inv]
        change (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
          simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 Δ[0])) ≫ (nerveIicRightConeIso α).hom = _
        rw [simplicialJoinInr_naturality, Category.id_comp]
        exact nerveIicRightConeIso_inr α
      change legIic = nerveIicEdge (α := α) (β := vβ) (γ := vα) hβ.le
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun m ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      fin_cases m
      · change ((nerve (Set.Iic α)).δ 1 (SSet.yonedaEquiv legIic)).obj 0 = vβ
        rw [← stdSimplex.yonedaEquiv_δ_comp, hleg1, SSet.yonedaEquiv_const]; rfl
      · change ((nerve (Set.Iic α)).δ 0 (SSet.yonedaEquiv legIic)).obj 0 = vα
        rw [← stdSimplex.yonedaEquiv_δ_comp, hleg0, SSet.yonedaEquiv_const]; rfl
    let e_fac : (Δ[1] : SSet.{u + 1}) ⟶ X := stdSimplex.δ (2 : Fin 3) ≫ T
    have hfac_src : edgeSource e_fac = edgeSource (sphereLiftArrow s n) := by
      rw [edgeSource_eq_yonedaEquiv_δ₁]
      dsimp only [e_fac]
      rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hT1,
        φe.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]; rfl
    have hfac_tgt : edgeTarget e_fac = D.app (op ⦋0⦌) (nerveIicVertex α vβ) := by
      rw [edgeTarget_eq_yonedaEquiv_δ₀]
      dsimp only [e_fac]
      rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hT0_eq,
        ← Category.assoc, nerveIicEdge_δ_one, SSet.const_comp, SSet.yonedaEquiv_const]
    have hβα_src : edgeSource (nerveIicEdge (α := α) (β := vβ) (γ := vα) hβ.le ≫ D) =
        D.app (op ⦋0⦌) (nerveIicVertex α vβ) :=
      edgeSource_nerveIicEdge_comp _ D
    have hβα_tgt : edgeTarget (nerveIicEdge (α := α) (β := vβ) (γ := vα) hβ.le ≫ D) =
        edgeTarget f := by
      rw [htgt_f]; exact edgeTarget_nerveIicEdge_comp _ D
    have hT1_src : edgeSource (stdSimplex.δ (1 : Fin 3) ≫ T) = edgeSource (sphereLiftArrow s n) := by
      rw [edgeSource_eq_yonedaEquiv_δ₁, hT1, φe.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]; rfl
    have hT1_tgt : edgeTarget (stdSimplex.δ (1 : Fin 3) ≫ T) = edgeTarget f := by
      rw [edgeTarget_eq_yonedaEquiv_δ₀, hT1, φe.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]; rfl
    have hφ_fac : homOfEdgeEq e_fac hfac_src hfac_tgt ≫
        homOfEdgeEq (nerveIicEdge (α := α) (β := vβ) (γ := vα) hβ.le ≫ D) hβα_src hβα_tgt = φ := by
      rw [homMk_comp_of_triangle T rfl hT0_eq rfl hfac_src hfac_tgt hβα_src hβα_tgt hT1_src hT1_tgt,
        ← hφe]
      apply congrArg homMk
      apply Edge.ext
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T) = φe.edge
      rw [hT1, Equiv.apply_symm_apply]
    have hβ1 : Order.succ β < α := hα_lim.succ_lt hβ
    let vβ1 : Set.Iic α := ⟨Order.succ β, Set.mem_Iic.2 hβ1.le⟩
    have hβs_src : edgeSource (nerveIicEdge (α := α) (β := vβ) (γ := vβ1) (Order.le_succ β) ≫ D) =
        D.app (op ⦋0⦌) (nerveIicVertex α vβ) :=
      edgeSource_nerveIicEdge_comp _ D
    have hβs_tgt : edgeTarget (nerveIicEdge (α := α) (β := vβ) (γ := vβ1) (Order.le_succ β) ≫ D) =
        D.app (op ⦋0⦌) (nerveIicVertex α vβ1) :=
      edgeTarget_nerveIicEdge_comp _ D
    have hβ1α_src : edgeSource (nerveIicEdge (α := α) (β := vβ1) (γ := vα) hβ1.le ≫ D) =
        D.app (op ⦋0⦌) (nerveIicVertex α vβ1) :=
      edgeSource_nerveIicEdge_comp _ D
    have hβ1α_tgt : edgeTarget (nerveIicEdge (α := α) (β := vβ1) (γ := vα) hβ1.le ≫ D) =
        edgeTarget f := by
      rw [htgt_f]; exact edgeTarget_nerveIicEdge_comp _ D
    have hstep_tri :
        homOfEdgeEq (nerveIicEdge (α := α) (β := vβ) (γ := vβ1) (Order.le_succ β) ≫ D) hβs_src hβs_tgt ≫
          homOfEdgeEq (nerveIicEdge (α := α) (β := vβ1) (γ := vα) hβ1.le ≫ D) hβ1α_src hβ1α_tgt =
        homOfEdgeEq (nerveIicEdge (α := α) (β := vβ) (γ := vα) hβ.le ≫ D) hβα_src hβα_tgt :=
      homMk_comp_of_triangle (nerveIicTriangle (α := α) (β := vβ) (γ := vβ1) (δ := vα)
          (Order.le_succ β) hβ1.le ≫ D)
        (by rw [← Category.assoc, nerveIicTriangle_δ_two])
        (by rw [← Category.assoc, nerveIicTriangle_δ_zero])
        (by rw [← Category.assoc, nerveIicTriangle_δ_one])
        hβs_src hβs_tgt hβ1α_src hβ1α_tgt hβα_src hβα_tgt
    let φ_β : HomotopyCategory.mk (edgeSource (g i)) ⟶
        HomotopyCategory.mk (D.app (op ⦋0⦌) (nerveIicVertex α vβ)) :=
      homOfEdgeEq e_fac (hfac_src.trans (congrArg edgeSource hgi.symm)) hfac_tgt
    obtain ⟨ψ₀, hψ₀⟩ := hstep_ext β hβ (D.app (op ⦋0⦌) (nerveIicVertex α vβ)) i φ_β
    have hsucc_eq : nerveIicEdge (α := α) (β := vβ) (γ := vβ1) (Order.le_succ β) ≫ D =
        (stepFn β hβ (D.app (op ⦋0⦌) (nerveIicVertex α vβ))).val := hDsucc β hβ
    have hstep_edge :
        homOfEdgeEq (stepFn β hβ (D.app (op ⦋0⦌) (nerveIicVertex α vβ))).val
            (stepFn β hβ _).property rfl ≫
          eqToHom (congrArg HomotopyCategory.mk (by rw [← hsucc_eq, hβs_tgt])) =
        homOfEdgeEq (nerveIicEdge (α := α) (β := vβ) (γ := vβ1) (Order.le_succ β) ≫ D) hβs_src hβs_tgt := by
      have h1 := eqToHom_comp_homOfEdgeEq_comp_eqToHom hsucc_eq hβs_src hβs_tgt
        (stepFn β hβ _).property rfl
      simpa only [eqToHom_refl, Category.id_comp] using h1
    have hψ₀_tr :
        homMk (simplicialEdge (sphereLiftArrow s n)) ≫
          (eqToHom (congrArg HomotopyCategory.mk (congrArg edgeTarget hgi.symm)) ≫ ψ₀ ≫
            eqToHom (congrArg HomotopyCategory.mk (by rw [← hsucc_eq, hβs_tgt]))) =
        homOfEdgeEq e_fac hfac_src hfac_tgt ≫
          homOfEdgeEq (nerveIicEdge (α := α) (β := vβ) (γ := vβ1) (Order.le_succ β) ≫ D) hβs_src hβs_tgt := by
      rw [← hstep_edge]
      have h2 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk (by rw [← hsucc_eq, hβs_tgt]))) hψ₀
      simp only [Category.assoc] at h2 ⊢
      have hgi_hom :
          homMk (simplicialEdge (sphereLiftArrow s n)) =
            eqToHom (congrArg HomotopyCategory.mk (congrArg edgeSource hgi.symm)) ≫
              homMk (simplicialEdge (g i)) ≫
                eqToHom (congrArg HomotopyCategory.mk (congrArg edgeTarget hgi)) := by
        have h1 := eqToHom_comp_homOfEdgeEq_comp_eqToHom hgi.symm rfl rfl rfl rfl
        rw [homOfEdgeEq_eq_homMk, homOfEdgeEq_eq_homMk] at h1
        exact h1.symm
      rw [hgi_hom, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h2]
      have hφ_tr :
          eqToHom (congrArg HomotopyCategory.mk (congrArg edgeSource hgi.symm)) ≫ φ_β =
            homOfEdgeEq e_fac hfac_src hfac_tgt := by
        dsimp only [φ_β]
        have h1 := eqToHom_comp_homOfEdgeEq_comp_eqToHom (rfl : e_fac = e_fac) hfac_src hfac_tgt
          (hfac_src.trans (congrArg edgeSource hgi.symm)) hfac_tgt
        simpa only [eqToHom_refl, Category.comp_id] using h1
      rw [← Category.assoc, hφ_tr]
    refine ⟨(eqToHom (congrArg HomotopyCategory.mk (congrArg edgeTarget hgi.symm)) ≫ ψ₀ ≫
        eqToHom (congrArg HomotopyCategory.mk (by rw [← hsucc_eq, hβs_tgt]))) ≫
        homOfEdgeEq (nerveIicEdge (α := α) (β := vβ1) (γ := vα) hβ1.le ≫ D) hβ1α_src hβ1α_tgt, ?_⟩
    rw [← Category.assoc, hψ₀_tr, Category.assoc, hstep_tri, hφ_fac]
  exact ⟨f, hf_src, hf_mem, hLocal⟩

/-- **HTT Proposition 5.5.4.15 (3)** for `presheaves A`: for any `u`-small set `S` of morphisms
in `presheaves A`, the full subcategory of `S`-local objects is reflective. -/
theorem isReflectiveSubcategory_localObjects_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S] :
    IsReflectiveSubcategory (localObjectProperty S) := by
  rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism]
  intro x
  obtain ⟨f, hf_src, hf_mem, hf_loc⟩ := exists_local_in_stronglySaturatedClosure_presheaves S x
  refine ⟨f, hf_src, (isLocalizationMorphism_localObjectProperty_iff S f).2 ⟨hf_loc, ?_⟩⟩
  have hsub : stronglySaturatedClosure.{u + 1, u} S ⊆
      Set.ofPred (LocalEquivalences.IsLocalEquivalence S) :=
    (stronglySaturatedClosure_subset_iff
      (LocalEquivalences.isStronglySaturated_isLocalEquivalence
        (fun K hK p ↦ @printedPresheaves_admitsSmallColimits A K hK p) S)).2
      (fun g hg z hz ↦ hz g hg)
  exact hsub hf_mem

/-- **HTT Proposition 5.5.4.15 (4), (i) ⇔ (ii)** for `presheaves A`: for any `u`-small set `S` of
morphisms in `presheaves A`, the `S`-local equivalences coincide with `stronglySaturatedClosure.{u + 1, u} S`. -/
theorem isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S]
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) :
    LocalEquivalences.IsLocalEquivalence S f ↔ f ∈ stronglySaturatedClosure.{u + 1, u} S := by
  let X := presheaves A
  let W := stronglySaturatedClosure.{u + 1, u} S
  have hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W :=
    isStronglySaturated_stronglySaturatedClosure S
  have hLocSat := LocalEquivalences.isStronglySaturated_isLocalEquivalence
    (fun K hK p ↦ @printedPresheaves_admitsSmallColimits A K hK p) S
  have hsub : W ⊆ Set.ofPred (LocalEquivalences.IsLocalEquivalence S) :=
    (stronglySaturatedClosure_subset_iff hLocSat).2 (fun k hk z hz ↦ hz k hk)
  constructor
  · intro hf
    obtain ⟨u₀, hu₀_src, hu₀_mem, hu₀_loc⟩ :=
      exists_local_in_stronglySaturatedClosure_presheaves S (edgeSource f)
    obtain ⟨u₁, hu₁_src, hu₁_mem, hu₁_loc⟩ :=
      exists_local_in_stronglySaturatedClosure_presheaves S (edgeTarget f)
    obtain ⟨he, hhe⟩ := exists_edge_of_homotopyCategory_hom
      (homOfEdgeEq f rfl rfl ≫ homOfEdgeEq u₁ hu₁_src rfl)
    obtain ⟨cs₁⟩ := compStruct_of_homMk_comp_eq hhe.symm
    let σ₁ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm cs₁.simplex
    let h : (Δ[1] : SSet.{u + 1}) ⟶ X := stdSimplex.δ (1 : Fin 3) ≫ σ₁
    have hσ₁_2 : stdSimplex.δ (2 : Fin 3) ≫ σ₁ = f := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs₁.d₂]; rfl
    have hσ₁_0 : stdSimplex.δ (0 : Fin 3) ≫ σ₁ = u₁ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs₁.d₀]; rfl
    have hh_src : edgeSource h = edgeSource u₀ := by
      rw [hu₀_src, edgeSource_eq_yonedaEquiv_δ₁, edgeSource_eq_yonedaEquiv_δ₁, ← hσ₁_2]
      dsimp only [h]; rw [← Category.assoc, ← Category.assoc]
      refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ₁)) ?_
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hh_tgt : edgeTarget h = edgeTarget u₁ := by
      rw [edgeTarget_eq_yonedaEquiv_δ₀, edgeTarget_eq_yonedaEquiv_δ₀, ← hσ₁_0]
      dsimp only [h]; rw [← Category.assoc, ← Category.assoc]
      refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ₁)) ?_
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hu₀_locMor : IsLocalizationMorphism (localObjectProperty S) u₀ :=
      (isLocalizationMorphism_localObjectProperty_iff S u₀).2 ⟨hu₀_loc, hsub hu₀_mem⟩
    have hu₀_P : localObjectProperty S (HomotopyCategory.mk (edgeTarget u₀)) :=
      (localObjectProperty_mk S _).2 hu₀_loc
    have hh_P : localObjectProperty S (HomotopyCategory.mk (edgeTarget h)) :=
      (localObjectProperty_mk S _).2 (hh_tgt ▸ hu₁_loc)
    have hInit := (isLocalizationMorphism_iff_isHInitial (localObjectProperty S) u₀ hu₀_P).1 hu₀_locMor
    have hInit_strong : IsInitial (localizationUndercategory X (localObjectProperty S) (edgeSource u₀))
        (localizationUndercategoryVertex (localObjectProperty S) u₀ hu₀_P) :=
      (SimplicialMap.isHInitial_iff_isInitial _).1 hInit
    let vh := localizationVertexAt (localObjectProperty S) h hh_src hh_P
    obtain ⟨β, hβ1, hβ0⟩ := hInit_strong.exists_hom vh
    let βMap : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory (SSet.const (edgeSource u₀)) :=
      SSet.yonedaEquiv.symm β ≫ pullback.fst _ _
    let σ₂ : (Δ[2] : SSet.{u + 1}) ⟶ X :=
      (simplicialJoinStdIso 0 1).inv ≫
        (simplicialUndercategoryHomEquiv (SSet.const (edgeSource u₀)) Δ[1] βMap).val
    let g := stdSimplex.δ (0 : Fin 3) ≫ σ₂
    have hσ₂_2 : stdSimplex.δ (2 : Fin 3) ≫ σ₂ = u₀ := by
      dsimp only [σ₂]
      rw [← Category.assoc, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
        δ_succ_comp_joinStdIso_0_1_inv, Category.assoc,
        ← simplicialUndercategoryHomEquiv_naturality]
      have hv1 : stdSimplex.δ (1 : Fin 2) ≫ βMap =
          SSet.const (localizationVertexAt (localObjectProperty S) u₀ rfl hu₀_P) ≫
            pullback.fst _ _ := by
        dsimp only [βMap]
        rw [← Category.assoc]
        change (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.mk β hβ1 hβ0).edge) ≫ _ = _
        rw [(Edge.mk β hβ1 hβ0).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
        rfl
      rw [hv1, localizationVertexAt_join, Iso.inv_hom_id_assoc]
    have hσ₂_1 : stdSimplex.δ (1 : Fin 3) ≫ σ₂ = h := by
      dsimp only [σ₂]
      rw [← Category.assoc, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
        δ_succ_comp_joinStdIso_0_1_inv, Category.assoc,
        ← simplicialUndercategoryHomEquiv_naturality]
      have hv0 : stdSimplex.δ (0 : Fin 2) ≫ βMap = SSet.const vh ≫ pullback.fst _ _ := by
        dsimp only [βMap]
        rw [← Category.assoc]
        change (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.mk β hβ1 hβ0).edge) ≫ _ = _
        rw [(Edge.mk β hβ1 hβ0).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rw [hv0, localizationVertexAt_join, Iso.inv_hom_id_assoc]
    have hh_locEq : LocalEquivalences.IsLocalEquivalence S h :=
      (hLocSat.twoOfThree σ₁).1 (hσ₁_2.symm ▸ hf) (hσ₁_0.symm ▸ hsub hu₁_mem)
    have hg_locEq : LocalEquivalences.IsLocalEquivalence S g :=
      (hLocSat.twoOfThree σ₂).2.1 (hσ₂_2.symm ▸ hsub hu₀_mem) (hσ₂_1.symm ▸ hh_locEq)
    have hg_equiv : IsEquivalenceEdge g := by
      have hg_src : edgeSource g = edgeTarget u₀ := by
        rw [← hσ₂_2, edgeSource_eq_yonedaEquiv_δ₁, edgeTarget_eq_yonedaEquiv_δ₀]
        dsimp only [g]
        rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc (stdSimplex.δ (0 : Fin 2))]
        refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ₂)) ?_
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have hg_tgt : edgeTarget g = edgeTarget u₁ := by
        rw [← hh_tgt, ← hσ₂_1, edgeTarget_eq_yonedaEquiv_δ₀, edgeTarget_eq_yonedaEquiv_δ₀]
        dsimp only [g]
        rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), ← Category.assoc (stdSimplex.δ (0 : Fin 2))]
        refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ₂)) ?_
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have hg_pre (z : X _⦋0⦌) (hz : LocalEquivalences.IsLocal S z) :
          IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
            (eEdge (edgeOfSimplicialMap g)) (eVertex X z)) := by
        change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
          (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
            (homotopyEnrichmentEdge (edgeOfSimplicialMap g)))
          (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
            (SimplicialMap.homotopyEnrichmentVertex X z)))
        rw [homotopyEnrichmentEdge_raw g]
        exact (isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge g z).2 (hg_locEq z hz)
      have := hg_pre (edgeSource g) (hg_src ▸ hu₀_loc)
      have := hg_pre (edgeTarget g) (hg_tgt ▸ hu₁_loc)
      exact (isIso_homMk_iff_of_edge_eq (e := edgeOfSimplicialMap g)
          (e' := Edge.mk' (SSet.yonedaEquiv g)) rfl).1
        ((isIso_eEdge_iff (edgeOfSimplicialMap g)).1 (isIso_of_preHom (eEdge (edgeOfSimplicialMap g))))
    have hg_mem : g ∈ W :=
      hW.mem_of_isEquivalenceEdge (hasInitialObject_of_admitsSmallColimits
        (printedPresheaves_admitsSmallColimits A)) hg_equiv
    have hh_mem : h ∈ W :=
      hσ₂_1 ▸ (hW.twoOfThree σ₂).1 (hσ₂_2.symm ▸ hu₀_mem) hg_mem
    exact hσ₁_2 ▸ (hW.twoOfThree σ₁).2.2 (hσ₁_0.symm ▸ hu₁_mem) hh_mem
  · exact fun hf ↦ hsub hf

/-- **HTT Proposition 5.5.4.15 (4), (ii) ⇔ (iii)** for `presheaves A`: any left adjoint
`L : presheaves A ⟶ fullSubcategory (presheaves A) (localObjectProperty S)` for a `u`-small set `S`
inverts precisely `stronglySaturatedClosure.{u + 1, u} S`. -/
theorem invertedArrows_eq_stronglySaturatedClosure_presheaves {A : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves A)) [Small.{u} S]
    {L : presheaves A ⟶ (fullSubcategory (presheaves A) (localObjectProperty S) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory (presheaves A) (localObjectProperty S)).ι) :
    invertedArrows L = stronglySaturatedClosure.{u + 1, u} S := by
  ext f
  rw [mem_invertedArrows_localObjectProperty_iff S hL f,
    isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves S f]

/-! ### Section 5: Specialization to `siteSheaves J` -/

/-- For any Grothendieck topology `J` on a small ∞-category `C`, `siteSheaves J` is a reflective
subcategory of `presheaves C`. -/
theorem isReflectiveSubcategory_siteSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsReflectiveSubcategory (siteSheafProperty J) := by
  let : Small.{u} (coveringMonos J) := small_coveringMonos J
  exact isReflectiveSubcategory_localObjects_presheaves (coveringMonos J)

/-- For any Grothendieck topology `J` on `C`, the `coveringMonos J`-local equivalences coincide
with `stronglySaturatedClosure.{u + 1, u} (coveringMonos J)`. -/
theorem isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :
    LocalEquivalences.IsLocalEquivalence (coveringMonos J) f ↔
      f ∈ stronglySaturatedClosure.{u + 1, u} (coveringMonos J) := by
  let : Small.{u} (coveringMonos J) := small_coveringMonos J
  exact isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves (coveringMonos J) f

/-- Any sheafification left adjoint `L : presheaves C ⟶ siteSheaves J` inverts precisely
`stronglySaturatedClosure.{u + 1, u} (coveringMonos J)`. -/
theorem invertedArrows_sheafification_eq_stronglySaturatedClosure
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {L : presheaves C ⟶ (siteSheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (siteSheaves J).ι) :
    invertedArrows L = stronglySaturatedClosure.{u + 1, u} (coveringMonos J) := by
  let : Small.{u} (coveringMonos J) := small_coveringMonos J
  exact invertedArrows_eq_stronglySaturatedClosure_presheaves (coveringMonos J) hL

end

end HigherToposTheory
