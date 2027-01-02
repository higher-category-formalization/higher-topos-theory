module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter5.ConnectiveDerivedProjectiveStalks
public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
public import HigherToposTheory.Chapter6.SemisimplicialObjects
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Constructive fat-skeleton and eventual-constant cone route toward HTT Example 5.5.8.21 (partial)

Native constructive receivers toward the derived / `∞`-categorical assertion of
[HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530)
(April 9, 2017, printed pp. 512–513 / PDF pp. 530–531), formalizing the constructive
fat-skeleton / eventual-constant cone route on
[Hub #4077](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077)
(work unit [Hub #5469](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5469),
disjoint from Unit 1 [Hub #5354](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5354)).

For an arbitrary abelian category `A` (with independent object universe `u` and morphism
universe `v`, without assuming enough projectives, enough injectives, arbitrary coproducts,
or arbitrary filtered colimits in `A`), this module establishes six composable components:

1. **Finite fat-skeleton filtration of `N(Δ_s)ᵒᵖ` and boundary pushout**:
   reusing the mounted cofinality `HigherToposTheory.isCofinal_semiSimplexInclusion` of
   `N((AsSmall Δ_s)ᵒᵖ) ⟶ N((AsSmall Δ)ᵒᵖ)` (HTT Lemma 6.5.3.7), we define the increasing
   subcomplex filtration `fatSkeletonSubcomplex n` exhausting `SemiSimplexIndex.{u}`
   (`iSup_fatSkeletonSubcomplex`), identify each stage with
   `nerve (AsSmall (SemiTruncated n))ᵒᵖ` (`fatSkeletonSubcomplexIso`), prove that the labeled
   proper-face category `SemiSlice n (n + 1)` of `⦋n + 1⦌ₛ` is thin / posetal
   (`subsingleton_semiSlice_hom`), prove the strict pushout square
   `isPushout_fatSkeletonStep` gluing `Δ[0] ⋆ N((AsSmall (SemiSlice n (n + 1)))ᵒᵖ)` onto
   `fatSkeletonSubcomplex n` to obtain `fatSkeletonSubcomplex (n + 1)`, and deduce the
   resulting pullback square of diagram spaces (`isPullback_fatSkeletonDiagramStep`) and the
   sequential colimit/limit presentation of `SemiSimplexIndex.{u}` and diagram spaces over it
   (`isColimit_fatSkeletonFiltration`, `isLimit_fatSkeletonDiagramTower`).
2. **Homological good truncation `goodTruncGE k C` (`τ_{≥ k} C`)**:
   using Mathlib's `HomologicalComplex.truncLE` along `downShiftEmbedding k : i ↦ k + i`,
   we construct `goodTruncGE k C : ChainComplex A ℕ` and its canonical inclusion
   `goodTruncGEι k C : goodTruncGE k C ⟶ C`, prove degree vanishing below `k`
   (`goodTruncGE_isZero_of_lt`, `goodTruncGE_isZero_homology_of_lt`), homology isomorphism in
   degrees `≥ k` (`goodTruncGEι_quasiIsoAt_of_le`), the exact connectivity characterization
   `goodTruncGEι_quasiIso_iff : QuasiIso (goodTruncGEι k C) ↔ ∀ d < k, C.ExactAt d`, and the
   roof good-truncation receiver `goodTruncGE_roof_quasiIso`.
3. **Literal mapping-cone (`homotopyCofiber`) stabilization**:
   for any chain map `f : K ⟶ Y` in `ChainComplex A ℕ` whose source vanishes in degrees `< k`,
   `homotopyCofiber.inr f : Y ⟶ homotopyCofiber f` is degreewise split mono
   (`homotopyCofiber_inr_isSplitMono_f`), an isomorphism in every degree `d ≤ k`
   (`isIso_homotopyCofiber_inr_f_of_le`), and a quasi-isomorphism in every degree `d < k`
   (`quasiIsoAt_homotopyCofiber_inr_of_lt`). Any additive functor preserves `homotopyCofiber`
   compatibly with `inr` (`homotopyCofiber_mapHomologicalComplexObjIso`).
4. **Degreewise-stabilizing (eventual-constant) sequential towers and unconditional colimit
   `Y_∞`**:
   for any `StabilizingChainTower A` (a sequential diagram `ℕ ⥤ ChainComplex A ℕ` whose
   step maps become isomorphisms in each degree `d` from some threshold `stabThreshold d`),
   we construct the genuine limit complex `T.limitComplex : ChainComplex A ℕ` and cocone
   `T.cocone` using **no colimits in `A`**, prove unconditionally that `T.cocone` is a
   colimit cocone in `ChainComplex A ℕ` (`T.isColimitCocone`), prove degreewise homology
   stabilization (`T.quasiIsoAt_cocone_ι`), prove that levelwise quasi-isomorphisms induce a
   quasi-isomorphism on `limitComplex` (`quasiIso_limitComplexMap`), prove absolute colimit
   preservation under any zero-preserving functor `F : A ⥤ B` (`T.isColimit_mapCocone`),
   and specialize to `preadditiveCoyoneda.obj (op P)` for classically projective `P`
   (`preadditiveCoyoneda_preserves_stabilizingTower_quasiIso`).
5. **Constructive fat-skeleton cone tower builder (`ConeTowerData`, `RoofConeTowerData`)**:
   iterating `Y_{n+1} = homotopyCofiber (attaching_n : K_n ⟶ Y_n)` where `K_n` vanishes below
   degree `n` (in particular `K_n = goodTruncGE n W_n` from an `(n - 1)`-connected attaching
   roof) builds a `StabilizingChainTower A` with `stabThreshold = id` using only finite
   biproducts in `A`, whose colimit `Y_∞` agrees with `Y_n` on `H_d` for all `n ≥ d + 1` and
   is preserved together with all finite cone stages and quasi-isomorphisms by
   `preadditiveCoyoneda.obj (op P)` for projective `P`.
6. **Signed-tail mapping cone of any connective complex & bisimplicial abelian diagonal
   right adjoint**:
   - Every `C : ChainComplex A ℕ` is canonically isomorphic to the literal mapping cone
     `homotopyCofiber (signedTailAttaching C)` of its signed tail `signedTail C ⟶ C_0[0]`,
     identifying `homotopyCofiber.inr` with the degree-zero stalk inclusion
     (`homotopyCofiberSignedTailIso`, `homotopyCofiberSignedTailIso_inr`). If `C` retracts in
     homology through `C_0[0]`, all positive homology vanishes and the canonical augmentation
     `C ⟶ H_0(C)[0]` is a quasi-isomorphism (`isZero_homology_succ_of_retract_degreeZeroStalk`,
     `quasiIso_degreeZeroHomologyAugmentation_iff`).
   - On bisimplicial abelian groups `AbBisimplicial.{u}`, the diagonal functor `abDiagonal`
     admits an explicit strict right adjoint `abCotensorDiagram` (`abDiagonalAdjunction`)
     whose underlying simplicial set agrees strictly with `BisimplicialDiagonal.cotensorDiagram`
     (`forget_abDiagonal`, `forgetAbCotensorDiagramIso`), carrying the constant comparison
     `abConstToCotensor` to a rowwise simplicial geometric weak equivalence
     (`simplicialGeometricWeakEquivalences_forget_abConstToCotensor`).

## Scope and open premises

This module is a **partial** step toward HTT Example 5.5.8.21: constructing the full
connective derived `∞`-category localization `N(Ch_{≥0}(A))[qis⁻¹] ≃ N(sA)[W⁻¹]`, the exact
`Ind(A)` embedding comparison, descending the representable and diagonal adjunctions to
diagram localizations (HA 1.3.4.24–25), and concluding the full `IsProjectiveObject`
characterization in `C_A` remain open on Hub #4077.

## Attribution

Adapted from Keima Akasaka (`@Yonoha`)'s source routes on Hub #4077:
- Constructive fat-skeleton filtration, good truncation to degrees `≥ n - 1`, eventual-constant
  mapping-cone tower `Y_∞` with finite biproducts only, projective Hom preservation, and
  bisimplicial abelian diagonal right adjoint `RDiag` / forgetful comparison adapted from
  [Hub #4077#issuecomment-8163707747](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8163707747)
  (building on
  [Hub #4077#issuecomment-8030575961](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8030575961)).
- Signed-tail mapping cone `K ⟶ C_0[0] ⟶ C`, degree-zero stalk retraction vanishing of
  `H_{>0}`, and quasi-isomorphism to `H_0(C)[0]` adapted from
  [Hub #4077#issuecomment-8044289576](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8044289576).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Preadditive SSet
open HomologicalComplex
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.ConnectiveDerivedFatSkeleton

noncomputable section

/-! ### 1. Finite fat-skeleton filtration of `N(Δ_s)ᵒᵖ` and boundary pushout -/

section FatSkeletonFiltration

open SemiSimplexCoskeletal

set_option backward.isDefEq.respectTransparency false

/-- In the opposite semisimplex category, every arrow weakly decreases simplex length. -/
theorem semiSimplexOp_len_le {x y : (AsSmall.{u} SemiSimplexCategory)ᵒᵖ} (f : x ⟶ y) :
    (AsSmall.down.obj y.unop).len ≤ (AsSmall.down.obj x.unop).len :=
  le_of_semiSimplexHom (AsSmall.down.map f.unop)

/-- An endomorphism in `SemiSimplexCategory` is the identity. -/
theorem semiSimplex_eq_id_of_len_eq {x y : SemiSimplexCategory} (f : x ⟶ y)
    (h : x.len = y.len) :
    f = eqToHom (SemiSimplexCategory.ext h) := by
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  cases x with | mk m =>
  cases y with | mk n =>
  dsimp at h
  subst h
  simpa using SimplexCategory.eq_id_of_mono (SemiSimplexCategory.toSimplexCategory.map f)

/-- The labeled proper-face category `SemiSlice n (n + 1)` of `⦋n + 1⦌ₛ` is thin (posetal):
between any two proper faces there is at most one factorization. -/
instance subsingleton_semiSlice_hom (n m : ℕ) (x y : SemiSlice n m) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => ?_⟩
  apply CostructuredArrow.ext
  apply ObjectProperty.hom_ext
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  apply (cancel_mono (SemiSimplexCategory.toSimplexCategory.map y.hom)).1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SemiSimplexCategory.toSimplexCategory.map
    ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)

/-- The `n`-th finite fat-skeleton subcomplex of `SemiSimplexIndex.{u} = N((AsSmall Δ_s)ᵒᵖ)`:
simplices whose vertices all have degree at most `n`. -/
def fatSkeletonSubcomplex (n : ℕ) : SemiSimplexIndex.{u}.Subcomplex where
  obj _ := { x | ∀ i, (AsSmall.down.obj (x.obj i).unop).len ≤ n }
  map g _ hx i := hx (g.unop.toOrderHom i)

theorem mem_fatSkeletonSubcomplex_iff (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (x : SemiSimplexIndex.{u}.obj d) :
    x ∈ (fatSkeletonSubcomplex.{u} n).obj d ↔
      ∀ i, (AsSmall.down.obj (x.obj i).unop).len ≤ n :=
  Iff.rfl

/-- Because arrows in `Δ_sᵒᵖ` weakly decrease degree, membership in `fatSkeletonSubcomplex n` is
detected solely by the initial vertex `0`. -/
theorem mem_fatSkeletonSubcomplex_iff_zero (n : ℕ) {d : ℕ}
    (x : SemiSimplexIndex.{u} _⦋d⦌) :
    x ∈ (fatSkeletonSubcomplex.{u} n).obj (op ⦋d⦌) ↔
      (AsSmall.down.obj (x.obj 0).unop).len ≤ n := by
  constructor
  · intro h
    exact h 0
  · intro h i
    exact (semiSimplexOp_len_le (x.map (homOfLE (Fin.zero_le i)))).trans h

theorem fatSkeletonSubcomplex_mono : Monotone (fatSkeletonSubcomplex.{u}) :=
  fun _ _ h _ _ hx i => (hx i).trans h

/-- The finite fat skeleta exhaust `SemiSimplexIndex.{u} = N((AsSmall Δ_s)ᵒᵖ)`. -/
theorem iSup_fatSkeletonSubcomplex :
    ⨆ n : ℕ, fatSkeletonSubcomplex.{u} n = ⊤ := by
  refine top_le_iff.1 ?_
  rintro ⟨d⟩ x -
  induction d using SimplexCategory.rec with | _ d
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨(AsSmall.down.obj (x.obj 0).unop).len,
    (mem_fatSkeletonSubcomplex_iff_zero _ x).2 le_rfl⟩

/-- The `n`-th finite fat skeleton is canonically isomorphic to `N((AsSmall Δ_{s, ≤ n})ᵒᵖ)`. -/
def fatSkeletonSubcomplexIso (n : ℕ) :
    (fatSkeletonSubcomplex.{u} n : SSet.{u}) ≅ nerve (AsSmall.{u} (SemiTruncated n))ᵒᵖ where
  hom :=
    { app := fun d => ↾fun x =>
        { obj := fun i => op (AsSmall.up.obj ⟨AsSmall.down.obj (x.val.obj i).unop, x.property i⟩)
          map := fun f => (AsSmall.up.map (ObjectProperty.homMk (AsSmall.down.map (x.val.map f).unop))).op
          map_id := fun i => by
            apply Quiver.Hom.unop_inj; apply ULift.ext; apply ObjectProperty.hom_ext
            exact congrArg (fun k : _ ⟶ _ => AsSmall.down.map k.unop) (x.val.map_id i)
          map_comp := fun f g => by
            apply Quiver.Hom.unop_inj; apply ULift.ext; apply ObjectProperty.hom_ext
            exact congrArg (fun k : _ ⟶ _ => AsSmall.down.map k.unop) (x.val.map_comp f g) }
      naturality := fun d e g => by
        apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl }
  inv := Subcomplex.lift (nerveMap (raisedFunctor.{u} (semiTruncatedInclusion n)).op) (by
    rintro d _ ⟨y, rfl⟩ i
    exact (AsSmall.down.obj (y.obj i).unop).property)
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
    refine CategoryTheory.Functor.ext (fun i => by
      apply Opposite.unop_injective; apply ULift.ext; apply ObjectProperty.FullSubcategory.ext; rfl)
      (fun i j f => by
        apply Quiver.Hom.unop_inj; apply ULift.ext; apply ObjectProperty.hom_ext
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl)

/-- Opposite nerve of the labeled proper-face poset `SemiSlice n (n + 1)` of `⦋n + 1⦌ₛ`. -/
abbrev ProperFaceIndex (n : ℕ) : SSet.{u} :=
  nerve (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ

/-- The boundary map `N((AsSmall (SemiSlice n (n + 1)))ᵒᵖ) ⟶ fatSkeletonSubcomplex n`
forgetting the proper-face label into `⦋n + 1⦌ₛ`. -/
def fatSkeletonBoundaryMap (n : ℕ) :
    ProperFaceIndex.{u} n ⟶ (fatSkeletonSubcomplex.{u} n : SSet.{u}) :=
  Subcomplex.lift
    (nerveMap (raisedFunctor.{u}
      (CostructuredArrow.proj (semiTruncatedInclusion n) ⦋n + 1⦌ₛ ⋙
        semiTruncatedInclusion n)).op)
    (by
      rintro d _ ⟨y, rfl⟩ i
      exact (AsSmall.down.obj (y.obj i).unop).left.property)

/-- The one-object discrete category used as the cone point of a left cone join. -/
abbrev ConePt : Type u := Discrete PUnit.{u + 1}

/-- The categorical left-cone functor from `ConePt ⋆ (AsSmall (SemiSlice n (n + 1)))ᵒᵖ` into
`(AsSmall Δ_s)ᵒᵖ` sending the cone vertex to `⦋n + 1⦌ₛ`. -/
def fatSkeletonConeFunctor (n : ℕ) :
    Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ ⥤
      (AsSmall.{u} SemiSimplexCategory)ᵒᵖ :=
  Join.mkFunctor
    ((Functor.const ConePt.{u}).obj (op (AsSmall.up.obj ⦋n + 1⦌ₛ)))
    (raisedFunctor.{u}
      (CostructuredArrow.proj (semiTruncatedInclusion n) ⦋n + 1⦌ₛ ⋙
        semiTruncatedInclusion n)).op
    { app := fun z => (AsSmall.up.map (AsSmall.down.obj z.2.unop).hom).op
      naturality := by
        rintro ⟨_, x⟩ ⟨_, y⟩ ⟨_, f⟩
        change 𝟙 _ ≫ (AsSmall.up.map (AsSmall.down.obj y.unop).hom).op =
          (AsSmall.up.map (AsSmall.down.obj x.unop).hom).op ≫
            (AsSmall.up.map (semiTruncatedInclusion n |>.map (AsSmall.down.map f.unop).left)).op
        rw [Category.id_comp, ← op_comp, ← Functor.map_comp, CostructuredArrow.w] }

/-- Canonical isomorphism `Δ[0] ≅ nerve ConePt`. -/
def conePtIso : (Δ[0] : SSet.{u}) ≅ nerve ConePt.{u} where
  hom := SSet.const (nerveVertex (⟨PUnit.unit⟩ : ConePt.{u}))
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun i => by cases x.obj i; rfl) (fun i j f => by
      have : ∀ (a b : ConePt.{u}) (g h : a ⟶ b), g = h := by
        rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩; rfl
      exact this _ _ _ _)

/-- Canonical isomorphism `simplicialLeftCone (nerve D) ≅ nerve (Join ConePt D)`. -/
def leftConeNerveIso (D : Type u) [Category.{u} D] :
    simplicialLeftCone (nerve D) ≅ nerve (Join ConePt.{u} D) :=
  (simplicialJoinBifunctor.mapIso (conePtIso.{u}.prod (Iso.refl (nerve D)))) ≪≫
    (nerveJoinIso ConePt.{u} D).symm

theorem leftConeNerveIso_inr (D : Type u) [Category.{u} D] :
    simplicialLeftConeDiagram.app (nerve D) ≫ (leftConeNerveIso.{u} D).hom =
      nerveMap (Join.inclRight ConePt.{u} D) := by
  change simplicialJoinInr (Δ[0] : SSet.{u}) (nerve D) ≫
      simplicialJoinBifunctor.map (conePtIso.{u}.hom ×ₘ 𝟙 (nerve D)) ≫
      (nerveJoinIso ConePt.{u} D).inv = nerveMap (Join.inclRight ConePt.{u} D)
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  exact LeanFormalizations.Quasicategories.nerveJoinIso_inr ConePt.{u} D

/-- The left cone map `Δ[0] ⋆ N((AsSmall (SemiSlice n (n + 1)))ᵒᵖ) ⟶ fatSkeletonSubcomplex (n + 1)`
sending the cone vertex to `⦋n + 1⦌ₛ` and each proper face to its target in `Δ_{s, ≤ n}ᵒᵖ`. -/
def fatSkeletonConeMap (n : ℕ) :
    simplicialLeftCone (ProperFaceIndex.{u} n) ⟶ (fatSkeletonSubcomplex.{u} (n + 1) : SSet.{u}) :=
  Subcomplex.lift
    ((leftConeNerveIso.{u} _).hom ≫ nerveMap (fatSkeletonConeFunctor.{u} n))
    (by
      rintro d _ ⟨y, rfl⟩ i
      change (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj
        (((leftConeNerveIso.{u} _).hom.app d y).obj i)).unop).len ≤ n + 1
      cases ((leftConeNerveIso.{u} _).hom.app d y).obj i with
      | left _ => exact le_rfl
      | right z => exact ((AsSmall.down.obj z.unop).left.property).trans (Nat.le_succ n))

/-- The boundary-to-cone gluing square commutes strictly. -/
theorem fatSkeletonStep_comm (n : ℕ) :
    fatSkeletonBoundaryMap.{u} n ≫ Subcomplex.homOfLE (fatSkeletonSubcomplex_mono (Nat.le_succ n)) =
      simplicialLeftConeDiagram.app (ProperFaceIndex.{u} n) ≫ fatSkeletonConeMap.{u} n := by
  apply (cancel_mono (fatSkeletonSubcomplex.{u} (n + 1)).ι).1
  rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι, fatSkeletonBoundaryMap,
    Subcomplex.lift_ι, fatSkeletonConeMap, Subcomplex.lift_ι, ← Category.assoc,
    leftConeNerveIso_inr]
  rfl

/-- Subsingleton hom property for `Join ConePt (AsSmall (SemiSlice n (n + 1)))ᵒᵖ`:
both the cone point and the proper-face poset are thin categories, so every hom-type in the
join has at most one morphism! -/
private instance subsingleton_coneJoin_hom (n : ℕ)
    (a b : Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ) :
    Subsingleton (a ⟶ b) := by
  cases a with
  | left p =>
    cases b with
    | left q =>
      cases p; cases q
      exact ⟨fun f g => by rcases f with ⟨⟨⟨⟩⟩⟩; rcases g with ⟨⟨⟨⟩⟩⟩; rfl⟩
    | right _ =>
      exact inferInstanceAs (Subsingleton PUnit)
  | right z =>
    cases b with
    | left _ =>
      exact inferInstanceAs (Subsingleton PEmpty)
    | right w =>
      exact ⟨fun f g => ULift.ext (Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _)))⟩

/-- Lift a simplex of `fatSkeletonSubcomplex (n + 1)` starting at `⦋n + 1⦌ₛ` to a unique simplex
of `nerve (Join ConePt (AsSmall (SemiSlice n (n + 1)))ᵒᵖ)`. -/
private def liftTopSimplex (n : ℕ) {d : ℕ}
    (x : (fatSkeletonSubcomplex.{u} (n + 1) : SSet.{u}) _⦋d⦌)
    (hx0 : (AsSmall.down.obj (x.val.obj 0).unop).len = n + 1) :
    (nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)) _⦋d⦌ where
  obj i :=
    if hi : (AsSmall.down.obj (x.val.obj i).unop).len ≤ n then
      Join.right (op (AsSmall.up.obj (CostructuredArrow.mk
        (Y := ⟨AsSmall.down.obj (x.val.obj i).unop, hi⟩)
        (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le i))).unop ≫
          eqToHom (SemiSimplexCategory.ext hx0)))))
    else
      Join.left ⟨PUnit.unit⟩
  map {i j} hij := by
    dsimp only
    have hle : (AsSmall.down.obj (x.val.obj j).unop).len ≤
        (AsSmall.down.obj (x.val.obj i).unop).len :=
      semiSimplexOp_len_le (x.val.map hij)
    split_ifs with hi hj hj
    · refine ULift.up (Quiver.Hom.op (AsSmall.up.map (CostructuredArrow.homMk
        (ObjectProperty.homMk (AsSmall.down.map (x.val.map hij).unop)) ?_)))
      change AsSmall.down.map (x.val.map hij).unop ≫
          AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le i))).unop ≫
            eqToHom (SemiSimplexCategory.ext hx0) =
        AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
          eqToHom (SemiSimplexCategory.ext hx0)
      rw [← Category.assoc, ← Functor.map_comp, ← unop_comp, ← x.val.map_comp]
      rfl
    · exact False.elim (hj (hle.trans hi))
    · exact PUnit.unit
    · exact ULift.up (𝟙 _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem liftTopSimplex_map_cone (n : ℕ) {d : ℕ}
    (x : (fatSkeletonSubcomplex.{u} (n + 1) : SSet.{u}) _⦋d⦌)
    (hx0 : (AsSmall.down.obj (x.val.obj 0).unop).len = n + 1) :
    (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) (liftTopSimplex n x hx0) = x.val := by
  have hobj : ∀ i, ((fatSkeletonConeFunctor.{u} n).obj ((liftTopSimplex n x hx0).obj i)) =
      x.val.obj i := by
    intro i
    dsimp only [liftTopSimplex]
    split_ifs with hi
    · rfl
    · have hlen : (AsSmall.down.obj (x.val.obj i).unop).len = n + 1 := by
        have := x.property i; omega
      apply Opposite.unop_injective; apply ULift.ext
      exact SemiSimplexCategory.ext hlen.symm
  refine CategoryTheory.Functor.ext hobj (fun i j hij => ?_)
  have hle : (AsSmall.down.obj (x.val.obj j).unop).len ≤
      (AsSmall.down.obj (x.val.obj i).unop).len := semiSimplexOp_len_le (x.val.map hij)
  by_cases hi : (AsSmall.down.obj (x.val.obj i).unop).len ≤ n
  · have hj : (AsSmall.down.obj (x.val.obj j).unop).len ≤ n := hle.trans hi
    have h1 : (liftTopSimplex n x hx0).obj i =
        Join.right (op (AsSmall.up.obj (CostructuredArrow.mk
          (Y := (⟨AsSmall.down.obj (x.val.obj i).unop, hi⟩ : SemiTruncated n))
          (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le i))).unop ≫
            eqToHom (SemiSimplexCategory.ext hx0)) : SemiSlice n (n + 1)))) := by
      dsimp only [liftTopSimplex]; exact dite_eq_left hi
    have h2 : (liftTopSimplex n x hx0).obj j =
        Join.right (op (AsSmall.up.obj (CostructuredArrow.mk
          (Y := (⟨AsSmall.down.obj (x.val.obj j).unop, hj⟩ : SemiTruncated n))
          (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
            eqToHom (SemiSimplexCategory.ext hx0)) : SemiSlice n (n + 1)))) := by
      dsimp only [liftTopSimplex]; exact dite_eq_left hj
    have hmap : (liftTopSimplex n x hx0).map hij =
        eqToHom h1 ≫ ULift.up (Quiver.Hom.op (AsSmall.up.map (CostructuredArrow.homMk
          (ObjectProperty.homMk (AsSmall.down.map (x.val.map hij).unop)) (by
            change AsSmall.down.map (x.val.map hij).unop ≫
              AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le i))).unop ≫
                eqToHom (SemiSimplexCategory.ext hx0) =
              AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
                eqToHom (SemiSimplexCategory.ext hx0)
            rw [← Category.assoc, ← Functor.map_comp, ← unop_comp, ← x.val.map_comp]; rfl)))) ≫
        eqToHom h2.symm := Subsingleton.elim _ _
    change (fatSkeletonConeFunctor.{u} n).map ((liftTopSimplex n x hx0).map hij) =
      eqToHom (hobj i) ≫ x.val.map hij ≫ eqToHom (hobj j).symm
    rw [hmap, Functor.map_comp, Functor.map_comp]
    have hi' : (fatSkeletonConeFunctor.{u} n).map (eqToHom h1) = eqToHom (hobj i) := by
      simp [eqToHom_map]
    have hj' : (fatSkeletonConeFunctor.{u} n).map (eqToHom h2.symm) = eqToHom (hobj j).symm := by
      simp [eqToHom_map]
    rw [hi', hj']
    rfl
  · by_cases hj : (AsSmall.down.obj (x.val.obj j).unop).len ≤ n
    · have h1 : (liftTopSimplex n x hx0).obj i = Join.left ⟨PUnit.unit⟩ := by
        dsimp only [liftTopSimplex]; exact dite_eq_right hi
      have h2 : (liftTopSimplex n x hx0).obj j =
          Join.right (op (AsSmall.up.obj (CostructuredArrow.mk
            (Y := (⟨AsSmall.down.obj (x.val.obj j).unop, hj⟩ : SemiTruncated n))
            (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
              eqToHom (SemiSimplexCategory.ext hx0)) : SemiSlice n (n + 1)))) := by
        dsimp only [liftTopSimplex]; exact dite_eq_left hj
      have hmap : (liftTopSimplex n x hx0).map hij =
          eqToHom h1 ≫ Join.edge (⟨PUnit.unit⟩ : ConePt.{u}) _ ≫ eqToHom h2.symm := Subsingleton.elim _ _
      change (fatSkeletonConeFunctor.{u} n).map ((liftTopSimplex n x hx0).map hij) =
        eqToHom (hobj i) ≫ x.val.map hij ≫ eqToHom (hobj j).symm
      rw [hmap, Functor.map_comp, Functor.map_comp]
      have hj' : (fatSkeletonConeFunctor.{u} n).map (eqToHom h2.symm) = eqToHom (hobj j).symm := by
        simp [eqToHom_map]
      rw [hj']
      have hleni : (AsSmall.down.obj (x.val.obj i).unop).len = n + 1 := by
        have := x.property i; omega
      have h0i : AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le i))).unop =
          eqToHom (SemiSimplexCategory.ext (hleni.trans hx0.symm)) :=
        semiSimplex_eq_id_of_len_eq _ (hleni.trans hx0.symm)
      have hcomp : AsSmall.down.map (x.val.map hij).unop ≫
          AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le i))).unop =
          AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop := by
        rw [← Functor.map_comp, ← unop_comp, ← x.val.map_comp]; rfl
      have hcone_edge : (fatSkeletonConeFunctor.{u} n).map (Join.edge (⟨PUnit.unit⟩ : ConePt.{u})
          (op (AsSmall.up.obj (CostructuredArrow.mk
            (Y := (⟨AsSmall.down.obj (x.val.obj j).unop, hj⟩ : SemiTruncated n))
            (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
              eqToHom (SemiSimplexCategory.ext hx0)) : SemiSlice n (n + 1))))) =
          (AsSmall.up.map (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
            eqToHom (SemiSimplexCategory.ext hx0))).op := rfl
      rw [hcone_edge]
      have hL : (fatSkeletonConeFunctor.{u} n).map (eqToHom h1) =
          eqToHom (congrArg (fatSkeletonConeFunctor.{u} n).obj h1) := eqToHom_map _ _
      rw [hL]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ eqToHom (hobj j).symm) ?_
      apply Quiver.Hom.unop_inj
      refine ULift.ext ?_
      change (AsSmall.down.map (x.val.map (homOfLE (Fin.zero_le j))).unop ≫
            eqToHom (SemiSimplexCategory.ext hx0)) ≫
          AsSmall.down.map (eqToHom (congrArg (fatSkeletonConeFunctor.{u} n).obj h1)).unop =
        AsSmall.down.map (x.val.map hij).unop ≫
          AsSmall.down.map (eqToHom (hobj i)).unop
      rw [← hcomp, h0i, Category.assoc, Category.assoc]
      refine congrArg (AsSmall.down.map (x.val.map hij).unop ≫ ·) ?_
      have hlen_eq : (AsSmall.down.obj (x.val.obj i).unop).len =
          (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj ((liftTopSimplex n x hx0).obj i)).unop).len :=
        congrArg (fun a => (AsSmall.down.obj a.unop).len) (hobj i).symm
      exact (semiSimplex_eq_id_of_len_eq _ hlen_eq).trans
        (semiSimplex_eq_id_of_len_eq _ hlen_eq).symm
    · have h1 : (liftTopSimplex n x hx0).obj i = Join.left ⟨PUnit.unit⟩ := dite_eq_right hi
      have h2 : (liftTopSimplex n x hx0).obj j = Join.left ⟨PUnit.unit⟩ := dite_eq_right hj
      have hmap : (liftTopSimplex n x hx0).map hij = eqToHom (h1.trans h2.symm) :=
        Subsingleton.elim _ _
      change (fatSkeletonConeFunctor.{u} n).map ((liftTopSimplex n x hx0).map hij) =
        eqToHom (hobj i) ≫ x.val.map hij ≫ eqToHom (hobj j).symm
      rw [hmap, eqToHom_map]
      apply Quiver.Hom.unop_inj; apply ULift.ext
      have hleni : (AsSmall.down.obj (x.val.obj i).unop).len = n + 1 := by
        have := x.property i; omega
      have hlenj : (AsSmall.down.obj (x.val.obj j).unop).len = n + 1 := by
        have := x.property j; omega
      have hlen_eq : (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj ((liftTopSimplex n x hx0).obj j)).unop).len =
          (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj ((liftTopSimplex n x hx0).obj i)).unop).len := by
        rw [hobj i, hobj j, hleni, hlenj]
      exact (semiSimplex_eq_id_of_len_eq _ hlen_eq).trans
        (semiSimplex_eq_id_of_len_eq _ hlen_eq).symm

private theorem mem_fatSkeleton_cone (n : ℕ) {d : ℕ}
    (y : (nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)) _⦋d⦌) :
    (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) y ∈
      (fatSkeletonSubcomplex.{u} (n + 1)).obj (op ⦋d⦌) := by
  intro i
  change (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj (y.obj i)).unop).len ≤ n + 1
  cases y.obj i with
  | left _ => exact le_rfl
  | right z => exact ((AsSmall.down.obj z.unop).left.property).trans (Nat.le_succ n)

private theorem semiSlice_ext {n m : ℕ} {a b : SemiSlice n m}
    (hleft : a.left = b.left)
    (hhom : a.hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj hleft) ≫ b.hom) :
    a = b := by
  rcases a with ⟨al, ⟨⟨⟩⟩, ah⟩
  rcases b with ⟨bl, ⟨⟨⟩⟩, bh⟩
  change al = bl at hleft
  subst hleft
  change ah = eqToHom rfl ≫ bh at hhom
  rw [eqToHom_refl, Category.id_comp] at hhom
  subst hhom
  rfl

private theorem liftTopSimplex_unique (n : ℕ) {d : ℕ}
    (y : (nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)) _⦋d⦌)
    (hy0 : (AsSmall.down.obj (((fatSkeletonConeFunctor.{u} n).obj (y.obj 0)).unop)).len = n + 1) :
    liftTopSimplex n
      ⟨(nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) y, mem_fatSkeleton_cone n y⟩
      hy0 = y := by
  have hy0_left : y.obj 0 = Join.left ⟨PUnit.unit⟩ := by
    cases h0 : y.obj 0 with
    | left p => cases p; rfl
    | right z =>
      rw [h0] at hy0
      have hz := (AsSmall.down.obj z.unop).left.property
      change (AsSmall.down.obj z.unop).left.obj.len = n + 1 at hy0
      omega
  have hobj : ∀ i, (liftTopSimplex n
      ⟨(nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) y, mem_fatSkeleton_cone n y⟩
      hy0).obj i = y.obj i := by
    intro i
    dsimp only [liftTopSimplex]
    cases hi : y.obj i with
    | left p =>
      cases p
      have hnot : ¬ ((AsSmall.down.obj ((((nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) y).obj i).unop)).len ≤ n) := by
        change ¬ ((AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj (y.obj i)).unop).len ≤ n)
        rw [hi]
        exact Nat.not_succ_le_self n
      exact dite_eq_right hnot
    | right z =>
      have hle : (AsSmall.down.obj ((((nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) y).obj i).unop)).len ≤ n := by
        change (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj (y.obj i)).unop).len ≤ n
        rw [hi]
        exact (AsSmall.down.obj z.unop).left.property
      rw [dite_eq_left hle]
      congr 1
      apply Opposite.unop_injective; apply ULift.ext
      refine semiSlice_ext (by
        apply ObjectProperty.FullSubcategory.ext
        change AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj (y.obj i)).unop =
          (AsSmall.down.obj z.unop).left.obj
        rw [hi]; rfl) ?_
      have hmor : y.map (homOfLE (Fin.zero_le i)) =
          eqToHom hy0_left ≫ Join.edge (⟨PUnit.unit⟩ : ConePt.{u}) z ≫ eqToHom hi.symm :=
        Subsingleton.elim _ _
      have hmap := congrArg (fun f => AsSmall.down.map ((fatSkeletonConeFunctor.{u} n).map f).unop) hmor
      have hL : AsSmall.down.map ((fatSkeletonConeFunctor.{u} n).map
          (eqToHom hy0_left ≫ Join.edge (⟨PUnit.unit⟩ : ConePt.{u}) z ≫ eqToHom hi.symm)).unop =
          AsSmall.down.map (eqToHom (congrArg (fatSkeletonConeFunctor.{u} n).obj hi.symm)).unop ≫
            (AsSmall.down.obj z.unop).hom ≫
            AsSmall.down.map (eqToHom (congrArg (fatSkeletonConeFunctor.{u} n).obj hy0_left)).unop := by
        simp only [Functor.map_comp, eqToHom_map, unop_comp, Category.assoc]
        rfl
      change AsSmall.down.map ((fatSkeletonConeFunctor.{u} n).map (y.map (homOfLE (Fin.zero_le i)))).unop ≫
          eqToHom (SemiSimplexCategory.ext hy0) =
        eqToHom (congrArg (fun a => (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj a).unop)) hi) ≫
          (AsSmall.down.obj z.unop).hom
      rw [hmap, hL, Category.assoc, Category.assoc]
      have hright : AsSmall.down.map (eqToHom (congrArg (fatSkeletonConeFunctor.{u} n).obj hy0_left)).unop ≫
          eqToHom (SemiSimplexCategory.ext hy0) = 𝟙 ⦋n + 1⦌ₛ :=
        semiSimplex_eq_id_of_len_eq _ rfl
      rw [hright, Category.comp_id]
      congr 1
      exact semiSimplex_eq_id_of_len_eq _
        (congrArg (fun a => (AsSmall.down.obj ((fatSkeletonConeFunctor.{u} n).obj a).unop).len) hi)
  exact CategoryTheory.Functor.ext hobj (fun _ _ _ => Subsingleton.elim _ _)

/-- **Strict fat-skeleton pushout square** at stage `n → n + 1`:
gluing `Δ[0] ⋆ N((AsSmall (SemiSlice n (n + 1)))ᵒᵖ)` along the proper-face poset nerve
`N((AsSmall (SemiSlice n (n + 1)))ᵒᵖ)` onto `fatSkeletonSubcomplex n` produces
`fatSkeletonSubcomplex (n + 1)`. -/
theorem isPushout_fatSkeletonStep (n : ℕ) :
    IsPushout
      (fatSkeletonBoundaryMap.{u} n)
      (simplicialLeftConeDiagram.app (ProperFaceIndex.{u} n))
      (Subcomplex.homOfLE (fatSkeletonSubcomplex_mono (Nat.le_succ n)))
      (fatSkeletonConeMap.{u} n) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (fatSkeletonStep_comm n) ?_ ?_ ?_ ?_)
  · intro s
    let inr' : nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ) ⟶ s.pt :=
      (leftConeNerveIso.{u} _).inv ≫ s.inr
    have hcond' : fatSkeletonBoundaryMap.{u} n ≫ s.inl =
        nerveMap (Join.inclRight ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ) ≫ inr' := by
      dsimp only [inr']
      rw [← leftConeNerveIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
      exact s.condition
    refine
      { app := fun d => by
          induction d with | op d =>
          induction d using SimplexCategory.rec with | _ d
          exact ↾fun x =>
            if hx : (AsSmall.down.obj (x.val.obj 0).unop).len ≤ n then
              s.inl.app (op ⦋d⦌) ⟨x.val, (mem_fatSkeletonSubcomplex_iff_zero n x.val).2 hx⟩
            else
              inr'.app (op ⦋d⦌) (liftTopSimplex n x (by have := x.property 0; omega))
        naturality := fun d e g => by
          induction d with | op d =>
          induction e with | op e =>
          induction d using SimplexCategory.rec with | _ d
          induction e using SimplexCategory.rec with | _ e
          apply ConcreteCategory.hom_ext
          intro x
          change (if hx' : (AsSmall.down.obj ((x.val.obj (g.unop.toOrderHom 0))).unop).len ≤ n then _ else _) =
            s.pt.map g (if hx : (AsSmall.down.obj (x.val.obj 0).unop).len ≤ n then _ else _)
          by_cases hx : (AsSmall.down.obj (x.val.obj 0).unop).len ≤ n
          · have hx' : (AsSmall.down.obj (x.val.obj (g.unop.toOrderHom 0)).unop).len ≤ n :=
              (semiSimplexOp_len_le (x.val.map (homOfLE (Fin.zero_le _)))).trans hx
            rw [dite_eq_left hx, dite_eq_left hx']
            exact ConcreteCategory.congr_hom (s.inl.naturality g)
              ⟨x.val, (mem_fatSkeletonSubcomplex_iff_zero n x.val).2 hx⟩
          · have hx0 : (AsSmall.down.obj (x.val.obj 0).unop).len = n + 1 := by
              have := x.property 0; omega
            rw [dite_eq_right hx]
            have hnat' : s.pt.map g (inr'.app (op ⦋d⦌) (liftTopSimplex n x hx0)) =
                inr'.app (op ⦋e⦌) ((nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)).map g
                  (liftTopSimplex n x hx0)) :=
              (ConcreteCategory.congr_hom (inr'.naturality g) (liftTopSimplex n x hx0)).symm
            rw [hnat']
            by_cases hx' : (AsSmall.down.obj (x.val.obj (g.unop.toOrderHom 0)).unop).len ≤ n
            · rw [dite_eq_left hx']
              let y := (nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)).map g
                (liftTopSimplex n x hx0)
              have hy_right : ∀ i, ∃ z, y.obj i = Join.right z := fun i => by
                dsimp only [y, liftTopSimplex]
                have hi : (AsSmall.down.obj (x.val.obj (g.unop.toOrderHom i)).unop).len ≤ n :=
                  (semiSimplexOp_len_le (x.val.map (homOfLE (g.unop.toOrderHom.monotone (Fin.zero_le i))))).trans hx'
                exact ⟨_, dite_eq_left hi⟩
              choose z hz using hy_right
              let zChain : (ProperFaceIndex.{u} n) _⦋e⦌ :=
                { obj := z
                  map := fun {i j} hij =>
                    (eqToHom (hz i).symm ≫ y.map hij ≫ eqToHom (hz j) :
                      Join.right (C := ConePt.{u}) (z i) ⟶ Join.right (z j)).down
                  map_id := fun _ => Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))
                  map_comp := fun _ _ => Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _)) }
              have hz_eq : (nerveMap (Join.inclRight ConePt.{u}
                  (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)).app (op ⦋e⦌) zChain = y := by
                refine CategoryTheory.Functor.ext (fun i => (hz i).symm) (fun _ _ _ => Subsingleton.elim _ _)
              have hbdry : (fatSkeletonBoundaryMap.{u} n).app (op ⦋e⦌) zChain =
                  ⟨((fatSkeletonSubcomplex.{u} (n + 1) : SSet.{u}).map g x).val,
                    (mem_fatSkeletonSubcomplex_iff_zero n _).2 hx'⟩ := by
                apply Subtype.ext
                have h1 := congrArg (fun w => (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋e⦌) w) hz_eq
                have h2 : (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋e⦌) y =
                    SemiSimplexIndex.{u}.map g x.val := by
                  have hnat_c := ConcreteCategory.congr_hom
                    ((nerveMap (fatSkeletonConeFunctor.{u} n)).naturality g) (liftTopSimplex n x hx0)
                  exact hnat_c.trans (congrArg (SemiSimplexIndex.{u}.map g) (liftTopSimplex_map_cone n x hx0))
                exact h1.trans h2
              refine (congrArg (s.inl.app (op ⦋e⦌)) hbdry.symm).trans ?_
              refine (ConcreteCategory.congr_hom (NatTrans.congr_app hcond' (op ⦋e⦌)) zChain).trans ?_
              exact congrArg (inr'.app (op ⦋e⦌)) hz_eq
            · rw [dite_eq_right hx']
              have hx0' : (AsSmall.down.obj (x.val.obj (g.unop.toOrderHom 0)).unop).len = n + 1 := by
                have := x.property (g.unop.toOrderHom 0); omega
              congr 1
              symm
              let y := (nerve (Join ConePt.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)).map g
                (liftTopSimplex n x hx0)
              have hy_cone : (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋e⦌) y =
                  SemiSimplexIndex.{u}.map g x.val :=
                (ConcreteCategory.congr_hom ((nerveMap (fatSkeletonConeFunctor.{u} n)).naturality g)
                  (liftTopSimplex n x hx0)).trans
                  (congrArg (SemiSimplexIndex.{u}.map g) (liftTopSimplex_map_cone n x hx0))
              have hy0 : (AsSmall.down.obj (((fatSkeletonConeFunctor.{u} n).obj (y.obj 0)).unop)).len =
                  n + 1 := by
                have h0 := congrArg (fun (f : SemiSimplexIndex.{u} _⦋e⦌) =>
                  (AsSmall.down.obj (f.obj 0).unop).len) hy_cone
                exact h0.trans hx0'
              refine (liftTopSimplex_unique n y hy0).symm.trans ?_
              congr 1
              exact Subtype.ext hy_cone }
  · intro s
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    induction d with | op d =>
    induction d using SimplexCategory.rec with | _ d
    exact dite_eq_left (x.property 0)
  · intro s
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    induction d with | op d =>
    induction d using SimplexCategory.rec with | _ d
    let y := (leftConeNerveIso.{u} _).hom.app (op ⦋d⦌) z
    change (if hx : (AsSmall.down.obj (((fatSkeletonConeFunctor.{u} n).obj (y.obj 0)).unop)).len ≤ n
        then _ else _) = s.inr.app (op ⦋d⦌) z
    by_cases hx : (AsSmall.down.obj (((fatSkeletonConeFunctor.{u} n).obj (y.obj 0)).unop)).len ≤ n
    · rw [dite_eq_left hx]
      have hy_right : ∀ i, ∃ w, y.obj i = Join.right w := fun i => by
        cases h0 : y.obj 0 with
        | left _ =>
          rw [h0] at hx
          exact False.elim ((Nat.not_succ_le_self n) hx)
        | right w0 =>
          cases hi : y.obj i with
          | left _ =>
            exact False.elim (Join.false_of_right_to_left
              (eqToHom h0.symm ≫ y.map (homOfLE (Fin.zero_le i)) ≫ eqToHom hi))
          | right wi => exact ⟨wi, rfl⟩
      choose w hw using hy_right
      let wChain : (ProperFaceIndex.{u} n) _⦋d⦌ :=
        { obj := w
          map := fun {i j} hij =>
            (eqToHom (hw i).symm ≫ y.map hij ≫ eqToHom (hw j) :
              Join.right (C := ConePt.{u}) (w i) ⟶ Join.right (w j)).down
          map_id := fun _ => Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))
          map_comp := fun _ _ => Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _)) }
      have hw_eq : (nerveMap (Join.inclRight ConePt.{u}
          (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ)).app (op ⦋d⦌) wChain = y := by
        refine CategoryTheory.Functor.ext (fun i => (hw i).symm) (fun _ _ _ => Subsingleton.elim _ _)
      have hbdry : (fatSkeletonBoundaryMap.{u} n).app (op ⦋d⦌) wChain =
          ⟨((fatSkeletonConeMap.{u} n).app (op ⦋d⦌) z).val,
            (mem_fatSkeletonSubcomplex_iff_zero n _).2 hx⟩ := by
        apply Subtype.ext
        exact congrArg (fun u => (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) u) hw_eq
      change s.inl.app (op ⦋d⦌) ⟨((fatSkeletonConeMap.{u} n).app (op ⦋d⦌) z).val, _⟩ =
        s.inr.app (op ⦋d⦌) z
      rw [← hbdry]
      have hz_eq : (simplicialLeftConeDiagram.app (ProperFaceIndex.{u} n)).app (op ⦋d⦌) wChain = z := by
        apply (ConcreteCategory.bijective_of_isIso ((leftConeNerveIso.{u} _).hom.app (op ⦋d⦌))).1
        change ((simplicialLeftConeDiagram.app _ ≫ (leftConeNerveIso.{u} _).hom).app (op ⦋d⦌)) wChain = y
        rw [leftConeNerveIso_inr]
        exact hw_eq
      rw [← hz_eq]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋d⦌)) wChain
    · rw [dite_eq_right hx]
      have hy0 : (AsSmall.down.obj (((fatSkeletonConeFunctor.{u} n).obj (y.obj 0)).unop)).len = n + 1 := by
        cases h0 : y.obj 0 with
        | left _ => rfl
        | right w => exact False.elim (hx (by simpa [h0, fatSkeletonConeFunctor] using (AsSmall.down.obj w.unop).left.property))
      have hlift : liftTopSimplex n ((fatSkeletonConeMap.{u} n).app (op ⦋d⦌) z) hy0 = y :=
        liftTopSimplex_unique n y hy0
      change (((leftConeNerveIso.{u} _).inv ≫ s.inr).app (op ⦋d⦌))
          (liftTopSimplex n ((fatSkeletonConeMap.{u} n).app (op ⦋d⦌) z) hy0) = s.inr.app (op ⦋d⦌) z
      rw [hlift]
      exact congrArg (s.inr.app (op ⦋d⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (leftConeNerveIso.{u} _).hom_inv_id (op ⦋d⦌)) z)
  · intro s m hml hmr
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    induction d with | op d =>
    induction d using SimplexCategory.rec with | _ d
    change m.app (op ⦋d⦌) x =
      if hx : (AsSmall.down.obj (x.val.obj 0).unop).len ≤ n then
        s.inl.app (op ⦋d⦌) ⟨x.val, (mem_fatSkeletonSubcomplex_iff_zero n x.val).2 hx⟩
      else
        ((leftConeNerveIso.{u} _).inv ≫ s.inr).app (op ⦋d⦌)
          (liftTopSimplex n x (by have := x.property 0; omega))
    by_cases hx : (AsSmall.down.obj (x.val.obj 0).unop).len ≤ n
    · rw [dite_eq_left hx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hml (op ⦋d⦌))
        ⟨x.val, (mem_fatSkeletonSubcomplex_iff_zero n x.val).2 hx⟩
    · rw [dite_eq_right hx]
      have hx0 : (AsSmall.down.obj (x.val.obj 0).unop).len = n + 1 := by
        have := x.property 0; omega
      let eIso := leftConeNerveIso.{u} (AsSmall.{u} (SemiSlice n (n + 1)))ᵒᵖ
      let z := eIso.inv.app (op ⦋d⦌) (liftTopSimplex n x hx0)
      have hinv : eIso.hom.app (op ⦋d⦌) z = liftTopSimplex n x hx0 := by
        have hcomp : eIso.inv.app (op ⦋d⦌) ≫ eIso.hom.app (op ⦋d⦌) = 𝟙 _ :=
          NatTrans.congr_app eIso.inv_hom_id (op ⦋d⦌)
        exact ConcreteCategory.congr_hom hcomp (liftTopSimplex n x hx0)
      have hz : (fatSkeletonConeMap.{u} n).app (op ⦋d⦌) z = x := by
        apply Subtype.ext
        change (nerveMap (fatSkeletonConeFunctor.{u} n)).app (op ⦋d⦌) (eIso.hom.app (op ⦋d⦌) z) = x.val
        rw [hinv]
        exact liftTopSimplex_map_cone n x hx0
      have hmr_z := ConcreteCategory.congr_hom (NatTrans.congr_app hmr (op ⦋d⦌)) z
      change m.app (op ⦋d⦌) ((fatSkeletonConeMap.{u} n).app (op ⦋d⦌) z) = s.inr.app (op ⦋d⦌) z at hmr_z
      rw [hz] at hmr_z
      exact hmr_z

/-- The contravariant diagram-space functor `K ↦ (ihom K).obj C` is right adjoint to its own
opposite `Y ↦ op ((ihom Y).obj C)`, hence sends colimits in `SSet.{u}` to limits in `SSet.{u}`. -/
def contravariantIhomAdjunction (C : SSet.{u}) :
    ((MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}).flip.obj C).rightOp ⊣
      (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}).flip.obj C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f =>
            let f' : Y.unop ⟶ (MonoidalClosed.internalHom.obj (op X)).obj C := f.unop
            MonoidalClosed.curry ((BraidedCategory.braiding Y.unop X).hom ≫
              MonoidalClosed.uncurry f')
          invFun := fun g =>
            let g' : X ⟶ (MonoidalClosed.internalHom.obj Y).obj C := g
            Quiver.Hom.op (MonoidalClosed.curry
              ((BraidedCategory.braiding X Y.unop).hom ≫ MonoidalClosed.uncurry g'))
          left_inv := fun f => by
            apply Quiver.Hom.unop_inj
            let f' : Y.unop ⟶ (MonoidalClosed.internalHom.obj (op X)).obj C := f.unop
            change MonoidalClosed.curry ((BraidedCategory.braiding X Y.unop).hom ≫
                MonoidalClosed.uncurry (MonoidalClosed.curry
                  ((BraidedCategory.braiding Y.unop X).hom ≫ MonoidalClosed.uncurry f'))) = f'
            apply MonoidalClosed.uncurry_injective
            rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
              SymmetricCategory.symmetry_assoc]
          right_inv := fun g => by
            let g' : X ⟶ (MonoidalClosed.internalHom.obj Y).obj C := g
            change MonoidalClosed.curry ((BraidedCategory.braiding Y.unop X).hom ≫
                MonoidalClosed.uncurry (MonoidalClosed.curry
                  ((BraidedCategory.braiding X Y.unop).hom ≫ MonoidalClosed.uncurry g'))) = g'
            apply MonoidalClosed.uncurry_injective
            rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
              SymmetricCategory.symmetry_assoc] }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        apply Quiver.Hom.unop_inj
        let g' : X ⟶ (MonoidalClosed.internalHom.obj Y).obj C := g
        change MonoidalClosed.curry ((BraidedCategory.braiding X' Y.unop).hom ≫
            MonoidalClosed.uncurry (f ≫ g')) =
          MonoidalClosed.curry ((BraidedCategory.braiding X Y.unop).hom ≫
            MonoidalClosed.uncurry g') ≫ (MonoidalClosed.pre f).app C
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          BraidedCategory.braiding_naturality_left_assoc]
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        let f' : Y.unop ⟶ (MonoidalClosed.internalHom.obj (op X)).obj C := f.unop
        change MonoidalClosed.curry ((BraidedCategory.braiding Y'.unop X).hom ≫
            MonoidalClosed.uncurry (g.unop ≫ f')) =
          MonoidalClosed.curry ((BraidedCategory.braiding Y.unop X).hom ≫
            MonoidalClosed.uncurry f') ≫ (MonoidalClosed.pre g.unop).app C
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          BraidedCategory.braiding_naturality_left_assoc] }

/-- Applying the diagram-space functor `Fun(-, C) = (ihom -).obj C` carries the fat-skeleton
pushout square at stage `n → n + 1` to a strict pullback square of diagram simplicial sets. -/
theorem isPullback_fatSkeletonDiagramStep (n : ℕ) (C : SSet.{u}) :
    IsPullback
      ((MonoidalClosed.pre (Subcomplex.homOfLE (fatSkeletonSubcomplex_mono.{u} (Nat.le_succ n)))).app C)
      ((MonoidalClosed.pre (fatSkeletonConeMap.{u} n)).app C)
      ((MonoidalClosed.pre (fatSkeletonBoundaryMap.{u} n)).app C)
      ((MonoidalClosed.pre (simplicialLeftConeDiagram.app (ProperFaceIndex.{u} n))).app C) := by
  let F : SSet.{u}ᵒᵖ ⥤ SSet.{u} :=
    (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}).flip.obj C
  have : F.IsRightAdjoint := (contravariantIhomAdjunction C).isRightAdjoint
  exact ((isPushout_fatSkeletonStep.{u} n).op.map F).flip

/-- The sequential diagram `n ↦ (fatSkeletonSubcomplex.{u} n : SSet.{u})`. -/
def fatSkeletonDiagram : ℕ ⥤ SSet.{u} where
  obj n := (fatSkeletonSubcomplex.{u} n : SSet.{u})
  map {m n} h := Subcomplex.homOfLE (fatSkeletonSubcomplex_mono (leOfHom h))
  map_id _ := by apply (cancel_mono (Subcomplex.ι _)).1; simp
  map_comp _ _ := by apply (cancel_mono (Subcomplex.ι _)).1; simp

/-- The canonical cocone exhibiting `SemiSimplexIndex.{u}` as the union of its finite fat
skeleta. -/
abbrev fatSkeletonCocone : Cocone fatSkeletonDiagram.{u} where
  pt := SemiSimplexIndex.{u}
  ι :=
    { app := fun n => (fatSkeletonSubcomplex.{u} n).ι
      naturality := fun _ _ _ => by simp [fatSkeletonDiagram] }

/-- `SemiSimplexIndex.{u} = N((AsSmall Δ_s)ᵒᵖ)` is the colimit of the sequential filtration
`n ↦ fatSkeletonSubcomplex n` in `SSet.{u}`. -/
def isColimit_fatSkeletonFiltration : IsColimit fatSkeletonCocone.{u} where
  desc s :=
    { app := fun d => ↾fun x =>
        let n := (AsSmall.down.obj (x.obj ⟨0, Nat.succ_pos _⟩).unop).len
        (s.ι.app n).app d ⟨x, fun i =>
          semiSimplexOp_len_le (x.map (homOfLE (Fin.zero_le i)))⟩
      naturality := fun d e g => by
        apply ConcreteCategory.hom_ext
        intro x
        let n₁ := (AsSmall.down.obj (x.obj ⟨0, Nat.succ_pos _⟩).unop).len
        let n₂ := (AsSmall.down.obj ((SemiSimplexIndex.{u}.map g x).obj ⟨0, Nat.succ_pos _⟩).unop).len
        have hle : n₂ ≤ n₁ :=
          semiSimplexOp_len_le (x.map (homOfLE (Fin.zero_le (g.unop.toOrderHom ⟨0, Nat.succ_pos _⟩))))
        have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hle)) e)
          ⟨SemiSimplexIndex.{u}.map g x, fun i =>
            semiSimplexOp_len_le ((SemiSimplexIndex.{u}.map g x).map (homOfLE (Fin.zero_le i)))⟩
        refine hw.symm.trans ?_
        exact ConcreteCategory.congr_hom ((s.ι.app n₁).naturality g)
          ⟨x, fun i => semiSimplexOp_len_le (x.map (homOfLE (Fin.zero_le i)))⟩ }
  fac s n := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    let m := (AsSmall.down.obj (x.val.obj ⟨0, Nat.succ_pos _⟩).unop).len
    have hle : m ≤ n := x.property ⟨0, Nat.succ_pos _⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hle)) d)
      ⟨x.val, fun i => semiSimplexOp_len_le (x.val.map (homOfLE (Fin.zero_le i)))⟩).symm.trans
      (by rfl)
  uniq s u hu := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    let n := (AsSmall.down.obj (x.obj ⟨0, Nat.succ_pos _⟩).unop).len
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hu n) d)
      ⟨x, fun i => semiSimplexOp_len_le (x.map (homOfLE (Fin.zero_le i)))⟩
    exact h

/-- Applying `Fun(-, C) = (ihom -).obj C` to the fat-skeleton exhaustion exhibits the diagram
space `Fun(N((AsSmall Δ_s)ᵒᵖ), C)` as the sequential limit of the finite fat-skeleton diagram
spaces `Fun(fatSkeletonSubcomplex n, C)`. -/
def isLimit_fatSkeletonDiagramTower (C : SSet.{u}) :
    IsLimit (((MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}).flip.obj C).mapCone
      fatSkeletonCocone.{u}.op) := by
  let F : SSet.{u}ᵒᵖ ⥤ SSet.{u} :=
    (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}).flip.obj C
  haveI : F.IsRightAdjoint := (contravariantIhomAdjunction C).isRightAdjoint
  exact isLimitOfPreserves F isColimit_fatSkeletonFiltration.{u}.op

end FatSkeletonFiltration

/-! ### 2. Homological good truncation `goodTruncGE k C` (`τ_{≥ k} C`) -/

section GoodTruncation

/-- Shift embedding `i ↦ k + i` of `ComplexShape.down ℕ` into itself, supporting homological
degrees `≥ k`. -/
def downShiftEmbedding (k : ℕ) :
    (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) where
  f i := k + i
  injective_f _ _ h := Nat.add_left_cancel h
  rel {i₁ i₂} h := by
    change i₂ + 1 = i₁ at h
    change (k + i₂) + 1 = k + i₁
    omega

instance (k : ℕ) : (downShiftEmbedding k).IsRelIff where
  rel' i₁ i₂ h := by
    change (k + i₂) + 1 = k + i₁ at h
    change i₂ + 1 = i₁
    omega

instance (k : ℕ) : (downShiftEmbedding k).IsTruncLE where
  mem_prev {i' j} h := by
    change (k + j) + 1 = i' at h
    exact ⟨j + 1, by dsimp [downShiftEmbedding]; omega⟩

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Good truncation `τ_{≥ k} C` of a nonnegative chain complex `C : ChainComplex A ℕ` to
homological degrees `≥ k`. -/
abbrev goodTruncGE (k : ℕ) (C : ChainComplex A ℕ) : ChainComplex A ℕ :=
  C.truncLE (downShiftEmbedding k)

/-- Canonical monomorphic inclusion `τ_{≥ k} C ⟶ C`. -/
abbrev goodTruncGEι (k : ℕ) (C : ChainComplex A ℕ) : goodTruncGE k C ⟶ C :=
  C.ιTruncLE (downShiftEmbedding k)

/-- Functorial action of `goodTruncGE k` on chain maps. -/
abbrev goodTruncGEMap (k : ℕ) {C D : ChainComplex A ℕ} (φ : C ⟶ D) :
    goodTruncGE k C ⟶ goodTruncGE k D :=
  HomologicalComplex.truncLEMap φ (downShiftEmbedding k)

@[reassoc (attr := simp)]
theorem goodTruncGEι_naturality (k : ℕ) {C D : ChainComplex A ℕ} (φ : C ⟶ D) :
    goodTruncGEMap k φ ≫ goodTruncGEι k D = goodTruncGEι k C ≫ φ :=
  HomologicalComplex.ιTruncLE_naturality φ (downShiftEmbedding k)

/-- Below degree `k`, `goodTruncGE k C` vanishes strictly. -/
theorem goodTruncGE_isZero_of_lt (k : ℕ) (C : ChainComplex A ℕ) {d : ℕ} (hd : d < k) :
    IsZero ((goodTruncGE k C).X d) :=
  (C.truncLE (downShiftEmbedding k)).isZero_X_of_isStrictlySupported (downShiftEmbedding k) d
    (fun i hi => by dsimp [downShiftEmbedding] at hi; omega)

/-- Below degree `k`, the homology of `goodTruncGE k C` vanishes. -/
theorem goodTruncGE_isZero_homology_of_lt (k : ℕ) (C : ChainComplex A ℕ) {d : ℕ} (hd : d < k) :
    IsZero ((goodTruncGE k C).homology d) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ d).1
    ((C.truncLE (downShiftEmbedding k)).exactAt_of_isSupported (downShiftEmbedding k) d
      (fun i hi => by dsimp [downShiftEmbedding] at hi; omega))

/-- In every degree `d ≥ k`, `goodTruncGEι k C : τ_{≥ k} C ⟶ C` is a quasi-isomorphism. -/
theorem goodTruncGEι_quasiIsoAt_of_le (k : ℕ) (C : ChainComplex A ℕ) {d : ℕ} (hd : k ≤ d) :
    QuasiIsoAt (goodTruncGEι k C) d :=
  C.quasiIsoAt_ιTruncLE (downShiftEmbedding k) (j := d - k) (by dsimp [downShiftEmbedding]; omega)

/-- `goodTruncGEι k C : τ_{≥ k} C ⟶ C` is a quasi-isomorphism if and only if `C` is exact in
all degrees `< k` (i.e. `(k - 1)`-connected). -/
theorem goodTruncGEι_quasiIso_iff (k : ℕ) (C : ChainComplex A ℕ) :
    QuasiIso (goodTruncGEι k C) ↔ ∀ d < k, C.ExactAt d := by
  rw [HomologicalComplex.quasiIso_ιTruncLE_iff_isSupported C (downShiftEmbedding k),
    HomologicalComplex.isSupported_iff]
  constructor
  · intro h d hd
    exact h d (fun i hi => by dsimp [downShiftEmbedding] at hi; omega)
  · intro h d hd
    apply h d
    by_contra hge
    exact hd (d - k) (by dsimp [downShiftEmbedding]; omega)

/-- `goodTruncGEMap k φ` is a quasi-isomorphism iff `φ` is a quasi-isomorphism in all
degrees `d ≥ k`. -/
theorem goodTruncGE_quasiIso_map_iff (k : ℕ) {C D : ChainComplex A ℕ} (φ : C ⟶ D) :
    QuasiIso (goodTruncGEMap k φ) ↔ ∀ d, k ≤ d → QuasiIsoAt φ d := by
  rw [HomologicalComplex.quasiIso_truncLEMap_iff φ (downShiftEmbedding k)]
  constructor
  · intro h d hd
    exact h (d - k) d (by dsimp [downShiftEmbedding]; omega)
  · intro h i d hd
    exact h d (by dsimp [downShiftEmbedding] at hd; omega)

/-- Roof good-truncation receiver: given any quasi-isomorphism `s : W ⟶ S` into a complex `S`
exact in degrees `< k`, `goodTruncGEι k W : τ_{≥ k} W ⟶ W` and `goodTruncGEι k W ≫ s` are
both quasi-isomorphisms while `τ_{≥ k} W` strictly vanishes in degrees `< k`. -/
theorem goodTruncGE_roof_quasiIso (k : ℕ) {W S : ChainComplex A ℕ} (s : W ⟶ S) [QuasiIso s]
    (hS : ∀ d < k, S.ExactAt d) :
    QuasiIso (goodTruncGEι k W) ∧ QuasiIso (goodTruncGEι k W ≫ s) := by
  have hW : QuasiIso (goodTruncGEι k W) := by
    rw [goodTruncGEι_quasiIso_iff]
    intro d hd
    exact (exactAt_iff_of_quasiIsoAt s d).2 (hS d hd)
  exact ⟨hW, inferInstance⟩

end GoodTruncation

/-! ### 3. Literal mapping-cone (`homotopyCofiber`) stabilization and additive preservation -/

section ConeStabilization

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]

/-- In every degree `d`, the mapping-cone inclusion `homotopyCofiber.inr f : Y ⟶ homotopyCofiber f`
is a split monomorphism with retraction `homotopyCofiber.sndX f d`. -/
theorem homotopyCofiber_inr_isSplitMono_f {K Y : ChainComplex A ℕ} (f : K ⟶ Y) (d : ℕ) :
    IsSplitMono ((homotopyCofiber.inr f).f d) :=
  ⟨⟨homotopyCofiber.sndX f d, homotopyCofiber.inrX_sndX f d⟩⟩

/-- If `K` strictly vanishes in all degrees `< k`, then `homotopyCofiber.inr f` is an
isomorphism in every degree `d ≤ k`. -/
theorem isIso_homotopyCofiber_inr_f_of_le {K Y : ChainComplex A ℕ} (f : K ⟶ Y) (k : ℕ)
    (hK : ∀ d < k, IsZero (K.X d)) {d : ℕ} (hd : d ≤ k) :
    IsIso ((homotopyCofiber.inr f).f d) := by
  cases d with
  | zero =>
    refine ⟨homotopyCofiber.sndX f 0, homotopyCofiber.inrX_sndX f 0, ?_⟩
    exact homotopyCofiber.sndX_inrX f 0 (by decide)
  | succ m =>
    have hm : m < k := Nat.lt_of_succ_le hd
    have hz : IsZero (K.X m) := hK m hm
    refine ⟨homotopyCofiber.sndX f (m + 1), homotopyCofiber.inrX_sndX f (m + 1), ?_⟩
    apply homotopyCofiber.ext_from_X f m (m + 1) rfl
    · exact hz.eq_of_src _ _
    · simp

private theorem shortComplex_isIso_of_components {B : Type u} [Category.{v} B] [HasZeroMorphisms B]
    {S T : ShortComplex B} (φ : S ⟶ T) (h1 : IsIso φ.τ₁) (h2 : IsIso φ.τ₂) (h3 : IsIso φ.τ₃) :
    IsIso φ := by
  let invHom : T ⟶ S :=
    { τ₁ := inv φ.τ₁
      τ₂ := inv φ.τ₂
      τ₃ := inv φ.τ₃
      comm₁₂ := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, φ.comm₁₂, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id]
      comm₂₃ := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, φ.comm₂₃, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id] }
  refine ⟨⟨invHom, ?_, ?_⟩⟩ <;> · ext <;> simp [invHom]

/-- If `K` strictly vanishes in degrees `< k`, then in an abelian category `homotopyCofiber.inr f`
is a quasi-isomorphism in every degree `d < k`. -/
theorem quasiIsoAt_homotopyCofiber_inr_of_lt {B : Type u} [Category.{v} B] [Abelian B]
    {K Y : ChainComplex B ℕ} (f : K ⟶ Y) (k : ℕ)
    (hK : ∀ d < k, IsZero (K.X d)) {d : ℕ} (hd : d < k) :
    QuasiIsoAt (homotopyCofiber.inr f) d := by
  have h0 : IsIso ((homotopyCofiber.inr f).f d) :=
    isIso_homotopyCofiber_inr_f_of_le f k hK (le_of_lt hd)
  have h1 : IsIso ((homotopyCofiber.inr f).f (d + 1)) :=
    isIso_homotopyCofiber_inr_f_of_le f k hK (Nat.succ_le_of_lt hd)
  have hprev : IsIso ((homotopyCofiber.inr f).f ((ComplexShape.down ℕ).prev d)) := by
    have hp : (ComplexShape.down ℕ).prev d = d + 1 := (ComplexShape.down ℕ).prev_eq' rfl
    rw [hp]
    exact h1
  have hnext : IsIso ((homotopyCofiber.inr f).f ((ComplexShape.down ℕ).next d)) := by
    cases d with
    | zero =>
      have hn : (ComplexShape.down ℕ).next 0 = 0 := by
        simp [ComplexShape.next]
      rw [hn]
      exact h0
    | succ m =>
      have hn : (ComplexShape.down ℕ).next (m + 1) = m := (ComplexShape.down ℕ).next_eq' rfl
      rw [hn]
      exact isIso_homotopyCofiber_inr_f_of_le f k hK (by omega)
  have hsc : IsIso ((HomologicalComplex.shortComplexFunctor B (ComplexShape.down ℕ) d).map
      (homotopyCofiber.inr f)) :=
    shortComplex_isIso_of_components _ hprev h0 hnext
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((HomologicalComplex.shortComplexFunctor B (ComplexShape.down ℕ) d ⋙
    ShortComplex.homologyFunctor B).map (homotopyCofiber.inr f))
  exact Functor.map_isIso (ShortComplex.homologyFunctor B) _

/-- Any additive functor `H : A ⥤ B` commutes with `homotopyCofiber` compatibly with `inr`. -/
def homotopyCofiber_mapHomologicalComplexObjIso {B : Type w} [Category.{v} B]
    [Preadditive B] [HasBinaryBiproducts B]
    (H : A ⥤ B) [H.Additive] {K Y : ChainComplex A ℕ} (f : K ⟶ Y) :
    (H.mapHomologicalComplex (ComplexShape.down ℕ)).obj (homotopyCofiber f) ≅
      homotopyCofiber ((H.mapHomologicalComplex (ComplexShape.down ℕ)).map f) :=
  homotopyCofiber.mapHomologicalComplexObjIso f H

@[reassoc (attr := simp)]
theorem homotopyCofiber_inr_mapHomologicalComplexObjIso_hom {B : Type w} [Category.{v} B]
    [Preadditive B] [HasBinaryBiproducts B]
    (H : A ⥤ B) [H.Additive] {K Y : ChainComplex A ℕ} (f : K ⟶ Y) :
    (H.mapHomologicalComplex (ComplexShape.down ℕ)).map (homotopyCofiber.inr f) ≫
        (homotopyCofiber_mapHomologicalComplexObjIso H f).hom =
      homotopyCofiber.inr ((H.mapHomologicalComplex (ComplexShape.down ℕ)).map f) :=
  homotopyCofiber.inr_mapHomologicalComplexObjIso_hom f H

/-- In particular, `preadditiveCoyoneda.obj (op P) : A ⥤ AddCommGrpCat.{v}` commutes with
literal mapping cones for every `P : A`. -/
def preadditiveCoyonedaHomotopyCofiberIso (P : A) {K Y : ChainComplex A ℕ} (f : K ⟶ Y) :
    ((preadditiveCoyoneda.obj (op P)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (homotopyCofiber f) ≅
      homotopyCofiber
        (((preadditiveCoyoneda.obj (op P)).mapHomologicalComplex (ComplexShape.down ℕ)).map f) :=
  homotopyCofiber_mapHomologicalComplexObjIso (preadditiveCoyoneda.obj (op P)) f

end ConeStabilization

/-! ### 4. Eventual-constant (degreewise-stabilizing) sequential towers and colimit `Y_∞` -/

section StabilizingTowers

/-- A sequential tower `ℕ ⥤ ChainComplex A ℕ` that stabilizes by isomorphisms in every
homological degree `d` from stage `stabThreshold d` onward. -/
structure StabilizingChainTower (A : Type u) [Category.{v} A] [HasZeroMorphisms A] where
  /-- The underlying sequential diagram `Y₀ → Y₁ → Y₂ → ⋯` of nonnegative chain complexes. -/
  diagram : ℕ ⥤ ChainComplex A ℕ
  /-- The stabilization stage for each homological degree `d`. -/
  stabThreshold : ℕ → ℕ
  /-- From stage `stabThreshold d` onward, every step map is an isomorphism in degree `d`. -/
  isIso_step : ∀ (d n : ℕ), stabThreshold d ≤ n →
    IsIso ((diagram.map (homOfLE (Nat.le_succ n))).f d)

namespace StabilizingChainTower

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] (T : StabilizingChainTower A)

/-- For `stabThreshold d ≤ m ≤ n`, the transition map `Y_m → Y_n` is an isomorphism in
degree `d`. -/
theorem isIso_map_f_of_le (d : ℕ) {m n : ℕ} (hm : T.stabThreshold d ≤ m) (hmn : m ≤ n) :
    IsIso ((T.diagram.map (homOfLE hmn)).f d) := by
  induction hmn with
  | refl =>
    have hid : T.diagram.map (homOfLE (le_refl m)) = 𝟙 _ := T.diagram.map_id m
    rw [hid]
    infer_instance
  | @step k hmk ih =>
    have hcomp : homOfLE (Nat.le_succ_of_le hmk) =
        (homOfLE hmk : m ⟶ k) ≫ (homOfLE (Nat.le_succ k) : k ⟶ k + 1) := rfl
    rw [hcomp, T.diagram.map_comp, HomologicalComplex.comp_f]
    have : IsIso ((T.diagram.map (homOfLE hmk)).f d) := ih
    have : IsIso ((T.diagram.map (homOfLE (Nat.le_succ k))).f d) :=
      T.isIso_step d k (hm.trans hmk)
    infer_instance

/-- Stabilization isomorphism `(Y_{N d}).X d ≅ (Y_n).X d` for any `n ≥ stabThreshold d`. -/
def stabIso (d n : ℕ) (h : T.stabThreshold d ≤ n) :
    (T.diagram.obj (T.stabThreshold d)).X d ≅ (T.diagram.obj n).X d :=
  haveI := T.isIso_map_f_of_le d le_rfl h
  asIso ((T.diagram.map (homOfLE h)).f d)

@[simp]
theorem stabIso_hom (d n : ℕ) (h : T.stabThreshold d ≤ n) :
    (T.stabIso d n h).hom = (T.diagram.map (homOfLE h)).f d :=
  rfl

theorem stabIso_comp_map (d : ℕ) {m n : ℕ} (hm : T.stabThreshold d ≤ m) (hmn : m ≤ n) :
    (T.stabIso d m hm).hom ≫ (T.diagram.map (homOfLE hmn)).f d =
      (T.stabIso d n (hm.trans hmn)).hom := by
  rw [stabIso_hom, stabIso_hom, ← HomologicalComplex.comp_f, ← T.diagram.map_comp]
  rfl

theorem map_comp_stabIso_inv (d : ℕ) {m n : ℕ} (hm : T.stabThreshold d ≤ m) (hmn : m ≤ n) :
    (T.diagram.map (homOfLE hmn)).f d ≫ (T.stabIso d n (hm.trans hmn)).inv =
      (T.stabIso d m hm).inv := by
  rw [← cancel_epi (T.stabIso d m hm).hom, ← Category.assoc, stabIso_comp_map,
    Iso.hom_inv_id, Iso.hom_inv_id]

/-- Stage-independent transition formula: for any `M ≥ max (N i) (N j)`, transporting
`(Y_M).d i j` back to `X i` and `X j` is independent of the choice of `M`. -/
theorem transported_d_eq {i j M₁ M₂ : ℕ}
    (hi₁ : T.stabThreshold i ≤ M₁) (hj₁ : T.stabThreshold j ≤ M₁)
    (hi₂ : T.stabThreshold i ≤ M₂) (hj₂ : T.stabThreshold j ≤ M₂) :
    (T.stabIso i M₁ hi₁).hom ≫ (T.diagram.obj M₁).d i j ≫ (T.stabIso j M₁ hj₁).inv =
      (T.stabIso i M₂ hi₂).hom ≫ (T.diagram.obj M₂).d i j ≫ (T.stabIso j M₂ hj₂).inv := by
  let M := max M₁ M₂
  have h1 : M₁ ≤ M := le_max_left _ _
  have h2 : M₂ ≤ M := le_max_right _ _
  have step : ∀ {K : ℕ} (hKM : K ≤ M) (hiK : T.stabThreshold i ≤ K) (hjK : T.stabThreshold j ≤ K),
      (T.stabIso i K hiK).hom ≫ (T.diagram.obj K).d i j ≫ (T.stabIso j K hjK).inv =
        (T.stabIso i M (hiK.trans hKM)).hom ≫ (T.diagram.obj M).d i j ≫
          (T.stabIso j M (hjK.trans hKM)).inv := fun {K} hKM hiK hjK => by
    rw [← T.map_comp_stabIso_inv j hjK hKM, ← Category.assoc ((T.diagram.obj K).d i j),
      ← (T.diagram.map (homOfLE hKM)).comm i j, Category.assoc, ← Category.assoc (T.stabIso i K hiK).hom,
      T.stabIso_comp_map i hiK hKM]
  exact (step h1 hi₁ hj₁).trans (step h2 hi₂ hj₂).symm

/-- The genuine eventual-constant colimit complex `Y_∞ : ChainComplex A ℕ`, built using NO
colimits in `A`: its degree-`d` object is `(Y_{N d}).X d`. -/
abbrev limitComplex : ChainComplex A ℕ where
  X d := (T.diagram.obj (T.stabThreshold d)).X d
  d i j :=
    (T.stabIso i (max (T.stabThreshold i) (T.stabThreshold j)) (le_max_left _ _)).hom ≫
      (T.diagram.obj (max (T.stabThreshold i) (T.stabThreshold j))).d i j ≫
      (T.stabIso j (max (T.stabThreshold i) (T.stabThreshold j)) (le_max_right _ _)).inv
  shape i j h := by
    rw [(T.diagram.obj _).shape i j h, zero_comp, comp_zero]
  d_comp_d' i j k _ _ := by
    let M := max (T.stabThreshold i) (max (T.stabThreshold j) (T.stabThreshold k))
    have hi : T.stabThreshold i ≤ M := le_max_left _ _
    have hj : T.stabThreshold j ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hk : T.stabThreshold k ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    rw [T.transported_d_eq (le_max_left _ _) (le_max_right _ _) hi hj,
      T.transported_d_eq (le_max_left _ _) (le_max_right _ _) hj hk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.d_comp_d_assoc,
      zero_comp, comp_zero]

/-- Degree-`d` formula for the cocone leg `Y_n ⟶ Y_∞`: advance to `max n (N d)` and apply
the stabilization inverse. -/
def coconeLeg (n : ℕ) : T.diagram.obj n ⟶ T.limitComplex where
  f d := (T.diagram.map (homOfLE (le_max_left n (T.stabThreshold d)))).f d ≫
    (T.stabIso d (max n (T.stabThreshold d)) (le_max_right n (T.stabThreshold d))).inv
  comm' i j _ := by
    let M := max n (max (T.stabThreshold i) (T.stabThreshold j))
    have hnM : n ≤ M := le_max_left _ _
    have hiM : T.stabThreshold i ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hjM : T.stabThreshold j ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hniM : max n (T.stabThreshold i) ≤ M := max_le hnM hiM
    have hnjM : max n (T.stabThreshold j) ≤ M := max_le hnM hjM
    have hL : (T.diagram.map (homOfLE (le_max_left n (T.stabThreshold j)))).f j ≫
        (T.stabIso j (max n (T.stabThreshold j)) (le_max_right _ _)).inv =
        (T.diagram.map (homOfLE hnM)).f j ≫ (T.stabIso j M hjM).inv := by
      rw [← T.map_comp_stabIso_inv j (le_max_right _ _) hnjM, ← Category.assoc,
        ← HomologicalComplex.comp_f, ← T.diagram.map_comp]; rfl
    have hR : (T.diagram.map (homOfLE (le_max_left n (T.stabThreshold i)))).f i ≫
        (T.stabIso i (max n (T.stabThreshold i)) (le_max_right _ _)).inv =
        (T.diagram.map (homOfLE hnM)).f i ≫ (T.stabIso i M hiM).inv := by
      rw [← T.map_comp_stabIso_inv i (le_max_right _ _) hniM, ← Category.assoc,
        ← HomologicalComplex.comp_f, ← T.diagram.map_comp]; rfl
    dsimp only [limitComplex]
    rw [hL, hR, T.transported_d_eq (le_max_left _ _) (le_max_right _ _) hiM hjM]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((T.diagram.obj n).d i j), ← (T.diagram.map (homOfLE hnM)).comm i j,
      Category.assoc]

theorem coconeLeg_f_at_threshold (d : ℕ) :
    (T.coconeLeg (T.stabThreshold d)).f d = 𝟙 ((T.limitComplex).X d) := by
  dsimp only [coconeLeg]
  exact (T.stabIso d (max (T.stabThreshold d) (T.stabThreshold d)) (le_max_right _ _)).hom_inv_id

theorem coconeLeg_f_of_ge {n d : ℕ} (h : T.stabThreshold d ≤ n) :
    (T.coconeLeg n).f d = (T.stabIso d n h).inv :=
  T.map_comp_stabIso_inv d h (le_max_left n (T.stabThreshold d))

/-- The canonical cocone `Y_• ⟶ Y_∞` in `ChainComplex A ℕ`. -/
abbrev cocone : Cocone T.diagram where
  pt := T.limitComplex
  ι :=
    { app := T.coconeLeg
      naturality := fun m n hmn => by
        ext d
        change (T.diagram.map hmn).f d ≫ (T.coconeLeg n).f d = (T.coconeLeg m).f d ≫ 𝟙 _
        rw [Category.comp_id]
        dsimp only [coconeLeg]
        have hle : max m (T.stabThreshold d) ≤ max n (T.stabThreshold d) :=
          max_le_max (leOfHom hmn) le_rfl
        rw [← T.map_comp_stabIso_inv d (le_max_right m (T.stabThreshold d)) hle,
          ← Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f,
          ← HomologicalComplex.comp_f, ← T.diagram.map_comp, ← T.diagram.map_comp]
        rfl }

/-- **Unconditional eventual-constant colimit theorem**: `T.cocone` is a colimit cocone in
`ChainComplex A ℕ`, requiring NO filtered colimits or arbitrary coproducts in `A`. -/
def isColimitCocone : IsColimit T.cocone where
  desc s :=
    { f := fun d => (s.ι.app (T.stabThreshold d)).f d
      comm' := fun i j _ => by
        let M := max (T.stabThreshold i) (T.stabThreshold j)
        have hi : T.stabThreshold i ≤ M := le_max_left _ _
        have hj : T.stabThreshold j ≤ M := le_max_right _ _
        have hwi : (T.stabIso i M hi).hom ≫ (s.ι.app M).f i = (s.ι.app (T.stabThreshold i)).f i := by
          rw [stabIso_hom, ← HomologicalComplex.comp_f, s.w (homOfLE hi)]
        have hwj : (T.stabIso j M hj).hom ≫ (s.ι.app M).f j = (s.ι.app (T.stabThreshold j)).f j := by
          rw [stabIso_hom, ← HomologicalComplex.comp_f, s.w (homOfLE hj)]
        change (s.ι.app (T.stabThreshold i)).f i ≫ s.pt.d i j =
          ((T.stabIso i M hi).hom ≫ (T.diagram.obj M).d i j ≫ (T.stabIso j M hj).inv) ≫
            (s.ι.app (T.stabThreshold j)).f j
        rw [Category.assoc, Category.assoc, ← hwj, Iso.inv_hom_id_assoc, ← (s.ι.app M).comm i j,
          ← Category.assoc, hwi]
        rfl }
  fac s n := by
    ext d
    dsimp only [cocone, coconeLeg, HomologicalComplex.comp_f]
    let M := max n (T.stabThreshold d)
    have hn : n ≤ M := le_max_left _ _
    have hd : T.stabThreshold d ≤ M := le_max_right _ _
    have hwd : (T.stabIso d M hd).hom ≫ (s.ι.app M).f d = (s.ι.app (T.stabThreshold d)).f d := by
      rw [stabIso_hom, ← HomologicalComplex.comp_f, s.w (homOfLE hd)]
    change ((T.diagram.map (homOfLE hn)).f d ≫ (T.stabIso d M hd).inv) ≫
        (s.ι.app (T.stabThreshold d)).f d = (s.ι.app n).f d
    rw [Category.assoc, ← hwd, Iso.inv_hom_id_assoc, ← HomologicalComplex.comp_f, s.w (homOfLE hn)]
  uniq s u hu := by
    apply HomologicalComplex.Hom.ext; funext d
    have h := congrArg (fun φ => φ.f d) (hu (T.stabThreshold d))
    simpa [cocone, coconeLeg_f_at_threshold] using h

/-- For `n ≥ stabThreshold d`, the cocone leg `Y_n ⟶ Y_∞` is an isomorphism in degree `d`. -/
theorem isIso_cocone_ι_f_of_le (d : ℕ) {n : ℕ} (h : T.stabThreshold d ≤ n) :
    IsIso ((T.cocone.ι.app n).f d) := by
  change IsIso ((T.coconeLeg n).f d)
  rw [T.coconeLeg_f_of_ge h]
  infer_instance

/-- Homology stabilization: in an abelian category `A`, once `n` reaches the stabilization
thresholds of degrees `d - 1`, `d`, and `d + 1`, the cocone leg `Y_n ⟶ Y_∞` induces an
isomorphism on `H_d`. -/
theorem quasiIsoAt_cocone_ι {B : Type u} [Category.{v} B] [Abelian B]
    (T : StabilizingChainTower B) (d n : ℕ)
    (h0 : T.stabThreshold d ≤ n)
    (h1 : T.stabThreshold (d + 1) ≤ n)
    (hprev_deg : T.stabThreshold (d - 1) ≤ n) :
    QuasiIsoAt (T.cocone.ι.app n) d := by
  have hi0 : IsIso ((T.cocone.ι.app n).f d) := T.isIso_cocone_ι_f_of_le d h0
  have hi1 : IsIso ((T.cocone.ι.app n).f (d + 1)) := T.isIso_cocone_ι_f_of_le (d + 1) h1
  have hip : IsIso ((T.cocone.ι.app n).f ((ComplexShape.down ℕ).prev d)) := by
    have hp : (ComplexShape.down ℕ).prev d = d + 1 := (ComplexShape.down ℕ).prev_eq' rfl
    rw [hp]; exact hi1
  have hin : IsIso ((T.cocone.ι.app n).f ((ComplexShape.down ℕ).next d)) := by
    cases d with
    | zero =>
      have hn : (ComplexShape.down ℕ).next 0 = 0 := by simp [ComplexShape.next]
      rw [hn]; exact hi0
    | succ m =>
      have hn : (ComplexShape.down ℕ).next (m + 1) = m := (ComplexShape.down ℕ).next_eq' rfl
      rw [hn]
      exact T.isIso_cocone_ι_f_of_le m hprev_deg
  have hsc : IsIso ((HomologicalComplex.shortComplexFunctor B (ComplexShape.down ℕ) d).map
      (T.cocone.ι.app n)) :=
    shortComplex_isIso_of_components _ hip hi0 hin
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((HomologicalComplex.shortComplexFunctor B (ComplexShape.down ℕ) d ⋙
    ShortComplex.homologyFunctor B).map (T.cocone.ι.app n))
  exact Functor.map_isIso (ShortComplex.homologyFunctor B) _

/-- Levelwise quasi-isomorphisms between stabilizing towers induce a quasi-isomorphism on
their eventual-constant colimit complexes. -/
theorem quasiIso_limitComplexMap {B : Type u} [Category.{v} B] [Abelian B]
    {T₁ T₂ : StabilizingChainTower B} (α : T₁.diagram ⟶ T₂.diagram)
    (hα : ∀ n, QuasiIso (α.app n)) :
    QuasiIso (T₁.isColimitCocone.desc
      ({ pt := T₂.cocone.pt, ι := α ≫ T₂.cocone.ι } : Cocone T₁.diagram)) := by
  rw [quasiIso_iff]
  intro d
  let n := max (max (T₁.stabThreshold d) (max (T₁.stabThreshold (d + 1)) (T₁.stabThreshold (d - 1))))
    (max (T₂.stabThreshold d) (max (T₂.stabThreshold (d + 1)) (T₂.stabThreshold (d - 1))))
  have h1 : QuasiIsoAt (T₁.cocone.ι.app n) d := T₁.quasiIsoAt_cocone_ι d n
    ((le_max_left _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have h2 : QuasiIsoAt (T₂.cocone.ι.app n) d := T₂.quasiIsoAt_cocone_ι d n
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hαn : QuasiIsoAt (α.app n) d := by
    have := hα n; infer_instance
  let c : Cocone T₁.diagram := { pt := T₂.cocone.pt, ι := α ≫ T₂.cocone.ι }
  have hfac : T₁.cocone.ι.app n ≫ T₁.isColimitCocone.desc c =
      α.app n ≫ T₂.cocone.ι.app n :=
    T₁.isColimitCocone.fac c n
  rw [← quasiIsoAt_iff_comp_left (T₁.cocone.ι.app n) _ d, hfac]
  exact quasiIsoAt_comp (α.app n) (T₂.cocone.ι.app n) d

/-- Pushing forward a stabilizing chain tower along any zero-preserving functor `F : A ⥤ B`
preserves the stabilization thresholds verbatim. -/
def map {B : Type w} [Category.{v} B] [HasZeroMorphisms B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] : StabilizingChainTower B where
  diagram := T.diagram ⋙ F.mapHomologicalComplex (ComplexShape.down ℕ)
  stabThreshold := T.stabThreshold
  isIso_step d n hn := by
    have := T.isIso_step d n hn
    change IsIso (F.map ((T.diagram.map (homOfLE (Nat.le_succ n))).f d))
    infer_instance

/-- Canonical isomorphism identifying `(F.mapHomologicalComplex _).mapCocone T.cocone` with
`(T.map F).cocone`. -/
def mapCoconeIso {B : Type w} [Category.{v} B] [HasZeroMorphisms B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).mapCocone T.cocone ≅ (T.map F).cocone :=
  Cocone.ext
    (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun i j _ => by
      change 𝟙 _ ≫ ((T.map F).limitComplex).d i j =
        F.map ((T.limitComplex).d i j) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      dsimp only [limitComplex, map, stabIso]
      rw [F.map_comp, F.map_comp]
      congr 2
      have := T.isIso_map_f_of_le j le_rfl (le_max_right (T.stabThreshold i) (T.stabThreshold j))
      exact (F.map_inv ((T.diagram.map (homOfLE (le_max_right _ _))).f j)).symm))
    (fun n => by
      ext d
      change F.map ((T.coconeLeg n).f d) ≫ 𝟙 _ = ((T.map F).coconeLeg n).f d
      rw [Category.comp_id]
      dsimp only [coconeLeg, map, stabIso]
      rw [F.map_comp]
      congr 1
      have := T.isIso_map_f_of_le d le_rfl (le_max_right n (T.stabThreshold d))
      exact F.map_inv ((T.diagram.map (homOfLE (le_max_right n (T.stabThreshold d)))).f d))

/-- **Absolute preservation of eventual-constant colimits**: EVERY zero-preserving functor
`F : A ⥤ B` (including `preadditiveCoyoneda.obj (op P)` for arbitrary `P : A`, and exact
embeddings `A ↪ Ind(A)`) preserves `T.isColimitCocone` as a colimit cocone. -/
def isColimit_mapCocone {B : Type w} [Category.{v} B] [HasZeroMorphisms B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] :
    IsColimit ((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapCocone T.cocone) :=
  IsColimit.ofIsoColimit (T.map F).isColimitCocone (T.mapCoconeIso F).symm

/-- For classically projective `P` in an arbitrary abelian category `A`,
`preadditiveCoyoneda.obj (op P) : A ⥤ AddCommGrpCat.{v}` preserves BOTH the eventual-constant
colimit cocone `T.cocone` AND quasi-isomorphisms between stabilizing towers (at every stage
and on the colimit `Y_∞`). -/
theorem preadditiveCoyoneda_preserves_stabilizingTower_quasiIso
    {B : Type u} [Category.{v} B] [Abelian B] (P : B) [Projective P]
    {T₁ T₂ : StabilizingChainTower B} (α : T₁.diagram ⟶ T₂.diagram)
    (hα : ∀ n, QuasiIso (α.app n)) :
    let F := preadditiveCoyoneda.obj (op P)
    Nonempty (IsColimit ((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapCocone T₁.cocone)) ∧
      QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (T₁.isColimitCocone.desc
          ({ pt := T₂.cocone.pt, ι := α ≫ T₂.cocone.ι } : Cocone T₁.diagram))) := by
  let F : B ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op P)
  have : F.PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).1 inferInstance
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  have : QuasiIso (T₁.isColimitCocone.desc
      ({ pt := T₂.cocone.pt, ι := α ≫ T₂.cocone.ι } : Cocone T₁.diagram)) :=
    quasiIso_limitComplexMap α hα
  exact ⟨⟨T₁.isColimit_mapCocone F⟩, inferInstance⟩

end StabilizingChainTower

end StabilizingTowers

/-! ### 5. Constructive fat-skeleton cone tower builder (`ConeTowerData` & `RoofConeTowerData`) -/

section ConeTowerBuilder

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]

/-- Constructive data for an iterative mapping-cone tower `Y₀ → Y₁ → Y₂ → ⋯` in
`ChainComplex A ℕ`: at stage `n`, an attaching complex `K n` vanishing strictly in degrees
`< n` and a chain map `attaching n : K n ⟶ Y n`, setting `Y (n + 1) = homotopyCofiber (attaching n)`. -/
structure ConeTowerData (A : Type u) [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A] where
  /-- Base nonnegative chain complex `Y₀`. -/
  base : ChainComplex A ℕ
  /-- Inductive step producing at stage `n` (given `Y_n`) an attaching complex `K_n` vanishing
  in degrees `< n` and an attaching chain map `K_n ⟶ Y_n`. -/
  step : (n : ℕ) → (Y : ChainComplex A ℕ) →
    Σ K : ChainComplex A ℕ, PLift (∀ d < n, IsZero (K.X d)) × (K ⟶ Y)

namespace ConeTowerData

/-- The `n`-th finite cone stage `Y_n` of `D`, built recursively using only finite biproducts. -/
def stage (D : ConeTowerData A) (n : ℕ) : ChainComplex A ℕ :=
  match n with
  | 0 => D.base
  | n + 1 => homotopyCofiber (D.step n (D.stage n)).2.2

/-- The attaching complex `K_n` at stage `n`. -/
abbrev attachingObj (D : ConeTowerData A) (n : ℕ) : ChainComplex A ℕ := (D.step n (D.stage n)).1

/-- The attaching map `K_n ⟶ Y_n` at stage `n`. -/
abbrev attachingMap (D : ConeTowerData A) (n : ℕ) : D.attachingObj n ⟶ D.stage n :=
  (D.step n (D.stage n)).2.2

/-- Strict vanishing of `K_n` in degrees `< n`. -/
theorem attachingObj_isZero (D : ConeTowerData A) (n : ℕ) {d : ℕ} (hd : d < n) :
    IsZero ((D.attachingObj n).X d) :=
  (D.step n (D.stage n)).2.1.down d hd

/-- Transition map `Y_n ⟶ Y_{n+1} = homotopyCofiber (attachingMap n)`. -/
def stageStep (D : ConeTowerData A) (n : ℕ) : D.stage n ⟶ D.stage (n + 1) :=
  homotopyCofiber.inr (D.attachingMap n)

/-- Composite of `k` consecutive cone steps `Y_m ⟶ Y_{m + k}`. -/
def stageStepComp (D : ConeTowerData A) (m : ℕ) (k : ℕ) : D.stage m ⟶ D.stage (m + k) :=
  match k with
  | 0 => 𝟙 (D.stage m)
  | k + 1 => D.stageStepComp m k ≫ D.stageStep (m + k)

/-- Composite transition `Y_m ⟶ Y_n` for `m ≤ n`. -/
def stageTransition (D : ConeTowerData A) {m n : ℕ} (h : m ≤ n) : D.stage m ⟶ D.stage n :=
  D.stageStepComp m (n - m) ≫ eqToHom (congrArg D.stage (Nat.add_sub_of_le h))

theorem stageTransition_refl (D : ConeTowerData A) (m : ℕ) :
    D.stageTransition (le_refl m) = 𝟙 (D.stage m) := by
  have aux : ∀ (k : ℕ) (hk : k = 0) (p : m + k = m),
      D.stageStepComp m k ≫ eqToHom (congrArg D.stage p) = 𝟙 (D.stage m) := by
    intro k hk p; subst hk; simp [stageStepComp]
  exact aux (m - m) (Nat.sub_self m) (Nat.add_sub_of_le (le_refl m))

theorem stageTransition_step (D : ConeTowerData A) {m n : ℕ} (h : m ≤ n) :
    D.stageTransition (Nat.le_succ_of_le h) = D.stageTransition h ≫ D.stageStep n := by
  have aux : ∀ (k : ℕ) (hn : m + k = n),
      D.stageStepComp m (k + 1) ≫ eqToHom (congrArg D.stage (congrArg (· + 1) hn)) =
      (D.stageStepComp m k ≫ eqToHom (congrArg D.stage hn)) ≫ D.stageStep n := by
    intro k hn; subst hn; simp [stageStepComp]
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  have heq : ∀ {a b : ℕ} (hab : a = b) (p : m + a = n + 1),
      D.stageStepComp m a ≫ eqToHom (congrArg D.stage p) =
      D.stageStepComp m b ≫ eqToHom (congrArg D.stage (hab ▸ p)) := by
    intro a b hab p; subst hab; rfl
  dsimp only [stageTransition]
  rw [heq hsub (Nat.add_sub_of_le (Nat.le_succ_of_le h))]
  exact aux (n - m) (Nat.add_sub_of_le h)

theorem stageTransition_trans (D : ConeTowerData A) {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    D.stageTransition (hlm.trans hmn) = D.stageTransition hlm ≫ D.stageTransition hmn := by
  induction hmn with
  | refl => simp [stageTransition_refl]
  | @step k hmk ih =>
    rw [stageTransition_step D (hlm.trans hmk), ih, stageTransition_step D hmk, Category.assoc]

/-- The sequential diagram `ℕ ⥤ ChainComplex A ℕ` of finite cone stages `Y₀ → Y₁ → Y₂ → ⋯`. -/
def diagram (D : ConeTowerData A) : ℕ ⥤ ChainComplex A ℕ where
  obj := D.stage
  map h := D.stageTransition (leOfHom h)
  map_id m := D.stageTransition_refl m
  map_comp f g := D.stageTransition_trans (leOfHom f) (leOfHom g)

theorem diagram_map_succ (D : ConeTowerData A) (n : ℕ) :
    D.diagram.map (homOfLE (Nat.le_succ n)) = D.stageStep n := by
  change D.stageTransition (Nat.le_succ n) = D.stageStep n
  rw [stageTransition_step D (le_refl n), stageTransition_refl, Category.id_comp]

/-- `D` as a `StabilizingChainTower A` with linear stabilization threshold `stabThreshold d = d`. -/
def toStabilizingTower (D : ConeTowerData A) : StabilizingChainTower A where
  diagram := D.diagram
  stabThreshold := id
  isIso_step d n hn := by
    rw [D.diagram_map_succ n]
    exact isIso_homotopyCofiber_inr_f_of_le (D.attachingMap n) n
      (fun m hm => D.attachingObj_isZero n hm) hn

/-- The genuine eventual-constant limit complex `Y_∞` of the constructive cone tower, built
using ONLY finite biproducts in `A`. -/
abbrev limitComplex (D : ConeTowerData A) : ChainComplex A ℕ := D.toStabilizingTower.limitComplex

/-- `Y_∞` is unconditionally the colimit of `Y₀ → Y₁ → Y₂ → ⋯` in `ChainComplex A ℕ`. -/
def isColimitConeTower (D : ConeTowerData A) : IsColimit D.toStabilizingTower.cocone :=
  D.toStabilizingTower.isColimitCocone

/-- Homology stabilization of the constructive cone tower: in an abelian category, for every
`n ≥ d + 1`, the canonical map `Y_n ⟶ Y_∞` induces an isomorphism on `H_d`. -/
theorem quasiIsoAt_coneTower_cocone_ι {B : Type u} [Category.{v} B] [Abelian B]
    (D : ConeTowerData B) (d n : ℕ) (hn : d + 1 ≤ n) :
    QuasiIsoAt (D.toStabilizingTower.cocone.ι.app n) d :=
  D.toStabilizingTower.quasiIsoAt_cocone_ι d n
    (show d ≤ n by omega) hn (show d - 1 ≤ n by omega)

end ConeTowerData

/-- Constructive roof-truncated cone tower data in an arbitrary abelian category `A`:
at stage `n`, we are given an attaching roof `W_n --s_n--> S_n` (quasi-isomorphism into an
`(n - 1)`-connected complex `S_n`) and `g_n : W_n ⟶ Y_n`. Good-truncating `W_n` to
`K_n = goodTruncGE n W_n` produces `ConeTowerData A` with quasi-isomorphic truncated roofs. -/
structure RoofConeTowerData (A : Type u) [Category.{v} A] [Abelian A] where
  base : ChainComplex A ℕ
  step : (n : ℕ) → (Y : ChainComplex A ℕ) →
    Σ W S : ChainComplex A ℕ,
      Σ s : W ⟶ S,
        PLift (QuasiIso s) × PLift (∀ d < n, S.ExactAt d) × (W ⟶ Y)

/-- Good-truncating every roof of `R` at stage `n` to homological degrees `≥ n` yields a
`ConeTowerData A` whose stage-`n` truncation inclusion `goodTruncGEι n W_n` is a
quasi-isomorphism. -/
def RoofConeTowerData.toConeTowerData {B : Type u} [Category.{v} B] [Abelian B]
    (R : RoofConeTowerData B) : ConeTowerData B where
  base := R.base
  step n Y :=
    let ⟨W, _, _, _, _, g⟩ := R.step n Y
    ⟨goodTruncGE n W,
      ⟨fun _ hd => goodTruncGE_isZero_of_lt n W hd⟩,
      goodTruncGEι n W ≫ g⟩

theorem RoofConeTowerData.quasiIso_goodTruncGEι {B : Type u} [Category.{v} B] [Abelian B]
    (R : RoofConeTowerData B) (n : ℕ) :
    let Y := R.toConeTowerData.stage n
    let ⟨W, _, s, _, _, _⟩ := R.step n Y
    QuasiIso (goodTruncGEι n W) ∧ QuasiIso (goodTruncGEι n W ≫ s) := by
  dsimp only
  have : QuasiIso (R.step n (R.toConeTowerData.stage n)).2.2.1 :=
    (R.step n (R.toConeTowerData.stage n)).2.2.2.1.down
  exact goodTruncGE_roof_quasiIso n (R.step n (R.toConeTowerData.stage n)).2.2.1
    (R.step n (R.toConeTowerData.stage n)).2.2.2.2.1.down

end ConeTowerBuilder

/-! ### 6A. Signed-tail mapping cone of any connective complex (`#4077#issuecomment-8044289576`) -/

section SignedTailCone

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]

/-- The nonnegative signed tail complex `K` of a chain complex `C : ChainComplex A ℕ`:
`K_n = C_{n + 1}`, with negated differential `d^K_{n+1, n} = -d^C_{n+2, n+1}`. -/
abbrev signedTail (C : ChainComplex A ℕ) : ChainComplex A ℕ where
  X n := C.X (n + 1)
  d i j := -C.d (i + 1) (j + 1)
  shape i j h := by
    have h' : ¬ (ComplexShape.down ℕ).Rel (i + 1) (j + 1) := by
      change ¬ (j + 1 + 1 = i + 1); intro heq; exact h (Nat.succ.inj heq)
    rw [C.shape _ _ h', neg_zero]
  d_comp_d' i j k _ _ := by
    rw [neg_comp, comp_neg, neg_neg, C.d_comp_d]

/-- The degree-zero stalk complex `C_0[0]`. -/
abbrev degreeZeroStalk (C : ChainComplex A ℕ) : ChainComplex A ℕ :=
  (HomologicalComplex.single A (ComplexShape.down ℕ) 0).obj (C.X 0)

/-- The canonical chain map `i : signedTail C ⟶ C_0[0]`, given by `d^C_1 : C_1 ⟶ C_0` in
degree `0` and `0` in positive degrees. -/
def signedTailAttaching (C : ChainComplex A ℕ) : signedTail C ⟶ degreeZeroStalk C :=
  HomologicalComplex.mkHomToSingle (C.d 1 0) (fun i hi => by
    have hi' : i = 1 := hi.symm
    subst hi'
    change (-C.d 2 1) ≫ C.d 1 0 = 0
    rw [neg_comp, C.d_comp_d, neg_zero])

/-- The canonical chain map `q : C_0[0] ⟶ C`, identity in degree `0`. -/
def degreeZeroStalkInclusion (C : ChainComplex A ℕ) : degreeZeroStalk C ⟶ C :=
  HomologicalComplex.mkHomFromSingle (𝟙 (C.X 0)) (fun i hi => by
    change i + 1 = 0 at hi
    omega)

/-- **Signed-tail mapping-cone identification** (`@Yonoha` `#4077#issuecomment-8044289576`):
for every nonnegative chain complex `C`, the literal mapping cone
`homotopyCofiber (signedTailAttaching C)` is canonically isomorphic to `C`. -/
def homotopyCofiberSignedTailIso (C : ChainComplex A ℕ) :
    homotopyCofiber (signedTailAttaching C) ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      match n with
      | 0 =>
        homotopyCofiber.XIso (signedTailAttaching C) 0 (by decide) ≪≫
          HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (C.X 0)
      | m + 1 =>
        let hz : IsZero ((degreeZeroStalk C).X (m + 1)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.X 0) (m + 1)
            (Nat.succ_ne_zero m)
        homotopyCofiber.XIsoBiprod (signedTailAttaching C) (m + 1) m rfl ≪≫
          { hom := biprod.fst (X := (signedTail C).X m) (Y := (degreeZeroStalk C).X (m + 1))
            inv := biprod.inl (X := (signedTail C).X m) (Y := (degreeZeroStalk C).X (m + 1))
            hom_inv_id := by
              apply biprod.hom_ext'
              · change biprod.inl ≫ biprod.fst ≫ biprod.inl =
                  biprod.inl ≫ 𝟙 ((signedTail C).X m ⊞ (degreeZeroStalk C).X (m + 1))
                rw [← Category.assoc, biprod.inl_fst, Category.id_comp, Category.comp_id]
              · exact hz.eq_of_src _ _
            inv_hom_id := biprod.inl_fst })
    (fun i j hij => by
      change j + 1 = i at hij
      subst hij
      let hrel (k : ℕ) : (ComplexShape.down ℕ).Rel (k + 1) k := rfl
      have hL : ∀ k : ℕ, homotopyCofiber.inlX (signedTailAttaching C) k (k + 1) (hrel k) ≫
          (homotopyCofiber.XIsoBiprod (signedTailAttaching C) (k + 1) k (hrel k)).hom ≫ biprod.fst =
          𝟙 (C.X (k + 1)) := fun k => by
        exact (homotopyCofiber.inlX_XIsoBiprod_hom_assoc (signedTailAttaching C) k (k + 1) (hrel k)
          biprod.fst).trans biprod.inl_fst
      cases j with
      | zero =>
        apply homotopyCofiber.ext_from_X (signedTailAttaching C) 0 1 (hrel 0)
        · rw [homotopyCofiber_d, homotopyCofiber.inlX_d'_assoc (signedTailAttaching C) 1 0 (hrel 0) (by decide)]
          dsimp only [homotopyCofiber.inrX, Iso.trans_hom]
          rw [dite_eq_right (show ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) by decide),
            Iso.inv_hom_id_assoc]
          have hL0 : homotopyCofiber.inlX (signedTailAttaching C) 0 1 (hrel 0) ≫
              ((homotopyCofiber.XIsoBiprod (signedTailAttaching C) 1 0 (hrel 0)).hom ≫ biprod.fst) ≫
              C.d 1 0 = C.d 1 0 := by
            rw [← Category.assoc, hL 0, Category.id_comp]
          refine hL0.trans ?_
          rw [signedTailAttaching, HomologicalComplex.mkHomToSingle_f, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
        · have hz : IsZero ((degreeZeroStalk C).X 1) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.X 0) 1
              (Nat.succ_ne_zero 0)
          exact hz.eq_of_src _ _
      | succ m =>
        apply homotopyCofiber.ext_from_X (signedTailAttaching C) (m + 1) (m + 2) (hrel (m + 1))
        · have hz : IsZero ((degreeZeroStalk C).X (m + 1)) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.X 0) (m + 1)
              (Nat.succ_ne_zero m)
          have hinr : (signedTailAttaching C).f (m + 1) = 0 := hz.eq_of_tgt _ _
          rw [homotopyCofiber_d,
            homotopyCofiber.inlX_d_assoc (signedTailAttaching C) (m + 2) (m + 1) m (hrel (m + 1)) (hrel m),
            hinr, zero_comp, add_zero, neg_comp]
          dsimp only [Iso.trans_hom]
          have hLHS : homotopyCofiber.inlX (signedTailAttaching C) (m + 1) (m + 2) (hrel (m + 1)) ≫
              ((homotopyCofiber.XIsoBiprod (signedTailAttaching C) (m + 2) (m + 1) (hrel (m + 1))).hom ≫
                biprod.fst) ≫ C.d (m + 2) (m + 1) = C.d (m + 2) (m + 1) := by
            rw [← Category.assoc, hL (m + 1), Category.id_comp]
          have hRHS : -((signedTail C).d (m + 1) m ≫
              homotopyCofiber.inlX (signedTailAttaching C) m (m + 1) (hrel m)) ≫
              (homotopyCofiber.XIsoBiprod (signedTailAttaching C) (m + 1) m (hrel m)).hom ≫ biprod.fst =
              C.d (m + 2) (m + 1) := by
            rw [neg_comp, neg_comp, neg_neg, Category.assoc, hL m, Category.comp_id]
          exact hLHS.trans hRHS.symm
        · have hz : IsZero ((degreeZeroStalk C).X (m + 2)) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.X 0) (m + 2)
              (Nat.succ_ne_zero (m + 1))
          exact hz.eq_of_src _ _)

/-- Under `homotopyCofiberSignedTailIso C`, the cone inclusion `homotopyCofiber.inr` is
literally the degree-zero stalk inclusion `degreeZeroStalkInclusion C : C_0[0] ⟶ C`. -/
theorem homotopyCofiberSignedTailIso_inr (C : ChainComplex A ℕ) :
    homotopyCofiber.inr (signedTailAttaching C) ≫ (homotopyCofiberSignedTailIso C).hom =
      degreeZeroStalkInclusion C := by
  apply HomologicalComplex.from_single_hom_ext
  change homotopyCofiber.inrX (signedTailAttaching C) 0 ≫
      ((homotopyCofiber.XIso (signedTailAttaching C) 0 (by decide)).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (C.X 0)).hom) =
    (degreeZeroStalkInclusion C).f 0
  dsimp only [homotopyCofiber.inrX]
  rw [dite_eq_right (show ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) by decide),
    Iso.inv_hom_id_assoc, degreeZeroStalkInclusion, HomologicalComplex.mkHomFromSingle_f,
    Category.comp_id]

section HeartRetraction

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- If `C : ChainComplex B ℕ` is a homology retract of any degree-zero stalk `M[0]`, then all
positive homology groups `H_{n + 1}(C)` vanish. -/
theorem isZero_homology_succ_of_retract_degreeZeroStalk (C : ChainComplex B ℕ) (M : B)
    (hRet : ∀ n : ℕ, Retract (C.homology (n + 1))
      (((HomologicalComplex.single B (ComplexShape.down ℕ) 0).obj M).homology (n + 1))) (n : ℕ) :
    IsZero (C.homology (n + 1)) := by
  have hz : IsZero (((HomologicalComplex.single B (ComplexShape.down ℕ) 0).obj M).homology (n + 1)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).1
      (ShortComplex.exact_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 M (n + 1)
          (Nat.succ_ne_zero n)))
  rw [IsZero.iff_id_eq_zero]
  rw [← (hRet n).retract, hz.eq_of_tgt (hRet n).i 0, zero_comp]

/-- Canonical chain augmentation `C ⟶ H_0(C)[0]` sending degree `0` via the canonical quotient
`C.X 0 ↠ C.opcycles 0 ≅ C.homology 0`. -/
def degreeZeroHomologyAugmentation (C : ChainComplex B ℕ) :
    C ⟶ (HomologicalComplex.single B (ComplexShape.down ℕ) 0).obj (C.homology 0) :=
  HomologicalComplex.mkHomToSingle
    (C.pOpcycles 0 ≫
      (C.isoHomologyι 0 ((ComplexShape.down ℕ).next 0) rfl
        (C.shape 0 _ (by decide))).inv)
    (fun i hi => by
      have hi' : i = 1 := hi.symm
      subst hi'
      rw [← Category.assoc, C.d_pOpcycles 1 0, zero_comp])

/-- `degreeZeroHomologyAugmentation C : C ⟶ H_0(C)[0]` is ALWAYS a quasi-isomorphism in
degree `0`. -/
theorem quasiIsoAt_degreeZeroHomologyAugmentation_zero (C : ChainComplex B ℕ) :
    QuasiIsoAt (degreeZeroHomologyAugmentation C) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let eC : C.homology 0 ≅ C.opcycles 0 :=
    C.isoHomologyι 0 ((ComplexShape.down ℕ).next 0) rfl (C.shape 0 _ (by decide))
  let S := (HomologicalComplex.single B (ComplexShape.down ℕ) 0).obj (C.homology 0)
  let eS : S.homology 0 ≅ S.opcycles 0 :=
    S.isoHomologyι 0 ((ComplexShape.down ℕ).next 0) rfl (S.shape 0 _ (by decide))
  let eSp : S.X 0 ≅ S.opcycles 0 :=
    S.pOpcyclesIso ((ComplexShape.down ℕ).prev 0) 0 rfl (by
      have hp : (ComplexShape.down ℕ).prev 0 = 1 := (ComplexShape.down ℕ).prev_eq' rfl
      rw [hp]
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.homology 0) 1
        (Nat.succ_ne_zero 0)).eq_of_src _ _)
  have hcomm : HomologicalComplex.homologyMap (degreeZeroHomologyAugmentation C) 0 ≫ eS.hom =
      eC.hom ≫ HomologicalComplex.opcyclesMap (degreeZeroHomologyAugmentation C) 0 :=
    HomologicalComplex.homologyι_naturality (degreeZeroHomologyAugmentation C) 0
  have hop : HomologicalComplex.opcyclesMap (degreeZeroHomologyAugmentation C) 0 =
      eC.inv ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (C.homology 0)).inv ≫
        eSp.hom := by
    apply (cancel_epi (C.pOpcycles 0)).1
    rw [HomologicalComplex.p_opcyclesMap]
    change (degreeZeroHomologyAugmentation C).f 0 ≫ S.pOpcycles 0 =
      C.pOpcycles 0 ≫ eC.inv ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (C.homology 0)).inv ≫ S.pOpcycles 0
    rw [← Category.assoc (C.pOpcycles 0), ← Category.assoc _ _ (S.pOpcycles 0)]
    refine congrArg (· ≫ S.pOpcycles 0) ?_
    rw [← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (C.homology 0)).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp only [degreeZeroHomologyAugmentation]
    rw [HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hiso : IsIso (HomologicalComplex.homologyMap (degreeZeroHomologyAugmentation C) 0 ≫ eS.hom) := by
    rw [hcomm, hop, Iso.hom_inv_id_assoc]
    infer_instance
  exact (IsIso.of_isIso_comp_right _ eS.hom)

/-- The canonical augmentation `C ⟶ H_0(C)[0]` is a quasi-isomorphism if and only if all
positive homology groups `H_{n + 1}(C)` vanish. -/
theorem quasiIso_degreeZeroHomologyAugmentation_iff (C : ChainComplex B ℕ) :
    QuasiIso (degreeZeroHomologyAugmentation C) ↔ ∀ n : ℕ, IsZero (C.homology (n + 1)) := by
  rw [quasiIso_iff]
  constructor
  · intro h n
    have := h (n + 1)
    have hz : IsZero (((HomologicalComplex.single B (ComplexShape.down ℕ) 0).obj
        (C.homology 0)).homology (n + 1)) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).1
        (ShortComplex.exact_of_isZero_X₂ _
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.homology 0) (n + 1)
            (Nat.succ_ne_zero n)))
    exact hz.of_iso (asIso (HomologicalComplex.homologyMap (degreeZeroHomologyAugmentation C) (n + 1)))
  · intro h d
    cases d with
    | zero => exact quasiIsoAt_degreeZeroHomologyAugmentation_zero C
    | succ n =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hz1 : IsZero (C.homology (n + 1)) := h n
      have hz2 : IsZero (((HomologicalComplex.single B (ComplexShape.down ℕ) 0).obj
          (C.homology 0)).homology (n + 1)) :=
        (HomologicalComplex.exactAt_iff_isZero_homology _ (n + 1)).1
          (ShortComplex.exact_of_isZero_X₂ _
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (C.homology 0) (n + 1)
              (Nat.succ_ne_zero n)))
      exact ⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩

end HeartRetraction

end SignedTailCone

/-! ### 6B. Bisimplicial abelian diagonal right adjoint and forgetful comparison -/

section BisimplicialAbelianDiagonal

set_option backward.isDefEq.respectTransparency false

/-- Simplicial diagrams of simplicial abelian groups (bisimplicial abelian groups). -/
abbrev AbBisimplicial := SimplexCategoryᵒᵖ ⥤ SimplicialObject AddCommGrpCat.{u}

/-- Forgetful functor from simplicial abelian groups to simplicial sets. -/
abbrev forgetSimplicialAb : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
  (SimplicialObject.whiskering AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})

/-- Forgetful functor on bisimplicial abelian groups to bisimplicial sets. -/
abbrev forgetAbBisimplicial : AbBisimplicial.{u} ⥤ BisimplicialDiagonal.Diagram.{u} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj forgetSimplicialAb.{u}

/-- Diagonal of a bisimplicial abelian group. -/
def abDiagonal : AbBisimplicial.{u} ⥤ SimplicialObject AddCommGrpCat.{u} :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft SimplexCategoryᵒᵖ
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) AddCommGrpCat.{u}).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- Forgetful strictly commutes with the bisimplicial diagonal. -/
theorem forget_abDiagonal :
    abDiagonal.{u} ⋙ forgetSimplicialAb.{u} =
      forgetAbBisimplicial.{u} ⋙ BisimplicialDiagonal.diagonal.{u} :=
  rfl

/-- Pointwise abelian group structure on simplicial set maps `K ⟶ forgetSimplicialAb.obj Y`
for any simplicial set `K` and simplicial abelian group `Y`. -/
instance instZeroSSetHom (K : SSet.{u}) (Y : SimplicialObject AddCommGrpCat.{u}) :
    Zero (K ⟶ forgetSimplicialAb.{u}.obj Y) :=
  ⟨{ app := fun d => ↾fun _ => (0 : Y.obj d)
     naturality := fun _ _ α => by
       apply ConcreteCategory.hom_ext; intro _
       exact (map_zero (Y.map α).hom).symm }⟩

instance instAddSSetHom (K : SSet.{u}) (Y : SimplicialObject AddCommGrpCat.{u}) :
    Add (K ⟶ forgetSimplicialAb.{u}.obj Y) :=
  ⟨fun f g =>
    { app := fun d => ↾fun x => (let fx : Y.obj d := f.app d x; let gx : Y.obj d := g.app d x; fx + gx)
      naturality := fun d e α => by
        apply ConcreteCategory.hom_ext; intro x
        let fx : Y.obj d := f.app d x
        let gx : Y.obj d := g.app d x
        let fxe : Y.obj e := f.app e (K.map α x)
        let gxe : Y.obj e := g.app e (K.map α x)
        change fxe + gxe = (Y.map α).hom (fx + gx)
        rw [map_add]
        have hf : fxe = (Y.map α).hom fx := ConcreteCategory.congr_hom (f.naturality α) x
        have hg : gxe = (Y.map α).hom gx := ConcreteCategory.congr_hom (g.naturality α) x
        rw [hf, hg] }⟩

instance instNegSSetHom (K : SSet.{u}) (Y : SimplicialObject AddCommGrpCat.{u}) :
    Neg (K ⟶ forgetSimplicialAb.{u}.obj Y) :=
  ⟨fun f =>
    { app := fun d => ↾fun x => (let fx : Y.obj d := f.app d x; -fx)
      naturality := fun d e α => by
        apply ConcreteCategory.hom_ext; intro x
        let fx : Y.obj d := f.app d x
        let fxe : Y.obj e := f.app e (K.map α x)
        change -fxe = (Y.map α).hom (-fx)
        rw [map_neg]
        have hf : fxe = (Y.map α).hom fx := ConcreteCategory.congr_hom (f.naturality α) x
        rw [hf] }⟩

instance instAddCommGroupSSetHom (K : SSet.{u})
    (Y : SimplicialObject AddCommGrpCat.{u}) :
    AddCommGroup (K ⟶ forgetSimplicialAb.{u}.obj Y) :=
  { add := (· + ·)
    zero := 0
    neg := (- ·)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun f g h => by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      let fx : Y.obj d := f.app d x
      let gx : Y.obj d := g.app d x
      let hx : Y.obj d := h.app d x
      exact add_assoc fx gx hx
    zero_add := fun f => by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      let fx : Y.obj d := f.app d x
      exact zero_add fx
    add_zero := fun f => by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      let fx : Y.obj d := f.app d x
      exact add_zero fx
    neg_add_cancel := fun f => by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      let fx : Y.obj d := f.app d x
      exact neg_add_cancel fx
    add_comm := fun f g => by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      let fx : Y.obj d := f.app d x
      let gx : Y.obj d := g.app d x
      exact add_comm fx gx }

/-- Bundled `AddCommGrpCat.{u}` of simplicial set maps `K ⟶ forgetSimplicialAb.obj Y`. -/
abbrev sSetHomAbGroup (K : SSet.{u}) (Y : SimplicialObject AddCommGrpCat.{u}) :
    AddCommGrpCat.{u} :=
  AddCommGrpCat.of (K ⟶ forgetSimplicialAb.{u}.obj Y)

/-- Type of simplicial maps `Δ[m] ⊗ Δ[n] ⟶ forgetSimplicialAb.obj Y` forming the `(m, n)`-term
of `abCotensorDiagram.obj Y`. -/
abbrev abCotensorHom (Y : SimplicialObject AddCommGrpCat.{u})
    (m n : SimplexCategoryᵒᵖ) : Type u :=
  SSet.stdSimplex.{u}.obj m.unop ⊗ SSet.stdSimplex.{u}.obj n.unop ⟶
    forgetSimplicialAb.{u}.obj Y

/-- The right adjoint `RDiag` of `abDiagonal` on bisimplicial abelian groups (`@Yonoha`
`#4077#issuecomment-8163707747`): in bidegree `(m, n)`, its value is the abelian group of
simplicial set maps `Δ[m] ⊗ Δ[n] ⟶ forgetSimplicialAb.obj Y` with pointwise addition. -/
abbrev abCotensorDiagram : SimplicialObject AddCommGrpCat.{u} ⥤ AbBisimplicial.{u} where
  obj Y :=
    { obj := fun m =>
        { obj := fun n => AddCommGrpCat.of (abCotensorHom Y m n)
          map := fun {n n'} α => AddCommGrpCat.ofHom
            { toFun := fun f =>
                (SSet.stdSimplex.{u}.obj m.unop ◁ SSet.stdSimplex.{u}.map α.unop) ≫ f
              map_zero' := by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl
              map_add' := fun _ _ => by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl }
          map_id := fun n => by
            ext f : 2
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
            change f.app d (a, (SSet.stdSimplex.{u}.map (𝟙 n.unop)).app d b) = f.app d (a, b)
            simp
          map_comp := fun {n₁ n₂ n₃} α β => by
            ext f : 2
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
            change f.app d (a, (SSet.stdSimplex.{u}.map (β.unop ≫ α.unop)).app d b) =
              f.app d (a, (SSet.stdSimplex.{u}.map α.unop).app d
                ((SSet.stdSimplex.{u}.map β.unop).app d b))
            simp [Functor.map_comp] }
      map := fun {m m'} α =>
        { app := fun n => AddCommGrpCat.ofHom
            { toFun := fun f =>
                (SSet.stdSimplex.{u}.map α.unop ▷ SSet.stdSimplex.{u}.obj n.unop) ≫ f
              map_zero' := by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl
              map_add' := fun _ _ => by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl }
          naturality := fun {n n'} β => by
            ext f : 2
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
            rfl }
      map_id := fun m => by
        apply NatTrans.ext; funext n; ext f : 2
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        change f.app d ((SSet.stdSimplex.{u}.map (𝟙 m.unop)).app d a, b) = f.app d (a, b)
        simp
      map_comp := fun {m₁ m₂ m₃} α β => by
        apply NatTrans.ext; funext n; ext f : 2
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        change f.app d ((SSet.stdSimplex.{u}.map (β.unop ≫ α.unop)).app d a, b) =
          f.app d ((SSet.stdSimplex.{u}.map α.unop).app d
            ((SSet.stdSimplex.{u}.map β.unop).app d a), b)
        simp [Functor.map_comp] }
  map {Y Z} g :=
    { app := fun m =>
        { app := fun n => AddCommGrpCat.ofHom
            { toFun := fun f => f ≫ forgetSimplicialAb.{u}.map g
              map_zero' := by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
                exact map_zero (g.app d).hom
              map_add' := fun f₁ f₂ => by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
                let a : Y.obj d := f₁.app d x
                let b : Y.obj d := f₂.app d x
                exact map_add (g.app d).hom a b }
          naturality := fun {n n'} α => by
            ext f : 2
            exact Category.assoc
              (SSet.stdSimplex.{u}.obj m.unop ◁ SSet.stdSimplex.{u}.map α.unop)
              f (forgetSimplicialAb.{u}.map g) }
      naturality := fun {m m'} α => by
        apply NatTrans.ext; funext n; ext f : 2
        exact Category.assoc
          (SSet.stdSimplex.{u}.map α.unop ▷ SSet.stdSimplex.{u}.obj n.unop)
          f (forgetSimplicialAb.{u}.map g) }
  map_id Y := by
    apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; ext f : 2
    change f ≫ forgetSimplicialAb.{u}.map (𝟙 Y) = f
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp g h := by
    apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; ext f : 2
    change f ≫ forgetSimplicialAb.{u}.map (g ≫ h) =
      (f ≫ forgetSimplicialAb.{u}.map g) ≫ forgetSimplicialAb.{u}.map h
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

/-- Strict natural isomorphism identifying `forgetAbBisimplicial.obj (abCotensorDiagram.obj Y)`
with `BisimplicialDiagonal.cotensorDiagram.obj (forgetSimplicialAb.obj Y)`. -/
def forgetAbCotensorDiagramIso (Y : SimplicialObject AddCommGrpCat.{u}) :
    forgetAbBisimplicial.{u}.obj (abCotensorDiagram.{u}.obj Y) ≅
      BisimplicialDiagonal.cotensorDiagram.{u}.obj (forgetSimplicialAb.{u}.obj Y) :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n =>
        (functorSimplicialSetSimplexEquiv
          (SSet.stdSimplex.{u}.obj m.unop) (forgetSimplicialAb.{u}.obj Y) n.unop).symm.toIso)
      (fun {n n'} α => by
        apply ConcreteCategory.hom_ext; intro f
        let f' : abCotensorHom Y m n := f
        apply (functorSimplicialSetSimplexEquiv _ _ n'.unop).injective
        change (functorSimplicialSetSimplexEquiv _ _ n'.unop)
            ((functorSimplicialSetSimplexEquiv _ _ n'.unop).symm
              ((SSet.stdSimplex.{u}.obj m.unop ◁ SSet.stdSimplex.{u}.map α.unop) ≫ f')) =
          functorSimplicialSetSimplexEquiv _ _ n'.unop
            ((functorSimplicialSet (SSet.stdSimplex.{u}.obj m.unop)
              (forgetSimplicialAb.{u}.obj Y)).map α.unop.op
              ((functorSimplicialSetSimplexEquiv _ _ n.unop).symm f'))
        rw [Equiv.apply_symm_apply, functorSimplicialSetSimplexEquiv_naturality,
          Equiv.apply_symm_apply]))
    (fun {m m'} α => by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro f
      let f' : abCotensorHom Y m n := f
      apply (functorSimplicialSetSimplexEquiv _ _ n.unop).injective
      change (functorSimplicialSetSimplexEquiv _ _ n.unop)
          ((functorSimplicialSetSimplexEquiv _ _ n.unop).symm
            ((SSet.stdSimplex.{u}.map α.unop ▷ SSet.stdSimplex.{u}.obj n.unop) ≫ f')) =
        functorSimplicialSetSimplexEquiv _ _ n.unop
          (((MonoidalClosed.pre (SSet.stdSimplex.{u}.map α.unop)).app
            (forgetSimplicialAb.{u}.obj Y)).app n
            ((functorSimplicialSetSimplexEquiv _ _ n.unop).symm f'))
      rw [Equiv.apply_symm_apply]
      change _ = MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
        (((MonoidalClosed.pre (SSet.stdSimplex.{u}.map α.unop)).app _).app n
          ((functorSimplicialSetSimplexEquiv _ _ n.unop).symm f')))
      have hpre : SSet.yonedaEquiv.symm
          (((MonoidalClosed.pre (SSet.stdSimplex.{u}.map α.unop)).app _).app n
            ((functorSimplicialSetSimplexEquiv _ _ n.unop).symm f')) =
          SSet.yonedaEquiv.symm ((functorSimplicialSetSimplexEquiv _ _ n.unop).symm f') ≫
            (MonoidalClosed.pre (SSet.stdSimplex.{u}.map α.unop)).app _ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hpre, MonoidalClosed.uncurry_pre_app]
      exact congrArg (SSet.stdSimplex.{u}.map α.unop ▷ SSet.stdSimplex.{u}.obj n.unop ≫ ·)
        (Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv _ _ n.unop) f').symm)

/-- Restriction of a bisimplex of `F : AbBisimplicial.{u}` in its two simplicial directions. -/
def abRestrict {F : AbBisimplicial.{u}} {m n d : SimplexCategoryᵒᵖ}
    (x : (F.obj m).obj n) (l : m ⟶ d) (r : n ⟶ d) : (abDiagonal.{u}.obj F).obj d :=
  ((Functor.uncurry.obj F).map (l ×ₘ r)).hom x

theorem abRestrict_add {F : AbBisimplicial.{u}} {m n d : SimplexCategoryᵒᵖ}
    (x y : (F.obj m).obj n) (l : m ⟶ d) (r : n ⟶ d) :
    abRestrict (x + y) l r = abRestrict x l r + abRestrict y l r :=
  map_add ((Functor.uncurry.obj F).map (l ×ₘ r)).hom x y

theorem abRestrict_zero {F : AbBisimplicial.{u}} {m n d : SimplexCategoryᵒᵖ}
    (l : m ⟶ d) (r : n ⟶ d) :
    abRestrict (F := F) (0 : (F.obj m).obj n) l r = 0 :=
  map_zero ((Functor.uncurry.obj F).map (l ×ₘ r)).hom

theorem abRestrict_map {F : AbBisimplicial.{u}} {m n d e : SimplexCategoryᵒᵖ}
    (x : (F.obj m).obj n) (l : m ⟶ d) (r : n ⟶ d) (a : d ⟶ e) :
    ((abDiagonal.{u}.obj F).map a).hom (abRestrict x l r) = abRestrict x (l ≫ a) (r ≫ a) := by
  change ((Functor.uncurry.obj F).map (a ×ₘ a)).hom (((Functor.uncurry.obj F).map (l ×ₘ r)).hom x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, prod_comp]
  rfl

/-- Unit-level transposition `abDiagonal F ⟶ Y` to `F ⟶ abCotensorDiagram Y`. -/
def abToCotensor {F : AbBisimplicial.{u}} {Y : SimplicialObject AddCommGrpCat.{u}}
    (f : abDiagonal.{u}.obj F ⟶ Y) : F ⟶ abCotensorDiagram.{u}.obj Y where
  app m :=
    { app := fun n => AddCommGrpCat.ofHom
        { toFun := fun x =>
            ({ app := fun d => ↾fun z =>
                (f.app d).hom (abRestrict x (SSet.stdSimplex.objEquiv z.1).op
                  (SSet.stdSimplex.objEquiv z.2).op)
               naturality := fun d e t => by
                apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
                have hnat := ConcreteCategory.congr_hom (f.naturality t)
                  (abRestrict x (SSet.stdSimplex.objEquiv α).op (SSet.stdSimplex.objEquiv β).op)
                change (f.app e).hom (abRestrict x
                    (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj m.unop).map t α)).op
                    (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj n.unop).map t β)).op) =
                  (Y.map t).hom ((f.app d).hom (abRestrict x (SSet.stdSimplex.objEquiv α).op
                    (SSet.stdSimplex.objEquiv β).op))
                refine Eq.trans ?_ hnat
                change (f.app e).hom (abRestrict x _ _) =
                  (f.app e).hom (((abDiagonal.{u}.obj F).map t).hom
                    (abRestrict x (SSet.stdSimplex.objEquiv α).op (SSet.stdSimplex.objEquiv β).op))
                rw [abRestrict_map]
                congr 2 } : abCotensorHom Y m n)
          map_zero' := by
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
            change (f.app d).hom (abRestrict (0 : (F.obj m).obj n) _ _) = 0
            rw [abRestrict_zero, map_zero]
          map_add' := fun x y => by
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
            change (f.app d).hom (abRestrict (x + y) _ _) = _
            rw [abRestrict_add, map_add]; rfl }
      naturality := fun {n n'} a => by
        ext x : 2
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
        change (f.app d).hom (abRestrict (((F.obj m).map a).hom x) (SSet.stdSimplex.objEquiv α).op
            (SSet.stdSimplex.objEquiv β).op) =
          (f.app d).hom (abRestrict x (SSet.stdSimplex.objEquiv α).op
            (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map a.unop).app d β)).op)
        congr 1
        have ha : (Functor.uncurry.obj F).map (𝟙 m ×ₘ a) = (F.obj m).map a := by
          change (F.map (𝟙 m)).app n ≫ (F.obj m).map a = _; simp
        rw [← ha]
        change ((Functor.uncurry.obj F).map ((SSet.stdSimplex.objEquiv α).op ×ₘ
            (SSet.stdSimplex.objEquiv β).op)).hom (((Functor.uncurry.obj F).map (𝟙 m ×ₘ a)).hom x) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, prod_comp, Category.id_comp]
        rfl }
  naturality {m m'} a := by
    apply NatTrans.ext; funext n; ext x : 2
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
    change (f.app d).hom (abRestrict (((F.map a).app n).hom x) (SSet.stdSimplex.objEquiv α).op
        (SSet.stdSimplex.objEquiv β).op) =
      (f.app d).hom (abRestrict x
        (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map a.unop).app d α)).op
        (SSet.stdSimplex.objEquiv β).op)
    congr 1
    have ha : (Functor.uncurry.obj F).map (a ×ₘ 𝟙 n) = (F.map a).app n := by
      change (F.map a).app n ≫ (F.obj m').map (𝟙 n) = _; simp
    rw [← ha]
    change ((Functor.uncurry.obj F).map ((SSet.stdSimplex.objEquiv α).op ×ₘ
        (SSet.stdSimplex.objEquiv β).op)).hom (((Functor.uncurry.obj F).map (a ×ₘ 𝟙 n)).hom x) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, prod_comp, Category.id_comp]
    rfl

/-- Counit `abDiagonal (abCotensorDiagram Y) ⟶ Y` evaluating at `(id_d, id_d)`. -/
def abDiagonalCounit (Y : SimplicialObject AddCommGrpCat.{u}) :
    abDiagonal.{u}.obj (abCotensorDiagram.{u}.obj Y) ⟶ Y where
  app d := AddCommGrpCat.ofHom
    { toFun := fun (φ : abCotensorHom Y d d) =>
        (φ.app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop),
          SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)) : Y.obj d)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality {d e} a := by
    ext (φ : abCotensorHom Y d d) : 2
    let p : (SSet.stdSimplex.{u}.obj d.unop ⊗ SSet.stdSimplex.{u}.obj d.unop).obj d :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop), SSet.stdSimplex.objEquiv.symm (𝟙 d.unop))
    have hnat := ConcreteCategory.congr_hom (φ.naturality a) p
    change (φ.app e) ((SSet.stdSimplex.map a.unop).app e (SSet.stdSimplex.objEquiv.symm (𝟙 e.unop)),
        (SSet.stdSimplex.map a.unop).app e (SSet.stdSimplex.objEquiv.symm (𝟙 e.unop))) =
      (Y.map a).hom ((φ.app d) p)
    exact hnat

/-- **Strict bisimplicial abelian diagonal adjunction** (`@Yonoha` `#4077#issuecomment-8163707747`):
`abDiagonal ⊣ abCotensorDiagram` on bisimplicial abelian groups. -/
def abDiagonalAdjunction : abDiagonal.{u} ⊣ abCotensorDiagram.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F Y =>
        { toFun := abToCotensor
          invFun := fun g => abDiagonal.{u}.map g ≫ abDiagonalCounit Y
          left_inv := fun f => by
            apply NatTrans.ext; funext d; ext x : 2
            change (f.app d).hom (abRestrict x
                (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop))).op
                (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop))).op) =
              (f.app d).hom x
            simp only [Equiv.apply_symm_apply, op_id]
            let x' : (Functor.uncurry.obj F).obj (d, d) := x
            change (f.app d).hom (((Functor.uncurry.obj F).map (𝟙 (d, d))).hom x') = (f.app d).hom x'
            rw [CategoryTheory.Functor.map_id]; rfl
          right_inv := fun g => by
            apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; ext x : 2
            change (_ : abCotensorHom Y m n) = (_ : abCotensorHom Y m n)
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
            let a := (SSet.stdSimplex.objEquiv α).op
            let b := (SSet.stdSimplex.objEquiv β).op
            let gx : abCotensorHom Y m n := ((g.app m).app n).hom x
            let gd : abCotensorHom Y d d := ((g.app d).app d).hom (abRestrict x a b)
            change gd.app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop),
                SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)) = gx.app d (α, β)
            have hg : gd = ((Functor.uncurry.obj (abCotensorDiagram.{u}.obj Y)).map (a ×ₘ b)).hom gx :=
              ConcreteCategory.congr_hom ((Functor.uncurry.map g).naturality (a ×ₘ b)) x
            rw [hg]
            change gx.app d
              ((SSet.stdSimplex.map a.unop).app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)),
                (SSet.stdSimplex.map b.unop).app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop))) = _
            congr 1
            exact Prod.ext
              (by
                apply SSet.stdSimplex.objEquiv.injective
                change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop)) ≫
                  SSet.stdSimplex.objEquiv α = SSet.stdSimplex.objEquiv α
                rw [Equiv.apply_symm_apply, Category.id_comp])
              (by
                apply SSet.stdSimplex.objEquiv.injective
                change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 d.unop)) ≫
                  SSet.stdSimplex.objEquiv β = SSet.stdSimplex.objEquiv β
                rw [Equiv.apply_symm_apply, Category.id_comp]) }
      homEquiv_naturality_left_symm := fun {F' F Y} q g => by
        simp [Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {F Y Z} f g => by
        apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; ext x : 2
        change (_ : abCotensorHom Z m n) = (_ : abCotensorHom Z m n)
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
        rfl }

/-- The constant-into-cotensor comparison `const(Y) ⟶ abCotensorDiagram(Y)` sending `y : Y_n`
to the projection `Δ[m] ⊗ Δ[n] ⟶ Δ[n] ⟶ forgetSimplicialAb(Y)`. -/
def abConstToCotensor :
    Functor.const SimplexCategoryᵒᵖ ⟶ abCotensorDiagram.{u} where
  app Y :=
    { app := fun m =>
        { app := fun n => AddCommGrpCat.ofHom
            { toFun := fun (y : Y.obj n) =>
                (CartesianMonoidalCategory.snd (SSet.stdSimplex.{u}.obj m.unop)
                  (SSet.stdSimplex.{u}.obj n.unop) ≫
                  (SSet.yonedaEquiv (X := forgetSimplicialAb.{u}.obj Y)).symm y : abCotensorHom Y m n)
              map_zero' := by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, β⟩
                change (Y.map (SSet.stdSimplex.objEquiv β).op).hom (0 : Y.obj n) = 0
                exact map_zero _
              map_add' := fun y₁ y₂ => by
                apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, β⟩
                change (Y.map (SSet.stdSimplex.objEquiv β).op).hom (y₁ + y₂) = _
                exact map_add _ y₁ y₂ }
          naturality := fun {n n'} α => by
            ext (y : Y.obj n) : 2
            change (_ : abCotensorHom Y m n') = (_ : abCotensorHom Y m n')
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, β⟩
            change (Y.map α ≫ Y.map (SSet.stdSimplex.objEquiv β).op).hom y =
              (Y.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map α.unop).app d β)).op).hom y
            rw [← Y.map_comp]; rfl }
      naturality := fun {m m'} α => by
        apply NatTrans.ext; funext n; ext (y : Y.obj n) : 2
        change (_ : abCotensorHom Y m' n) = (_ : abCotensorHom Y m' n)
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩
        rfl }
  naturality {Y Z} g := by
    apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; ext (y : Y.obj n) : 2
    change (_ : abCotensorHom Z m n) = (_ : abCotensorHom Z m n)
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, β⟩
    change (Z.map (SSet.stdSimplex.objEquiv β).op).hom ((g.app n).hom y) =
      (g.app d).hom ((Y.map (SSet.stdSimplex.objEquiv β).op).hom y)
    exact (ConcreteCategory.congr_hom (g.naturality (SSet.stdSimplex.objEquiv β).op) y).symm

/-- Every simplicial abelian group has a Kan underlying simplicial set (Moore's theorem). -/
instance kanComplex_forgetSimplicialAb (Y : SimplicialObject AddCommGrpCat.{u}) :
    (forgetSimplicialAb.{u}.obj Y).KanComplex := by
  let : ∀ d : SimplexCategoryᵒᵖ, AddGroup ((forgetSimplicialAb.{u}.obj Y).obj d) :=
    fun d => inferInstanceAs (AddGroup (Y.obj d))
  exact SSet.kanComplex_of_map_add fun {d e} h x y => map_add (Y.map h).hom x y

/-- In every outer degree `m`, the constant-into-cotensor map `abConstToCotensor` has a strict
retraction given by evaluating at vertex `0 ∈ Δ[m]`, with a simplicial homotopy contracting
`Δ[m]` to vertex `0`; hence `forgetSimplicialAb.map ((abConstToCotensor.app Y).app m)` is a
simplicial geometric weak equivalence (`@Yonoha` `#4077#issuecomment-8163707747` §3). -/
theorem simplicialGeometricWeakEquivalences_forget_abConstToCotensor
    (Y : SimplicialObject AddCommGrpCat.{u}) (m : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences
      (forgetSimplicialAb.{u}.map ((abConstToCotensor.{u}.app Y).app m)) := by
  let ι : forgetSimplicialAb.{u}.obj Y ⟶
      forgetSimplicialAb.{u}.obj ((abCotensorDiagram.{u}.obj Y).obj m) :=
    forgetSimplicialAb.{u}.map ((abConstToCotensor.{u}.app Y).app m)
  let r : forgetSimplicialAb.{u}.obj ((abCotensorDiagram.{u}.obj Y).obj m) ⟶
      forgetSimplicialAb.{u}.obj Y :=
    { app := fun n => ↾fun (f : abCotensorHom Y m n) =>
        f.app n (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop m.unop 0),
          SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))
      naturality := fun {n n'} α => by
        apply ConcreteCategory.hom_ext; intro (f : abCotensorHom Y m n)
        let p : (SSet.stdSimplex.{u}.obj m.unop ⊗ SSet.stdSimplex.{u}.obj n.unop).obj n :=
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop m.unop 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))
        have hnat := ConcreteCategory.congr_hom (f.naturality α) p
        change f.app n' (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n'.unop m.unop 0),
            (SSet.stdSimplex.map α.unop).app n' (SSet.stdSimplex.objEquiv.symm (𝟙 n'.unop))) =
          (Y.map α).hom (f.app n p)
        exact hnat }
  have hιr : ι ≫ r = 𝟙 _ := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro (y : Y.obj n)
    exact Equiv.apply_symm_apply (SSet.yonedaEquiv (X := forgetSimplicialAb.{u}.obj Y)) y
  let H : forgetSimplicialAb.{u}.obj ((abCotensorDiagram.{u}.obj Y).obj m) ⊗ (Δ[1] : SSet.{u}) ⟶
      forgetSimplicialAb.{u}.obj ((abCotensorDiagram.{u}.obj Y).obj m) :=
    { app := fun n => ↾fun p =>
        let f : abCotensorHom Y m n := p.1
        ({ app := fun d => ↾fun z =>
            f.app d
              (SSet.stdSimplex.objEquiv.symm
                (ConnectiveDerivedProjectiveStalks.contractHom
                  (SSet.stdSimplex.objEquiv z.1)
                  (SSet.stdSimplex.objEquiv z.2 ≫ SSet.stdSimplex.objEquiv p.2)),
                z.2)
           naturality := fun {d e} α => by
            apply ConcreteCategory.hom_ext; intro z
            let x : (SSet.stdSimplex.{u}.obj m.unop ⊗ SSet.stdSimplex.{u}.obj n.unop).obj d :=
              (SSet.stdSimplex.objEquiv.symm
                (ConnectiveDerivedProjectiveStalks.contractHom
                  (SSet.stdSimplex.objEquiv z.1)
                  (SSet.stdSimplex.objEquiv z.2 ≫ SSet.stdSimplex.objEquiv p.2)),
                z.2)
            have hnat := ConcreteCategory.congr_hom (f.naturality α) x
            change f.app e _ = (Y.map α).hom (f.app d x)
            refine Eq.trans ?_ hnat
            congr 1 } : abCotensorHom Y m n)
      naturality := fun {n n'} α => by
        apply ConcreteCategory.hom_ext; rintro ⟨(f : abCotensorHom Y m n), τ⟩
        change (_ : abCotensorHom Y m n') = (_ : abCotensorHom Y m n')
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        change f.app d _ = f.app d _
        congr 1 }
  have hH0 : SSet.ι₀ ≫ H = r ≫ ι := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro (f : abCotensorHom Y m n)
    change (_ : abCotensorHom Y m n) = (_ : abCotensorHom Y m n)
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    let p : (SSet.stdSimplex.{u}.obj m.unop ⊗ SSet.stdSimplex.{u}.obj n.unop).obj n :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop m.unop 0),
        SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))
    have hnat := ConcreteCategory.congr_hom (f.naturality (SSet.stdSimplex.objEquiv b).op) p
    let ψ := (SSet.yonedaEquiv (X := forgetSimplicialAb.{u}.obj Y)).symm (f.app n p)
    have hb : (SSet.stdSimplex.{u}.obj n.unop).map (SSet.stdSimplex.objEquiv b).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)) = b := by
      apply SSet.stdSimplex.objEquiv.injective
      simp [SSet.stdSimplex.map_apply]
    have hψ : ψ.app d b = (Y.map (SSet.stdSimplex.objEquiv b).op).hom (f.app n p) := by
      conv_lhs => rw [← hb]
      refine (ConcreteCategory.congr_hom (ψ.naturality (SSet.stdSimplex.objEquiv b).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))).trans ?_
      exact congrArg (Y.map (SSet.stdSimplex.objEquiv b).op).hom
        (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := forgetSimplicialAb.{u}.obj Y)) (f.app n p))
    change f.app d
      (SSet.stdSimplex.objEquiv.symm
        (ConnectiveDerivedProjectiveStalks.contractHom (SSet.stdSimplex.objEquiv a)
          (SSet.stdSimplex.objEquiv b ≫ SimplexCategory.const n.unop ⦋1⦌ 0)), b) = ψ.app d b
    rw [hψ]
    have hpair :
        ((SSet.stdSimplex.objEquiv.symm
          (ConnectiveDerivedProjectiveStalks.contractHom (SSet.stdSimplex.objEquiv a)
            (SSet.stdSimplex.objEquiv b ≫ SimplexCategory.const n.unop ⦋1⦌ 0)), b) :
          (SSet.stdSimplex.{u}.obj m.unop ⊗ SSet.stdSimplex.{u}.obj n.unop).obj d) =
        ((SSet.stdSimplex.{u}.obj m.unop ⊗ SSet.stdSimplex.{u}.obj n.unop).map
          (SSet.stdSimplex.objEquiv b).op) p := by
      refine Prod.ext ?_ hb.symm
      apply SSet.stdSimplex.objEquiv.injective
      change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm
          (ConnectiveDerivedProjectiveStalks.contractHom (SSet.stdSimplex.objEquiv a)
            (SSet.stdSimplex.objEquiv b ≫ SimplexCategory.const n.unop ⦋1⦌ 0))) =
        SSet.stdSimplex.objEquiv b ≫
          SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.const n.unop m.unop 0))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl
    exact (congrArg (f.app d) hpair).trans hnat
  have hH1 : SSet.ι₁ ≫ H = 𝟙 _ := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro (f : abCotensorHom Y m n)
    change (_ : abCotensorHom Y m n) = (_ : abCotensorHom Y m n)
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    change f.app d
      (SSet.stdSimplex.objEquiv.symm
        (ConnectiveDerivedProjectiveStalks.contractHom (SSet.stdSimplex.objEquiv a)
          (SSet.stdSimplex.objEquiv b ≫ SimplexCategory.const n.unop ⦋1⦌ 1)), b) =
      f.app d (a, b)
    congr 1
    exact Prod.ext (by
      apply SSet.stdSimplex.objEquiv.injective
      simp only [Equiv.apply_symm_apply]
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
      change (if (1 : Fin 2) = 0 then (0 : Fin (m.unop.len + 1)) else
        (SSet.stdSimplex.objEquiv a).toOrderHom j) = (SSet.stdSimplex.objEquiv a).toOrderHom j
      simp) rfl
  refine simplicialGeometricWeakEquivalences_of_homotopyInverse
    ⟨r, ⟨⟨CartesianMonoidalCategory.fst _ _ ≫ (ι ≫ r), ?_, ?_, ?_⟩⟩, ⟨⟨H, hH0, hH1, ?_⟩⟩⟩
  · rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]; rfl
  · rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, hιr]; rfl
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
    exact False.elim x.2
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
    exact False.elim x.2

end BisimplicialAbelianDiagonal

end

end HigherToposTheory.ConnectiveDerivedFatSkeleton
