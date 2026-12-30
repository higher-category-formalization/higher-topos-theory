module

public import HigherToposTheory.Chapter5.ConvergentPostnikovTowerLimits
public import HigherToposTheory.Chapter5.PresentableSmallLimits
public import HigherToposTheory.Chapter5.TruncationReflection
public import HigherToposTheory.Chapter7.InfinityToposLimits
import HigherToposTheory.Chapter5.PostnikovTowers
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import HigherToposTheory.Chapter7.PostnikovTowerExtension
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.FixedShapeLimitCompletion

/-!
# Convergent Postnikov towers and the convergence criterion in presentable ∞-categories

This module completes:

* [HTT Remark 5.5.6.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=517)
  (April 9, 2017, printed p. 499): in any presentable ∞-category `C` with convergent Postnikov
  towers, every Postnikov tower is a limit diagram. Here the reflectivity of each truncation
  subcategory `τ≤n C ⊆ C` (`n : ℕ`) is discharged unconditionally from presentability via
  HTT Proposition 5.5.6.18 (`TruncationReflection.exists_accessibleTruncationReflection`).
* [HTT Proposition 5.5.6.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=517)
  (April 9, 2017, printed p. 499): in any presentable ∞-category `C`, Postnikov towers are
  convergent if and only if for every tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ C`, `F` is a Postnikov tower
  if and only if `F` is a limit diagram whose restriction to `N(ℤ_{≥ 0})^op` is a Postnikov
  pretower (`PostnikovCriterion C`).
* [HTT Lemma 7.2.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=739)
  (April 9, 2017, printed pp. 721–722): in any presentable ∞-category `C`, evaluation at `∞`
  on the ∞-category of Postnikov towers is a trivial Kan fibration. In particular it is a
  categorical equivalence, and every object of `C` extends to a Postnikov tower.

For the `"only if"` direction of Proposition 5.5.6.26, suppose Postnikov towers in `X` converge,
each `τ≤n X` is reflective, and every pretower `N(ℤ_{≥ 0})^op ⟶ X` admits a limit. Then
Remark 5.5.6.25 gives `(1) ⇒ (2)`. For `(2) ⇒ (1)`, let `F` be a limit tower whose underlying
pretower `G` is a Postnikov pretower. Essential surjectivity of the equivalence
`φ : Post⁺(X) ⟶ Post(X)` yields a Postnikov tower `F'` whose underlying pretower is isomorphic to
`G` in `Fun(N(ℤ_{≥ 0})^op, X)`. By Remark 5.5.6.25, `F'` is also a limit tower. Because the
restriction from limit cones over `N(ℤ_{≥ 0})^op` to pretowers is a trivial Kan fibration
(`exists_fixedShapeLimitCompletion`), hence an equivalence of homotopy categories, the isomorphism
of underlying pretowers lifts to an isomorphism `F' ≅ F` in `Fun(N(ℤ_{≥ 0}^∞)^op, X)`, so `F` is
a Postnikov tower by isomorphism invariance (`PostnikovTowers.isPostnikovTower_iff_of_iso`).

## Main results

* `IsPresentableQuasicategory.isReflectiveSubcategory_truncated`: for any presentable ∞-category
  `C` and `k ≥ -2`, `τ≤k C ⊆ C` is reflective (from HTT Proposition 5.5.6.18).
* `IsPresentableQuasicategory.trivialKanFibrations_postnikovEvalTop`,
  `IsPresentableQuasicategory.isCategoricalEquivalence_postnikovEvalTop`, and
  `IsPresentableQuasicategory.exists_postnikovTower_of_vertex`: full unconditional HTT Lemma
  7.2.1.11 for presentable ∞-categories.
* `IsPresentableQuasicategory.isLimitDiagram_of_hasConvergentPostnikovTowers` and
  `IsPresentableQuasicategory.isLimitTower_of_hasConvergentPostnikovTowers`: full unconditional
  HTT Remark 5.5.6.25 for presentable ∞-categories.
* `PostnikovTowers.small_pretowerIndex` and
  `IsPresentableQuasicategory.exists_isLimitDiagram_pretower`: every pretower in a presentable
  ∞-category admits a limit (from HTT Corollary 5.5.2.4).
* `PostnikovTowers.HasConvergentPostnikovTowers.postnikovCriterion` and
  `PostnikovTowers.hasConvergentPostnikovTowers_iff_postnikovCriterion`: the `"only if"` direction
  and full equivalence of HTT Proposition 5.5.6.26 under reflectivity of truncations and existence
  of pretower limits.
* `IsPresentableQuasicategory.postnikovCriterion_of_hasConvergentPostnikovTowers`,
  `IsPresentableQuasicategory.hasConvergentPostnikovTowers_of_postnikovCriterion`, and
  `IsPresentableQuasicategory.hasConvergentPostnikovTowers_iff_postnikovCriterion`: full
  unconditional HTT Proposition 5.5.6.26 for presentable ∞-categories.
* `IsInfinityTopos.postnikovCriterion_of_hasConvergentPostnikovTowers` and
  `IsInfinityTopos.hasConvergentPostnikovTowers_iff_postnikovCriterion`: specialization to
  ∞-topoi.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.PostnikovTowers (pretowerIndex pretowerIndexIncl
  towerRestriction pretowerVertexDiagram IsPostnikovPretower postnikovPretowers
  postnikovTowerForget postnikovTowerForget_ι HasConvergentPostnikovTowers)

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Truncation reflectivity and HTT Remark 5.5.6.25 for presentable ∞-categories -/

/-- For any presentable ∞-category `C` and `k ≥ -2`, the full subcategory `τ≤k C ⊆ C` of
`k`-truncated objects is reflective (HTT Proposition 5.5.6.18). -/
theorem IsPresentableQuasicategory.isReflectiveSubcategory_truncated
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {k : ℤ} (hk : -2 ≤ k) :
    IsReflectiveSubcategory (truncatedObjectProperty k C) := by
  have hInd : IsIndPresentableQuasicategory.{u, w} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC
  obtain ⟨-, L, hL, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hk hInd
  exact ⟨L, hL⟩

/-- **HTT Remark 5.5.6.25** in `IsLimitTower` form, under reflectivity of truncations. -/
theorem PostnikovTowers.isLimitTower_of_hasConvergentPostnikovTowers {X : SSet.{u}}
    [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (hConv : HasConvergentPostnikovTowers X) {F : postnikovIndex.{u} ⟶ X}
    (hF : IsPostnikovTower F) :
    IsLimitTower F := by
  unfold IsLimitTower towerCone
  exact PostnikovTowers.isLimitDiagram_of_hasConvergentPostnikovTowers hTrunc hConv hF

/-- **HTT Remark 5.5.6.25** for any presentable ∞-category `C`: if Postnikov towers in `C` are
convergent, then every Postnikov tower in `C` is a limit diagram. -/
theorem IsPresentableQuasicategory.isLimitDiagram_of_hasConvergentPostnikovTowers
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hConv : HasConvergentPostnikovTowers C)
    {F : PostnikovTowers.Tower C} (hF : IsPostnikovTower F) :
    IsLimitDiagram (towerConeChart.{max (u + 1) w} ≫ F) :=
  PostnikovTowers.isLimitDiagram_of_hasConvergentPostnikovTowers
    (fun n ↦ hC.isReflectiveSubcategory_truncated (by omega)) hConv hF

/-- **HTT Remark 5.5.6.25** for any presentable ∞-category `C`, stated via `IsLimitTower`. -/
theorem IsPresentableQuasicategory.isLimitTower_of_hasConvergentPostnikovTowers
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hConv : HasConvergentPostnikovTowers C)
    {F : postnikovIndex.{max (u + 1) w} ⟶ C} (hF : IsPostnikovTower F) :
    IsLimitTower F := by
  unfold IsLimitTower towerCone
  exact hC.isLimitDiagram_of_hasConvergentPostnikovTowers hConv hF

/-! ### Unconditional HTT Lemma 7.2.1.11 for presentable ∞-categories -/

/-- **HTT Lemma 7.2.1.11** for any presentable ∞-category `C`: evaluation at `∞` on the
∞-category of Postnikov towers is a trivial Kan fibration of simplicial sets. -/
theorem IsPresentableQuasicategory.trivialKanFibrations_postnikovEvalTop
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    trivialKanFibrations (postnikovEvalTop C) :=
  HigherToposTheory.trivialKanFibrations_postnikovEvalTop
    (fun n => hC.isReflectiveSubcategory_truncated (by omega))

/-- **HTT Lemma 7.2.1.11** for any presentable ∞-category `C`: evaluation at `∞` on the
∞-category of Postnikov towers is a categorical equivalence. -/
theorem IsPresentableQuasicategory.isCategoricalEquivalence_postnikovEvalTop
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    SSet.categoricalEquivalences (postnikovEvalTop C) :=
  HigherToposTheory.isCategoricalEquivalence_postnikovEvalTop
    (fun n => hC.isReflectiveSubcategory_truncated (by omega))

/-- **HTT Lemma 7.2.1.11 ("In particular")** for any presentable ∞-category `C`: every object
`x` of `C` extends to a Postnikov tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ C` with `F(∞) = x`. -/
theorem IsPresentableQuasicategory.exists_postnikovTower_of_vertex
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) (x : C _⦋0⦌) :
    ∃ F : postnikovIndex.{max (u + 1) w} ⟶ C,
      IsPostnikovTower F ∧ F.app (op ⦋0⦌) postnikovTopVertex.{max (u + 1) w} = x :=
  HigherToposTheory.exists_postnikovTower_of_vertex
    (fun n => hC.isReflectiveSubcategory_truncated (by omega)) x

/-! ### Pretower limits in presentable ∞-categories -/

/-- Every pretower in a presentable ∞-category has a limit (from HTT Corollary 5.5.2.4). -/
theorem IsPresentableQuasicategory.exists_isLimitDiagram_pretower
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (G : pretowerIndex.{max (u + 1) w} ⟶ C) :
    ∃ c : simplicialLeftCone pretowerIndex.{max (u + 1) w} ⟶ C,
      simplicialLeftConeDiagram.app pretowerIndex.{max (u + 1) w} ≫ c = G ∧ IsLimitDiagram c :=
  let : FunctorToTypes.Small.{u} pretowerIndex.{max (u + 1) w} :=
    PostnikovTowers.small_pretowerIndex.{u, max (u + 1) w}
  hC.exists_limitDiagram G

/-! ### Helper identifications on functor vertices -/

private theorem uncurry_functionSpaceVertex' {K C : SSet.{u}} (g : K ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv K C g)) =
      CartesianMonoidalCategory.fst _ _ ≫ g := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g Δ[0]

private theorem towerVertexDiagram_functionSpaceVertexEquiv' {X : SSet.{u}}
    (F : postnikovIndex.{u} ⟶ X) :
    towerVertexDiagram (SSet.functionSpaceVertexEquiv postnikovIndex.{u} X F) = F := by
  unfold towerVertexDiagram
  rw [uncurry_functionSpaceVertex', CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem pretowerVertexDiagram_functionSpaceVertexEquiv' {X : SSet.{u}}
    (G : pretowerIndex.{u} ⟶ X) :
    pretowerVertexDiagram (SSet.functionSpaceVertexEquiv pretowerIndex.{u} X G) = G := by
  unfold pretowerVertexDiagram
  rw [uncurry_functionSpaceVertex', CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-! ### HTT Proposition 5.5.6.26: `"only if"` direction and full equivalence -/

/-- **HTT Proposition 5.5.6.26, `"only if"` direction.** Let `X` be an ∞-category whose truncation
subcategories `τ≤n X` (`n : ℕ`) are reflective and in which every pretower admits a limit. If
Postnikov towers in `X` are convergent, then for every tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X`, `F` is a
Postnikov tower if and only if `F` is a limit diagram whose restriction to `N(ℤ_{≥ 0})^op` is a
Postnikov pretower. -/
theorem PostnikovTowers.HasConvergentPostnikovTowers.postnikovCriterion
    {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (hLim : ∀ G : pretowerIndex.{u} ⟶ X,
      ∃ c : simplicialLeftCone pretowerIndex.{u} ⟶ X,
        simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ c = G ∧ IsLimitDiagram c)
    (hConv : HasConvergentPostnikovTowers X) :
    PostnikovCriterion X := by
  intro F
  constructor
  · intro hF
    exact ⟨PostnikovTowers.isLimitTower_of_hasConvergentPostnikovTowers hTrunc hConv hF,
      PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF⟩
  · rintro ⟨hLimF, hPreF⟩
    let K := pretowerIndex.{u}
    let L := fullSubcategory ((ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj X)
      (limitConeObjects K X)
    let : (postnikovTowers X : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    let : (postnikovPretowers X : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : ((ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj X).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : (L : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    -- Step 1: essential surjectivity of φ : Post⁺(X) ⟶ Post(X) gives a Postnikov tower F'
    -- whose underlying pretower is isomorphic to that of F.
    let vG0 : ((ihom K).obj X) _⦋0⦌ :=
      SSet.functionSpaceVertexEquiv K X (pretowerIndexIncl.{u} ≫ F)
    have hvG0 : PostnikovTowers.postnikovPretowerProperty X (HomotopyCategory.mk vG0) := by
      change IsPostnikovPretower (pretowerVertexDiagram vG0)
      rw [pretowerVertexDiagram_functionSpaceVertexEquiv']
      exact hPreF
    let vG : (postnikovPretowers X : SSet.{u}) _⦋0⦌ :=
      ⟨vG0, (mem_fullSubcategory_obj_zero _ vG0).2 hvG0⟩
    have hEqForget : (mapHomotopyCategory (postnikovTowerForget X)).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hConv).isEquivalence_mapHomotopyCategory
    obtain ⟨x', ⟨e0⟩⟩ := hEqForget.essSurj.mem_essImage (HomotopyCategory.mk vG)
    induction x' using SSet.HomotopyCategory.rec with
    | mk vF' =>
      let F' : postnikovIndex.{u} ⟶ X :=
        (SSet.functionSpaceVertexEquiv postnikovIndex.{u} X).symm vF'.val
      have hvF'_eq : vF'.val = SSet.functionSpaceVertexEquiv postnikovIndex.{u} X F' :=
        ((SSet.functionSpaceVertexEquiv postnikovIndex.{u} X).apply_symm_apply vF'.val).symm
      have hF' : IsPostnikovTower F' := by
        have hmem := (mem_fullSubcategory_obj_zero _ vF'.val).1 vF'.property
        change IsPostnikovTower (towerVertexDiagram vF'.val) at hmem
        rwa [hvF'_eq, towerVertexDiagram_functionSpaceVertexEquiv'] at hmem
      -- Step 2: Remark 5.5.6.25 says F' is also a limit tower.
      have hLimF' : IsLimitTower F' :=
        PostnikovTowers.isLimitTower_of_hasConvergentPostnikovTowers hTrunc hConv hF'
      -- Push e0 into h(Fun(N(ℤ_{≥ 0})^op, X)).
      have hsrc0 : ((postnikovPretowers X).ι.app (op ⦋0⦌)
          ((postnikovTowerForget X).app (op ⦋0⦌) vF')) =
          SSet.functionSpaceVertexEquiv K X (pretowerIndexIncl.{u} ≫ F') := by
        have hcomp := ConcreteCategory.congr_hom
          (congr_app (postnikovTowerForget_ι X) (op ⦋0⦌)) vF'
        change ((postnikovPretowers X).ι.app (op ⦋0⦌)
            ((postnikovTowerForget X).app (op ⦋0⦌) vF')) =
          ((pre pretowerIndexIncl.{u}).app X).app (op ⦋0⦌) vF'.val at hcomp
        rw [hcomp, hvF'_eq]
        exact SSet.functionSpaceVertexEquiv_pre pretowerIndexIncl.{u} F'
      have eBase :
          HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K X (pretowerIndexIncl.{u} ≫ F')) ≅
          HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K X (pretowerIndexIncl.{u} ≫ F)) :=
        eqToIso (by rw [← hsrc0]; rfl) ≪≫
          (mapHomotopyCategory (postnikovPretowers X).ι).mapIso e0
      -- Step 3: limitConeRestriction K X is a trivial Kan fibration, hence an equivalence on h(-).
      obtain ⟨-, -, -, -, -, -, -, hTF, -, -⟩ := exists_fixedShapeLimitCompletion (K := K) (C := X) hLim
      have hCatLim : SSet.categoricalEquivalences (limitConeRestriction K X) :=
        SSet.categoricalEquivalence_of_rlp_monomorphisms (by
          rw [SSet.rlp_monomorphisms]
          exact hTF)
      have hEqLim : (mapHomotopyCategory (limitConeRestriction K X)).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          hCatLim).isEquivalence_mapHomotopyCategory
      let c' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X := towerCone F'
      let c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X := towerCone F
      let w0' := SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X c'
      let w0 := SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X c
      have hw0' : limitConeObjects K X (HomotopyCategory.mk w0') := by
        change IsLimitDiagram ((SSet.functionSpaceVertexEquiv _ X).symm w0')
        dsimp only [w0']
        rw [Equiv.symm_apply_apply]
        exact hLimF'
      have hw0 : limitConeObjects K X (HomotopyCategory.mk w0) := by
        change IsLimitDiagram ((SSet.functionSpaceVertexEquiv _ X).symm w0)
        dsimp only [w0]
        rw [Equiv.symm_apply_apply]
        exact hLimF
      let w' : (L : SSet.{u}) _⦋0⦌ := ⟨w0', (mem_fullSubcategory_obj_zero _ w0').2 hw0'⟩
      let w : (L : SSet.{u}) _⦋0⦌ := ⟨w0, (mem_fullSubcategory_obj_zero _ w0).2 hw0⟩
      have hRestr (T : postnikovIndex.{u} ⟶ X)
          (hT : limitConeObjects K X (HomotopyCategory.mk
            (SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X
              (towerCone T : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)))) :
          (limitConeRestriction K X).app (op ⦋0⦌)
            ⟨SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X
              (towerCone T : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X),
              (mem_fullSubcategory_obj_zero _ _).2 hT⟩ =
            SSet.functionSpaceVertexEquiv K X (pretowerIndexIncl.{u} ≫ T) := by
        change ((pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app X).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X
            (towerCone T : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)) = _
        rw [SSet.functionSpaceVertexEquiv_pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)
          (towerCone T : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)]
        congr 1
        exact simplicialLeftConeDiagram_towerCone T
      have eLimBase :
          (mapHomotopyCategory (limitConeRestriction K X)).obj (HomotopyCategory.mk w') ≅
          (mapHomotopyCategory (limitConeRestriction K X)).obj (HomotopyCategory.mk w) :=
        eqToIso (by
          change HomotopyCategory.mk ((limitConeRestriction K X).app (op ⦋0⦌) w') = _
          rw [hRestr F' hw0']) ≪≫
          eBase ≪≫
          eqToIso (by
            change _ = HomotopyCategory.mk ((limitConeRestriction K X).app (op ⦋0⦌) w)
            rw [hRestr F hw0])
      -- Lift the isomorphism to limit cones via full faithfulness of the equivalence.
      let eCone : HomotopyCategory.mk w' ≅ HomotopyCategory.mk w :=
        (Functor.FullyFaithful.ofFullyFaithful
          (mapHomotopyCategory (limitConeRestriction K X))).preimageIso eLimBase
      -- Step 4: transport along towerLeftConeIso⁻¹ to get F' ≅ F in h(towerCategory X).
      let invMap : postnikovIndex.{u} ⟶ simplicialJoin (Δ[0] : SSet.{u}) K :=
        towerLeftConeIso.{u}.inv
      let back : (L : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X :=
        L.ι ≫ (pre invMap).app X
      have hBack (T : postnikovIndex.{u} ⟶ X)
          (hT : limitConeObjects K X (HomotopyCategory.mk
            (SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X
              (towerCone T : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)))) :
          back.app (op ⦋0⦌) ⟨SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X
              (towerCone T : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X),
              (mem_fullSubcategory_obj_zero _ _).2 hT⟩ =
            SSet.functionSpaceVertexEquiv postnikovIndex.{u} X T := by
        let cT : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X := towerCone T
        change ((pre invMap).app X).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u}) K) X cT) = _
        rw [SSet.functionSpaceVertexEquiv_pre invMap cT]
        congr 1
        change towerLeftConeIso.{u}.inv ≫ towerCone T = T
        unfold towerCone
        exact towerLeftConeIso.{u}.inv_hom_id_assoc T
      have eTower :
          HomotopyCategory.mk (SSet.functionSpaceVertexEquiv postnikovIndex.{u} X F') ≅
          HomotopyCategory.mk (SSet.functionSpaceVertexEquiv postnikovIndex.{u} X F) :=
        eqToIso (by
          change _ = HomotopyCategory.mk (back.app (op ⦋0⦌) w')
          rw [hBack F' hw0']) ≪≫
          (mapHomotopyCategory back).mapIso eCone ≪≫
          eqToIso (by
            change HomotopyCategory.mk (back.app (op ⦋0⦌) w) = _
            rw [hBack F hw0])
      -- Step 5: isomorphism invariance of IsPostnikovTower concludes the proof.
      have hIso := PostnikovTowers.isPostnikovTower_iff_of_iso eTower
      rw [towerVertexDiagram_functionSpaceVertexEquiv',
        towerVertexDiagram_functionSpaceVertexEquiv'] at hIso
      exact hIso.1 hF'

/-- **HTT Proposition 5.5.6.26** under reflectivity of truncations and existence of pretower
limits: Postnikov towers in `X` are convergent if and only if `PostnikovCriterion X` holds. -/
theorem PostnikovTowers.hasConvergentPostnikovTowers_iff_postnikovCriterion
    {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (hLim : ∀ G : pretowerIndex.{u} ⟶ X,
      ∃ c : simplicialLeftCone pretowerIndex.{u} ⟶ X,
        simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ c = G ∧ IsLimitDiagram c) :
    HasConvergentPostnikovTowers X ↔ PostnikovCriterion X :=
  ⟨fun hConv ↦ hConv.postnikovCriterion hTrunc hLim,
    fun hC ↦ hC.hasConvergentPostnikovTowers fun G _ ↦ hLim G⟩

/-! ### Unconditional HTT Proposition 5.5.6.26 for presentable ∞-categories and ∞-topoi -/

/-- **HTT Proposition 5.5.6.26, `"only if"` direction, for any presentable ∞-category `C`.** -/
theorem IsPresentableQuasicategory.postnikovCriterion_of_hasConvergentPostnikovTowers
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hConv : HasConvergentPostnikovTowers C) :
    PostnikovCriterion C :=
  hConv.postnikovCriterion
    (fun n ↦ hC.isReflectiveSubcategory_truncated (by omega))
    hC.exists_isLimitDiagram_pretower

/-- **HTT Proposition 5.5.6.26, `"if"` direction, for any presentable ∞-category `C`.** -/
theorem IsPresentableQuasicategory.hasConvergentPostnikovTowers_of_postnikovCriterion
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hCrit : PostnikovCriterion C) :
    HasConvergentPostnikovTowers C :=
  hCrit.hasConvergentPostnikovTowers fun G _ ↦ hC.exists_isLimitDiagram_pretower G

/-- **HTT Proposition 5.5.6.26** for any presentable ∞-category `C`: Postnikov towers in `C` are
convergent if and only if for every tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ C`, `F` is a Postnikov tower if
and only if `F` is a limit diagram whose restriction to `N(ℤ_{≥ 0})^op` is a Postnikov pretower. -/
theorem IsPresentableQuasicategory.hasConvergentPostnikovTowers_iff_postnikovCriterion
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    HasConvergentPostnikovTowers C ↔ PostnikovCriterion C :=
  ⟨hC.postnikovCriterion_of_hasConvergentPostnikovTowers,
    hC.hasConvergentPostnikovTowers_of_postnikovCriterion⟩

/-- **HTT Proposition 5.5.6.26, `"only if"` direction, for an ∞-topos `X`.** -/
theorem IsInfinityTopos.postnikovCriterion_of_hasConvergentPostnikovTowers
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hConv : letI := hX.connectivityAmbient.quasicategory; HasConvergentPostnikovTowers X) :
    PostnikovCriterion X :=
  letI := hX.connectivityAmbient.quasicategory
  hConv.postnikovCriterion
    (fun n ↦ hX.isReflectiveSubcategory_truncated (by omega))
    hX.exists_isLimitDiagram_pretower

/-- **HTT Proposition 5.5.6.26 for an ∞-topos `X`.** -/
theorem IsInfinityTopos.hasConvergentPostnikovTowers_iff_postnikovCriterion
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (letI := hX.connectivityAmbient.quasicategory; HasConvergentPostnikovTowers X) ↔
      PostnikovCriterion X :=
  ⟨hX.postnikovCriterion_of_hasConvergentPostnikovTowers,
    hX.hasConvergentPostnikovTowers_of_postnikovCriterion⟩

end

end HigherToposTheory
