module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Intersections of original coproduct summands

[HTT Lemma 6.1.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=579).

For distinct indices, map the original coproduct into a pushout of two
copies of its apex over the initial object. Give one summand the first
copy and all other summands the second. Disjointness makes the comparison
corner initial, and strictness transfers initiality to the original corner.
For equal indices, pull the entire coproduct back along the chosen
inclusion. Its other summands are initial, so its chosen summand is an
equivalence. A comparison triangle in the arrow category gives the tests
on the supplied square in both cases.
-/

public section

namespace HigherToposTheory.DisjointCoproductPullback

open CategoryTheory Limits Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

noncomputable section

variable {X : SSet.{u}} {I : Type u}

/-- The actual inclusion of a summand in a discrete right-cone diagram. -/
def summand (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X) (i : I) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q

@[reassoc]
theorem summand_target (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X) (i : I) :
    stdSimplex.δ (0 : Fin 2) ≫ summand q i = simplicialJoinInr (nerve (Discrete I)) Δ[0] ≫ q := by
  rw [summand]
  rw [← Category.assoc]
  have h : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (0 : Fin 2) =
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ from by decide)
  rw [h, ← Category.assoc (simplicialJoinInr _ _),
    simplicialJoinInr_naturality, Category.id_comp]

@[reassoc]
theorem summand_source (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X) (i : I) :
    stdSimplex.δ (1 : Fin 2) ≫ summand q i =
      discreteNerveVertex I i ≫ simplicialJoinInl (nerve (Discrete I)) Δ[0] ≫ q := by
  rw [summand]
  rw [← Category.assoc]
  have h : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (1 : Fin 2) =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ from by decide)
  rw [h, ← Category.assoc (simplicialJoinInl _ _),
    simplicialJoinInl_naturality, Category.assoc]

/-- The vertex at the upper-left corner of the actual square. -/
def upperLeftCorner (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : X _⦋0⦌ :=
  SSet.yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) ≫ σ)

set_option backward.isDefEq.respectTransparency false in
/-- The two Book charts of the cospan cone detect the same pullback square. -/
theorem isPullbackSquare_iff_isLimitDiagram_cospan (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ ↔ IsLimitDiagram (cospanConeProductIso.hom ≫ σ) := by
  rw [IsPullbackSquare, pullbackChart, cospanConeProductIso_braiding, Category.assoc]
  exact (isLimitDiagram_iff_of_iso swapHorn22 (cospanConeProductIso.hom ≫ σ)).symm

/-- Disjointness of coproducts as in the paragraph after HTT Remark 6.1.1.3. -/
@[expose]
def HasDisjointCoproducts (X : SSet.{u}) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
    IsInitial X (upperLeftCorner σ) → IsPushoutSquare σ → IsPullbackSquare σ

/-! ### Discrete cocones and their Cartesian lifts -/

private def sigmaPointConeIso (I : Type u) :
    simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ≅
      simplicialJoin (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso ((discreteNerveIsoCoproduct I).prod (Iso.refl _))

private theorem summand_eq_sigmaPointConeIso (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X)
    (i : I) :
    summand q i = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (Limits.Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ×ₘ 𝟙 _) ≫
      (sigmaPointConeIso I).inv ≫ q := by
  have h : simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (sigmaPointConeIso I).hom =
        simplicialJoinBifunctor.map
          (Limits.Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    change simplicialJoinBifunctor.map _ ≫
      simplicialJoinBifunctor.map ((discreteNerveIsoCoproduct I).hom ×ₘ 𝟙 _) = _
    rw [← CategoryTheory.Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp,
      discreteNerveVertex_comp_hom]
  rw [summand, ← h, Category.assoc (simplicialJoinBifunctor.map _) _ _, Iso.hom_inv_id_assoc]


private theorem exists_cone_of_legs (t : (Δ[0] : SSet.{u}) ⟶ X)
    (f : I → ((Δ[1] : SSet.{u}) ⟶ X))
    (hf : ∀ i, stdSimplex.δ (0 : Fin 2) ≫ f i = t) :
    ∃ q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ X,
      simplicialJoinInr _ _ ≫ q = t ∧ ∀ i, summand q i = f i := by
  let B : I → SSet.{u} := fun _ ↦ Δ[0]
  let R := simplicialJoinUnderRight (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape (Discrete I) R :=
    simplicialJoinUnderRight_preservesColimitsOfShape (Discrete I) (Δ[0] : SSet.{u})
  let hR : IsColimit (R.mapCocone (Cofan.mk (∐ B) (Limits.Sigma.ι B))) :=
    isColimitOfPreserves R (coproductIsCoproduct B)
  let D : Cocone (Discrete.functor B ⋙ R) :=
    { pt := Under.mk t
      ι :=
        { app := fun i ↦ Under.homMk ((simplicialJoinStdIso 0 0).hom ≫ f i.as) (by
            change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
              (simplicialJoinStdIso 0 0).hom ≫ f i.as = t
            rw [← Category.assoc, simplicialJoinStdIso_inr]
            exact (congrArg (fun h ↦ stdSimplex.{u}.map h ≫ f i.as)
              (show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ =
                SimplexCategory.δ (0 : Fin 2) from by decide)).trans (hf i.as))
          naturality := fun ⟨a⟩ ⟨b⟩ g ↦ by
            obtain rfl : a = b := Discrete.eq_of_hom g
            have h : g = 𝟙 _ := Subsingleton.elim _ _
            subst g
            simp } }
  let r : simplicialJoin (∐ B) (Δ[0] : SSet.{u}) ⟶ X := (hR.desc D).right
  let q := (sigmaPointConeIso I).hom ≫ r
  refine ⟨q, ?_, fun i ↦ ?_⟩
  · change simplicialJoinInr _ _ ≫
      (simplicialJoinBifunctor.map ((discreteNerveIsoCoproduct I).hom ×ₘ 𝟙 _)) ≫
      r = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact Under.w (hR.desc D)
  · rw [summand_eq_sigmaPointConeIso]
    dsimp only [q]
    rw [Iso.inv_hom_id_assoc]
    have h : simplicialJoinBifunctor.map (Limits.Sigma.ι B i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        r = (simplicialJoinStdIso 0 0).hom ≫ f i :=
      congrArg Under.Hom.right (hR.fac D ⟨i⟩)
    rw [h, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem summand_comp {Y : SSet.{u}} (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (g : X ⟶ Y) (i : I) : summand (q ≫ g) i = summand q i ≫ g := by
  simp only [summand, Category.assoc]

private theorem cone_ext_of_legs (i₀ : I) (q q' : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (h : ∀ i, summand q i = summand q' i) : q = q' := by
  let t := simplicialJoinInr (nerve (Discrete I)) Δ[0] ≫ q
  have hq' : simplicialJoinInr (nerve (Discrete I)) Δ[0] ≫ q' = t := by
    rw [← summand_target q' i₀, ← h i₀, summand_target]
  let B : I → SSet.{u} := fun _ ↦ Δ[0]
  let R := simplicialJoinUnderRight (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape (Discrete I) R :=
    simplicialJoinUnderRight_preservesColimitsOfShape (Discrete I) (Δ[0] : SSet.{u})
  let hR : IsColimit (R.mapCocone (Cofan.mk (∐ B) (Limits.Sigma.ι B))) :=
    isColimitOfPreserves R (coproductIsCoproduct B)
  have hc (g : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
      (hg : simplicialJoinInr (nerve (Discrete I)) Δ[0] ≫ g = t) :
      simplicialJoinInr (∐ B) Δ[0] ≫ (sigmaPointConeIso I).inv ≫ g = t := by
    change simplicialJoinInr (∐ B) Δ[0] ≫
      simplicialJoinBifunctor.map ((discreteNerveIsoCoproduct I).inv ×ₘ 𝟙 _) ≫ g = t
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact hg
  let m : R.obj (∐ B) ⟶ Under.mk t :=
    Under.homMk ((sigmaPointConeIso I).inv ≫ q) (hc q rfl)
  let m' : R.obj (∐ B) ⟶ Under.mk t :=
    Under.homMk ((sigmaPointConeIso I).inv ≫ q') (hc q' hq')
  have hm : m = m' := by
    apply hR.hom_ext
    rintro ⟨i⟩
    apply Under.UnderMorphism.ext
    change simplicialJoinBifunctor.map (Limits.Sigma.ι B i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (sigmaPointConeIso I).inv ≫ q =
      simplicialJoinBifunctor.map (Limits.Sigma.ι B i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (sigmaPointConeIso I).inv ≫ q'
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    exact (summand_eq_sigmaPointConeIso q i).symm.trans
      ((h i).trans (summand_eq_sigmaPointConeIso q' i))
  apply (cancel_epi (sigmaPointConeIso I).inv).1
  exact congrArg Under.Hom.right hm

private theorem exists_cartesian_coproduct_cone [X.Quasicategory]
    (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) (i₀ : I)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (t : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X)
    (ht : t ≫ arrowEndpoint X 1 = simplicialJoinInr _ _ ≫ q) :
    ∃ α : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ (ihom Δ[1]).obj X,
      IsCartesianTransformation α ∧ α ≫ arrowEndpoint X 1 = q ∧
        simplicialJoinInr _ _ ≫ α = t := by
  let p := arrowEndpoint X 1
  have hLift (i : I) := hp.2 (summand q i) t (ht.trans (summand_target q i).symm)
  choose f hEnd hImage hCart using hLift
  let P := cartesianEdgeSubcomplex p
  have hRange (i : I) : Subcomplex.range (f i) ≤ P :=
    range_le_cartesianEdgeSubcomplex (f i) (fun a ↦ by
      rcases stdSimplex_one_edge_cases a with h | rfl
      · exact hp.isCartesianEdge_comp_of_apply_eq a h _
      · simpa only [Category.id_comp] using hCart i)
  let f' (i : I) : (Δ[1] : SSet.{u}) ⟶ P := Subcomplex.lift (f i) (hRange i)
  let t' := stdSimplex.δ (0 : Fin 2) ≫ f' i₀
  have ht' : t' ≫ P.ι = t := by
    rw [← hEnd i₀]
    exact congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) (Subcomplex.lift_ι (f i₀) (hRange i₀))
  have hEnd' (i : I) : stdSimplex.δ (0 : Fin 2) ≫ f' i = t' := by
    apply (cancel_mono P.ι).1
    rw [ht', Category.assoc, Subcomplex.lift_ι]
    exact hEnd i
  obtain ⟨a, hApex, hLeg⟩ := exists_cone_of_legs t' f' hEnd'
  refine ⟨a ≫ P.ι, ?_, ?_, ?_⟩
  · apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro j
    rw [← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (j ≫ a)
  · apply cone_ext_of_legs i₀
    intro i
    rw [summand_comp, summand_comp, hLeg, Subcomplex.lift_ι]
    exact hImage i
  · rw [← Category.assoc, hApex, ht']

private abbrev squareBase : (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom

private abbrev leftSide : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

/-- The upper horizontal edge of the coproduct test square. -/
abbrev upperSide : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The right vertical edge of the coproduct test square. -/
abbrev rightSide : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

/-- The lower horizontal edge of the coproduct test square. -/
abbrev bottomSide : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

private theorem squareBase_first : horn₂₀.ι₀₁.{u} ≫ squareBase = upperSide := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc]
  unfold squareBase
  rw [Category.assoc (simplicialJoinInl _ _), horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁
  all_goals rfl

private theorem squareBase_second : horn₂₀.ι₀₂.{u} ≫ squareBase = leftSide := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc]
  unfold squareBase
  rw [Category.assoc (simplicialJoinInl _ _), horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁
  all_goals rfl

private theorem exists_duplicate_pushout (hPushouts : AdmitsPushouts X)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      upperSide ≫ σ = e ∧ leftSide ≫ σ = e ∧
        upperLeftCorner σ = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) ∧
          HigherToposTheory.IsPushoutSquare σ := by
  let p := horn₂₀.isPushout.desc e e rfl
  obtain ⟨c, hc, hColimC⟩ := hPushouts p
  let σ := horn20RightConeIsoSquare.inv ≫ c
  have hσ : squareBase ≫ σ = p := by
    dsimp only [σ]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hc
  have hUpper : upperSide ≫ σ = e := by
    rw [← squareBase_first, Category.assoc, hσ]
    exact horn₂₀.isPushout.inl_desc _ _ _
  have hLeft : leftSide ≫ σ = e := by
    rw [← squareBase_second, Category.assoc, hσ]
    exact horn₂₀.isPushout.inr_desc _ _ _
  refine ⟨σ, hUpper, hLeft, ?_, ?_⟩
  · have hL : stdSimplex.δ (1 : Fin 2) ≫ upperSide =
        CartesianMonoidalCategory.lift (stdSimplex.δ (1 : Fin 2))
          (stdSimplex.δ (1 : Fin 2)) := by
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
        stdSimplex.δ_one_eq_const]
    rw [upperLeftCorner, ← hL, Category.assoc, hUpper]
  · change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ σ)
    simpa only [σ, Iso.hom_inv_id_assoc] using hColimC

private theorem squareTriangle_first_zero :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 = leftSide := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem squareTriangle_last_zero :
    stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 = bottomSide := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem squareTriangle_first_one :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 = upperSide := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem squareTriangle_last_one :
    stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 1 = rightSide := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem exists_square_of_commuting_edges [X.Quasicategory]
    {w a b t : X _⦋0⦌} (u₁ : X.Edge w a) (u₂ : X.Edge w b) (f₁ : X.Edge a t)
    (f₂ : X.Edge b t)
    (h : SSet.HomotopyCategory.homMk u₁ ≫ SSet.HomotopyCategory.homMk f₁ =
      SSet.HomotopyCategory.homMk u₂ ≫ SSet.HomotopyCategory.homMk f₂) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      upperSide ≫ σ = SSet.yonedaEquiv.symm u₁.edge ∧
      leftSide ≫ σ = SSet.yonedaEquiv.symm u₂.edge ∧
      rightSide ≫ σ = SSet.yonedaEquiv.symm f₁.edge ∧
      bottomSide ≫ σ = SSet.yonedaEquiv.symm f₂.edge := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk u₁ ≫ SSet.HomotopyCategory.homMk f₁)
  obtain ⟨a₁⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he.symm
  obtain ⟨a₂⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (h.symm.trans he.symm)
  let p₁ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm a₁.simplex
  let p₂ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm a₂.simplex
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ p₂ = stdSimplex.δ (1 : Fin 3) ≫ p₁ := by
    apply SSet.yonedaEquiv.injective
    simpa only [p₂, p₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using
      a₂.d₁.trans a₁.d₁.symm
  let σ := isPushout_squareTriangles.desc p₂ p₁ hDiag
  have hh₀ : squareTriangle 0 ≫ σ = p₂ := isPushout_squareTriangles.inl_desc _ _ _
  have hh₁ : squareTriangle 1 ≫ σ = p₁ := isPushout_squareTriangles.inr_desc _ _ _
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [← squareTriangle_first_one, Category.assoc, hh₁]
    apply SSet.yonedaEquiv.injective
    simpa only [p₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using a₁.d₂
  · rw [← squareTriangle_first_zero, Category.assoc, hh₀]
    apply SSet.yonedaEquiv.injective
    simpa only [p₂, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using a₂.d₂
  · rw [← squareTriangle_last_one, Category.assoc, hh₁]
    apply SSet.yonedaEquiv.injective
    simpa only [p₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using a₁.d₀
  · rw [← squareTriangle_last_zero, Category.assoc, hh₀]
    apply SSet.yonedaEquiv.injective
    simpa only [p₂, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using a₂.d₀

private theorem exists_cocone_comparison [X.Quasicategory]
    (q q' : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (hBase : simplicialJoinInl _ _ ≫ q' = simplicialJoinInl _ _ ≫ q)
    (hq : IsColimitDiagram q) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ (1 : Fin 2) ≫ g = simplicialJoinInr _ _ ≫ q ∧
      stdSimplex.δ (0 : Fin 2) ≫ g = simplicialJoinInr _ _ ≫ q' ∧
      ∀ i : I, ∃ s : (Δ[2] : SSet.{u}) ⟶ X,
        stdSimplex.δ (2 : Fin 3) ≫ s = summand q i ∧
        stdSimplex.δ (0 : Fin 3) ≫ s = g ∧
        stdSimplex.δ (1 : Fin 3) ≫ s = summand q' i := by
  let K := nerve (Discrete I)
  let d := simplicialJoinInl K Δ[0] ≫ q
  let v := (simplicialUndercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let v' := (simplicialUndercategoryVertexEquiv d).symm ⟨q', hBase⟩
  have hv : IsInitial (simplicialUndercategory d) v := by
    change IsInfinityColimit d v
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
    exact hq
  obtain ⟨e₀, he₀, he₁⟩ := IsInitial.exists_hom hv v'
  let e := SSet.yonedaEquiv.symm e₀
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm v := by
    change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀ = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, he₀]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm v' := by
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀ = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, he₁]
  let a := (simplicialUndercategoryHomEquiv d Δ[1] e).val
  let g := simplicialJoinInr K Δ[1] ≫ a
  have hFace (b : Fin 2) (r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hr : simplicialJoinInl K Δ[0] ≫ r = d)
      (hb : stdSimplex.δ b ≫ e = SSet.yonedaEquiv.symm
        ((simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩)) :
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) ≫ a = r := by
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) ≫
      (simplicialUndercategoryHomEquiv d Δ[1] e).val = r
    rw [← simplicialUndercategoryHomEquiv_naturality, hb,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hOld := hFace 1 q rfl hSource
  have hNew := hFace 0 q' hBase hTarget
  have hApex (b : Fin 2) (r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hr : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) ≫ a = r) :
      stdSimplex.δ b ≫ g = simplicialJoinInr K Δ[0] ≫ r := by
    change stdSimplex.δ b ≫ simplicialJoinInr K Δ[1] ≫ a = _
    rw [← hr, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc]
  refine ⟨g, hApex 1 q hOld, hApex 0 q' hNew, fun i ↦ ?_⟩
  let s := (simplicialJoinStdIso 0 1).inv ≫
    simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ a
  have hs (b : Fin 2) (r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hr : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) ≫ a = r) :
      stdSimplex.δ b.succ ≫ s = summand r i := by
    have he : stdSimplex.δ b.succ ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ b)
      have hnat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b) ≫
          (simplicialJoinStdIso 0 1).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ b)) := by
        rw [CategoryTheory.Functor.map_id] at hn
        exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      fin_cases b <;> decide
    have hComm :
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b) ≫
          simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
        simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) := by
      simp only [← CategoryTheory.Functor.map_comp, CategoryTheory.prod_comp,
        Category.id_comp, Category.comp_id]
      exact congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ K ↦
        simplicialJoinBifunctor.map (z ×ₘ stdSimplex.δ b)) (Category.comp_id _).symm
    dsimp only [s]
    rw [← Category.assoc, he, Category.assoc, ← Category.assoc
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b)), hComm,
      Category.assoc, hr]
    rfl
  refine ⟨s, hs 1 q hOld, ?_, hs 0 q' hNew⟩
  have hLast : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    decide
  dsimp only [s]
  rw [← Category.assoc, hLast, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

private abbrev discreteComponentRestrict (p : I → ((Δ[0] : SSet.{u}) ⟶ X)) (i : I) :
    simplicialUndercategory (Limits.Sigma.desc p) ⟶ simplicialUndercategory (p i) :=
  simplicialUndercategoryChange (r := p i) (Limits.Sigma.desc p)
    (Limits.Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i) (𝟙 X)
    (by rw [Category.comp_id, Limits.Sigma.ι_comp_desc])

private theorem restrict_to_noninitial_summand_isTrivialKanFibration
    (p : I → ((Δ[0] : SSet.{u}) ⟶ X)) (i : I)
    (h : ∀ j, j ≠ i → IsInitial X (SSet.yonedaEquiv (p j))) :
    trivialKanFibrations (discreteComponentRestrict p i) := by
  rw [trivialKanFibrations_iff]
  intro n
  refine ⟨fun {a b} sq ↦ ?_⟩
  let E := simplicialUndercategoryCoproductHomEquiv p
  let A := E (boundary n) a
  let t := b ≫ simplicialUndercategoryProjection (p i)
  have hA : (boundary n).ι ≫ t = A.val.1 := by
    change (boundary n).ι ≫ b ≫ simplicialUndercategoryProjection (p i) = A.val.1
    rw [← Category.assoc, ← sq.w, Category.assoc, discreteComponentRestrict,
      simplicialUndercategoryChange_projection, Category.comp_id]
    exact (simplicialUndercategoryCoproductHomEquiv_apply_fst p a).symm
  have hext (j : I) : ∃ g : Δ[n] ⟶ simplicialUndercategory (p j),
      (boundary n).ι ≫ g = A.val.2 j ∧
      g ≫ simplicialUndercategoryProjection (p j) = t := by
    by_cases hj : j = i
    · subst j
      refine ⟨b, ?_, rfl⟩
      rw [simplicialUndercategoryCoproductHomEquiv_apply_snd]
      exact sq.w.symm
    · have hp : trivialKanFibrations (simplicialUndercategoryProjection (p j)) := by
        have hj' : p j = SSet.const (SSet.yonedaEquiv (p j)) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
        rw [hj']
        exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 (h j hj)
      let sq' : CommSq (A.val.2 j) (boundary n).ι (simplicialUndercategoryProjection (p j)) t :=
        ⟨(A.property j).trans hA.symm⟩
      have : HasLiftingProperty (boundary n).ι (simplicialUndercategoryProjection (p j)) :=
        (trivialKanFibrations_iff _).1 hp n
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose g hLeft hRight using hext
  let g' (j : I) : Δ[n] ⟶ simplicialUndercategory (p j) := by
    classical
    by_cases hj : j = i
    · exact hj ▸ b
    · exact g j
  have hLeft' (j : I) : (boundary n).ι ≫ g' j = A.val.2 j := by
    by_cases hj : j = i
    · subst j
      rw [simplicialUndercategoryCoproductHomEquiv_apply_snd]
      simpa only [g', dite_eq_left rfl] using sq.w.symm
    · simpa only [g', dite_eq_right hj] using hLeft j
  have hRight' (j : I) : g' j ≫ simplicialUndercategoryProjection (p j) = t := by
    by_cases hj : j = i
    · subst j
      simp only [g', dite_eq_left rfl, t]
    · simpa only [g', dite_eq_right hj] using hRight j
  let l := (E Δ[n]).symm ⟨(t, g'), hRight'⟩
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply (E (boundary n)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryCoproductHomEquiv_naturality]
    dsimp only [l, E]
    rw [Equiv.apply_symm_apply, Prod.mk.injEq]
    exact ⟨hA, funext hLeft'⟩
  · change l ≫ discreteComponentRestrict p i = b
    rw [← simplicialUndercategoryCoproductHomEquiv_apply_snd]
    dsimp only [l, E]
    rw [Equiv.apply_symm_apply]
    simp only [g', dite_eq_left rfl]

private theorem isEquivalenceEdge_of_singleton_colimit [X.Quasicategory]
    (r : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X) (hr : IsColimitDiagram r) :
    IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫ r) := by
  let f := (simplicialJoinStdIso 0 0).inv ≫ r
  have hcc := (isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge (terminal.from X) r).1
    ((isRelativeColimitDiagram_terminal_iff r).2 hr)
  let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  apply (isEquivalenceEdge_op_iff (f := f)).1
  change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
    (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap f))))
  let F := SSet.opFunctor.map (terminal.from X)
  have hF : Limits.IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    (terminalIsTerminal (C := SSet.{u})).isTerminalObj SSet.opEquivalence.functor
  apply (isCartesianEdge_iff_isIso_homMk_of_isTerminal F hF _).1
  rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
  exact hcc

private theorem summand_isEquivalence_of_other_initial [X.Quasicategory]
    (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) (hq : IsColimitDiagram q) (i : I)
    (hi : ∀ j, j ≠ i → IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand q j))) :
    IsEquivalenceEdge (summand q i) := by
  let K (j : I) : SSet.{u} := Δ[0]
  let p (j : I) := discreteNerveVertex I j ≫ simplicialJoinInl (nerve (Discrete I)) Δ[0] ≫ q
  let r := (sigmaPointConeIso I).inv ≫ q
  let d := Limits.Sigma.desc p
  have hd : simplicialJoinInl (∐ K) Δ[0] ≫ r = d := by
    apply Limits.Sigma.hom_ext
    intro j
    rw [Limits.Sigma.ι_comp_desc]
    have h : Limits.Sigma.ι K j ≫ (discreteNerveIsoCoproduct I).inv = discreteNerveVertex I j := by
      rw [← discreteNerveVertex_comp_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change Limits.Sigma.ι K j ≫ simplicialJoinInl (∐ K) Δ[0] ≫
      simplicialJoinBifunctor.map ((discreteNerveIsoCoproduct I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q = _
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (Limits.Sigma.ι K j), h]
  have hr : IsColimitDiagram r :=
    (isColimitDiagram_iff_of_iso (discreteNerveIsoCoproduct I).symm q).1 hq
  let v := (simplicialUndercategoryVertexEquiv d).symm ⟨r, hd⟩
  have hv : IsInfinityColimit d v := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    exact (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv d) ⟨r, hd⟩).symm ▸ hr
  let j := discreteComponentRestrict p i
  have hj : trivialKanFibrations j :=
    restrict_to_noninitial_summand_isTrivialKanFibration p i (fun k hk ↦ by
      have h := hi k hk
      rwa [summand_source] at h)
  let c := (simplicialUndercategoryVertexEquiv (p i) (j.app (op ⦋0⦌) v)).val
  have hc : IsColimitDiagram c :=
    (isInfinityColimit_iff_isColimitDiagram (p i) _).1
      ((isInitial_iff_of_trivialKanFibrations hj v).1 hv)
  have he : c = simplicialJoinBifunctor.map (Limits.Sigma.ι K i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r := by
    have hv' : SSet.yonedaEquiv.symm v = (simplicialUndercategoryHomEquiv d Δ[0]).symm ⟨r, hd⟩ := by
      dsimp only [v]
      rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply]
    change (simplicialUndercategoryVertexEquiv (p i) (j.app _ v)).val = _
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp, hv']
    dsimp only [j, discreteComponentRestrict]
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id, Equiv.apply_symm_apply]
  rw [summand_eq_sigmaPointConeIso]
  have hleg : (simplicialJoinStdIso 0 0).inv ≫ c = _ :=
    congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) he
  exact hleg ▸ isEquivalenceEdge_of_singleton_colimit c hc

private abbrev cornerPoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2))

private abbrev squareCospan : (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  productSquareCospan

private theorem squareCospan_bottom : horn₂₂.ι₀₂.{u} ≫ squareCospan = bottomSide :=
  productSquareCospan_first

private theorem squareCospan_right : horn₂₂.ι₁₂.{u} ≫ squareCospan = rightSide :=
  productSquareCospan_second

private theorem squareCospan_apex :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
      cospanConeProductIso.hom = cornerPoint := by
  let δ : (Δ[0] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)
  have h : δ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[1] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ from by decide)
  have hj : δ ≫ cospanConeTriangle horn₂₂.ι₀₂ =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) := by
    change δ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₀₂) = _
    rw [← Category.assoc, h, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.id_comp]
  calc
    _ = (δ ≫ cospanConeTriangle horn₂₂.ι₀₂) ≫ cospanConeProductIso.hom :=
      congrArg (· ≫ cospanConeProductIso.hom) hj.symm
    _ = δ ≫ squareTriangle 0 := (Category.assoc _ _ _).trans
      (congrArg (δ ≫ ·) cospanConeProductIso_triangleZero)
    _ = cornerPoint := by
      change (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫ squareTriangle 0 = _
      rw [Category.assoc, squareTriangle_first_zero]
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftSide, cornerPoint, stdSimplex.δ_one_eq_const]


private theorem exists_map_to_pullback {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hBottom : bottomSide ≫ σ = bottomSide ≫ τ) (hRight : rightSide ≫ σ = rightSide ≫ τ)
    (hτ : IsLimitDiagram (cospanConeProductIso.hom ≫ τ)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (1 : Fin 2) ≫ e = cornerPoint ≫ σ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = cornerPoint ≫ τ := by
  let d : (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ X := squareCospan ≫ σ
  have hD : squareCospan ≫ τ = d := by
    apply horn₂₂.isPushout.hom_ext
    · change horn₂₂.ι₀₂ ≫ squareCospan ≫ τ = horn₂₂.ι₀₂ ≫ squareCospan ≫ σ
      rw [← Category.assoc, squareCospan_bottom, ← Category.assoc, squareCospan_bottom, hBottom]
    · change horn₂₂.ι₁₂ ≫ squareCospan ≫ τ = horn₂₂.ι₁₂ ≫ squareCospan ≫ σ
      rw [← Category.assoc, squareCospan_right, ← Category.assoc, squareCospan_right, hRight]
  let s : simplicialJoin Δ[0] (horn 2 (2 : Fin 3)) ⟶ X := cospanConeProductIso.hom ≫ σ
  let t : simplicialJoin Δ[0] (horn 2 (2 : Fin 3)) ⟶ X := cospanConeProductIso.hom ≫ τ
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨s, rfl⟩
  let v' := (simplicialOvercategoryVertexEquiv d).symm ⟨t, (Category.assoc _ _ _).symm.trans hD⟩
  have hv' : IsFinal (simplicialOvercategory d) v' := by
    change IsInfinityLimit d v'
    rw [isInfinityLimit_iff_isLimitDiagram]
    dsimp only [v']
    rw [Equiv.apply_symm_apply]
    exact hτ
  obtain ⟨e, h₁, h₀⟩ := IsFinal.exists_hom hv' v
  have hProj (a : simplicialJoin Δ[0] (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ X)
      (ha : simplicialJoinInr _ _ ≫ a = d) :
      SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv d).symm ⟨a, ha⟩) ≫
        simplicialOvercategoryProjection d = simplicialJoinInl _ _ ≫ a := by
    rw [simplicialOvercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  let m := SSet.yonedaEquiv.symm e ≫ simplicialOvercategoryProjection d
  refine ⟨m, ?_, ?_⟩
  · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e ≫
      simplicialOvercategoryProjection d = _
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₁]
    apply (hProj s rfl).trans
    change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ cospanConeProductIso.hom ≫ σ = _
    rw [← Category.assoc, squareCospan_apex]
  · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e ≫
      simplicialOvercategoryProjection d = _
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₀]
    apply (hProj t _).trans
    change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ cospanConeProductIso.hom ≫ τ = _
    rw [← Category.assoc, squareCospan_apex]

private abbrev apexPoint (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) :=
  simplicialJoinInr (nerve (Discrete I)) Δ[0] ≫ q

private abbrev sourcePoint (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) (i : I) :=
  discreteNerveVertex I i ≫ simplicialJoinInl (nerve (Discrete I)) Δ[0] ≫ q

private def edgeWithEndpoints (f : (Δ[1] : SSet.{u}) ⟶ X) {x y : (Δ[0] : SSet.{u}) ⟶ X}
    (hSource : stdSimplex.δ (1 : Fin 2) ≫ f = x)
    (hTarget : stdSimplex.δ (0 : Fin 2) ≫ f = y) :
    X.Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv y) :=
  SSet.Edge.mk (SSet.yonedaEquiv f)
    ((stdSimplex.yonedaEquiv_δ_comp (i := (1 : Fin 2)) (g := f)).symm.trans
      (congrArg SSet.yonedaEquiv hSource))
    ((stdSimplex.yonedaEquiv_δ_comp (i := (0 : Fin 2)) (g := f)).symm.trans
      (congrArg SSet.yonedaEquiv hTarget))

private theorem edgeWithEndpoints_map (f : (Δ[1] : SSet.{u}) ⟶ X)
    {x y : (Δ[0] : SSet.{u}) ⟶ X} (hx : stdSimplex.δ (1 : Fin 2) ≫ f = x)
    (hy : stdSimplex.δ (0 : Fin 2) ≫ f = y) :
    SSet.yonedaEquiv.symm (edgeWithEndpoints f hx hy).edge = f :=
  SSet.yonedaEquiv.symm_apply_apply f

private abbrev summandEdge (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) (i : I) :
    X.Edge (SSet.yonedaEquiv (sourcePoint q i)) (SSet.yonedaEquiv (apexPoint q)) :=
  edgeWithEndpoints (summand q i) (summand_source q i) (summand_target q i)

private theorem triangle_composition {x y z : X _⦋0⦌}
    (e : X.Edge x y) (f : X.Edge y z) (g : X.Edge x z)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm g.edge) :
    SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk f =
      SSet.HomotopyCategory.homMk g := by
  apply SSet.HomotopyCategory.homMk_comp_homMk
  refine SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_
  · simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv h₂
  · simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv h₀
  · simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv h₁

private theorem base_ext_of_summand_sources
    (q q' : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (h : ∀ i, stdSimplex.δ (1 : Fin 2) ≫ summand q i =
      stdSimplex.δ (1 : Fin 2) ≫ summand q' i) :
    simplicialJoinInl _ _ ≫ q = simplicialJoinInl _ _ ≫ q' := by
  apply (cancel_epi (discreteNerveIsoCoproduct I).inv).1
  apply Limits.Sigma.hom_ext
  intro i
  have he : Limits.Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ (discreteNerveIsoCoproduct I).inv =
      discreteNerveVertex I i := by
    rw [← discreteNerveVertex_comp_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change Limits.Sigma.ι _ i ≫ (discreteNerveIsoCoproduct I).inv ≫
      simplicialJoinInl _ _ ≫ q =
    Limits.Sigma.ι _ i ≫ (discreteNerveIsoCoproduct I).inv ≫ simplicialJoinInl _ _ ≫ q'
  simp only [← Category.assoc (Limits.Sigma.ι _ i), he]
  simpa only [summand_source, Category.assoc] using h i

private theorem exists_retargeted_cone
    (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (t : (Δ[0] : SSet.{u}) ⟶ X)
    (f : ∀ i, X.Edge (SSet.yonedaEquiv (sourcePoint q i)) (SSet.yonedaEquiv t)) :
    ∃ r : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X,
      apexPoint r = t ∧ simplicialJoinInl _ _ ≫ r = simplicialJoinInl _ _ ≫ q ∧
        ∀ i, summand r i = SSet.yonedaEquiv.symm (f i).edge := by
  have ht (i : I) : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (f i).edge = t := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (f i).tgt_eq
  obtain ⟨r, hr, hLeg⟩ := exists_cone_of_legs t (fun i ↦ SSet.yonedaEquiv.symm (f i).edge) ht
  refine ⟨r, hr, base_ext_of_summand_sources r q (fun i ↦ ?_), hLeg⟩
  rw [hLeg, summand_source]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (f i).src_eq

@[reassoc]
private theorem upperSide_source : stdSimplex.δ (1 : Fin 2) ≫ upperSide.{u} = cornerPoint := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [upperSide, cornerPoint, stdSimplex.δ_one_eq_const]

private theorem rightSide_source :
    stdSimplex.δ (1 : Fin 2) ≫ rightSide.{u} = stdSimplex.δ (0 : Fin 2) ≫ upperSide := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [rightSide, upperSide, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]

private theorem bottomSide_source :
    stdSimplex.δ (1 : Fin 2) ≫ bottomSide.{u} = stdSimplex.δ (0 : Fin 2) ≫ leftSide := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [bottomSide, leftSide, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]

private theorem bottomSide_target :
    stdSimplex.δ (0 : Fin 2) ≫ bottomSide.{u} = stdSimplex.δ (0 : Fin 2) ≫ rightSide := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [bottomSide, rightSide, stdSimplex.δ_zero_eq_const]

private theorem edge_representative [X.Quasicategory] {x y : X _⦋0⦌}
    (f : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, SSet.HomotopyCategory.homMk e = f :=
  exists_edge_of_homotopyCategory_hom f

private theorem edge_endpoint (m : (Δ[1] : SSet.{u}) ⟶ X) (b : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ b ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b.rev) := by
  fin_cases b
  · change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-! ### The intersections of distinct and repeated inclusions -/

open SSet.HomotopyCategory (homMk) in
private theorem initial_of_off_diagonal_cone [X.Quasicategory]
    (hInitial : HasInitialObject X) (hPushouts : AdmitsPushouts X)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hDis : HasDisjointCoproducts X) (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (hq : IsColimitDiagram q) {i j : I} (hij : i ≠ j) {w : X _⦋0⦌}
    (u₁ : X.Edge w (SSet.yonedaEquiv (sourcePoint q i)))
    (u₂ : X.Edge w (SSet.yonedaEquiv (sourcePoint q j)))
    (h : homMk u₁ ≫ homMk (summandEdge q i) = homMk u₂ ≫ homMk (summandEdge q j)) :
    IsInitial X w := by
  classical
  obtain ⟨_, hInit⟩ := hInitial
  obtain ⟨a, ha₁, ha₀⟩ := IsInitial.exists_hom hInit (SSet.yonedaEquiv (apexPoint q))
  let e := SSet.yonedaEquiv.symm a
  have hEnd : stdSimplex.δ (0 : Fin 2) ≫ e = apexPoint q := by
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm a = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ha₀, Equiv.symm_apply_apply]
  obtain ⟨τ, hUp, hLeft, hCorner, hPush⟩ := exists_duplicate_pushout hPushouts e
  have hτInit : IsInitial X (upperLeftCorner τ) := by
    rw [hCorner]
    change IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm a))
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ha₁]
    exact hInit
  have hτLim := (isPullbackSquare_iff_isLimitDiagram_cospan τ).1 (hDis τ hτInit hPush)
  let t := stdSimplex.δ (0 : Fin 2) ≫ rightSide ≫ τ
  have hRightSource : stdSimplex.δ (1 : Fin 2) ≫ rightSide ≫ τ = apexPoint q := by
    rw [← Category.assoc, rightSide_source, Category.assoc, hUp, hEnd]
  have hBottomSource : stdSimplex.δ (1 : Fin 2) ≫ bottomSide ≫ τ = apexPoint q := by
    rw [← Category.assoc, bottomSide_source, Category.assoc, hLeft, hEnd]
  have hBottomTarget : stdSimplex.δ (0 : Fin 2) ≫ bottomSide ≫ τ = t := by
    rw [← Category.assoc, bottomSide_target, Category.assoc]
  let b₁ := edgeWithEndpoints (rightSide ≫ τ) hRightSource (rfl : _ = t)
  let b₂ := edgeWithEndpoints (bottomSide ≫ τ) hBottomSource hBottomTarget
  let chooseCopy (k : I) := if k = i then b₁ else b₂
  have hChoose (k : I) := edge_representative
    (homMk (summandEdge q k) ≫ homMk (chooseCopy k))
  choose f hf using hChoose
  obtain ⟨r, hApex, hBase, hLeg⟩ := exists_retargeted_cone q t f
  obtain ⟨g, hgSource, hgTarget, hg⟩ := exists_cocone_comparison q r hBase hq
  let g' := edgeWithEndpoints g hgSource (hgTarget.trans hApex)
  have hComp (k : I) : homMk (summandEdge q k) ≫ homMk g' = homMk (f k) := by
    obtain ⟨s, h₂, h₀, h₁⟩ := hg k
    apply triangle_composition _ _ _ s
    · exact h₂.trans (edgeWithEndpoints_map _ _ _).symm
    · exact h₀.trans (edgeWithEndpoints_map _ _ _).symm
    · exact h₁.trans (hLeg k)
  obtain ⟨a', ha'⟩ := edge_representative
    (homMk u₁ ≫ homMk (summandEdge q i))
  have hComm : homMk a' ≫ homMk b₁ = homMk a' ≫ homMk b₂ := by
    have hAtI := (hf i).symm.trans (hComp i).symm
    have hAtJ := (hf j).symm.trans (hComp j).symm
    simp only [chooseCopy, ite_eq_left rfl] at hAtI
    simp only [chooseCopy, ite_eq_right (Ne.symm hij)] at hAtJ
    calc
      _ = homMk u₁ ≫ homMk (summandEdge q i) ≫ homMk b₁ := by rw [ha', Category.assoc]
      _ = homMk u₁ ≫ homMk (summandEdge q i) ≫ homMk g' := by rw [hAtI]
      _ = homMk u₂ ≫ homMk (summandEdge q j) ≫ homMk g' := by rw [← Category.assoc, h, Category.assoc]
      _ = homMk u₂ ≫ homMk (summandEdge q j) ≫ homMk b₂ := by rw [hAtJ]
      _ = _ := by rw [← Category.assoc, ← h, ha']
  obtain ⟨σ, hTop, hSide, hRight, hBottom⟩ := exists_square_of_commuting_edges a' a' b₁ b₂ hComm
  have hR : rightSide ≫ σ = rightSide ≫ τ := hRight.trans (edgeWithEndpoints_map _ _ _)
  have hB : bottomSide ≫ σ = bottomSide ≫ τ := hBottom.trans (edgeWithEndpoints_map _ _ _)
  obtain ⟨m, hm₁, hm₀⟩ := exists_map_to_pullback hB hR hτLim
  have hmi : IsInitial X (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    change IsInitial X (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev 0)))
    rw [← edge_endpoint m (0 : Fin 2), hm₀]
    exact hτInit
  have hmj := isInitial_of_edge_to_isInitial hUnivInitial m hmi
  change IsInitial X (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev 1))) at hmj
  rw [← edge_endpoint m (1 : Fin 2), hm₁, ← upperSide_source, Category.assoc, hTop,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at hmj
  exact a'.src_eq ▸ hmj

open MonoidalClosed CartesianMonoidalCategory in
private theorem cylinder_horizontal (i : Fin 2) (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ asCylinder F =
      F ≫ arrowEndpoint X i := by
  rw [asCylinder, ← Category.assoc]
  have hb : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ Δ[1] Δ[1]).hom = leftCylinderEndpoint i Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [hb, ← curry_arrowEndpoint, curry_uncurry]

open MonoidalClosed CartesianMonoidalCategory in
private theorem cylinder_vertical (i : Fin 2) (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ asCylinder F =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F)) := by
  let v := stdSimplex.δ i.rev ≫ F
  let f := arrowVertexEquiv X (SSet.yonedaEquiv v)
  have hv : v = SSet.const ((arrowVertexEquiv X).symm f) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
  have he : columnParameter.{u} ≫ (stdSimplex.δ i.rev ▷ (Δ[1] : SSet.{u})) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) := by
    change lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (stdSimplex.δ i.rev ▷ _) = _
    apply CartesianMonoidalCategory.hom_ext
    · fin_cases i <;>
        simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp
  rw [← he, Category.assoc, ← asCylinder_natural]
  change columnParameter ≫ asCylinder v = f
  rw [hv, asCylinder, uncurry_arrowVertexEquiv_symm]
  have hP : columnParameter.{u} ≫ (β_ (Δ[0] : SSet.{u}) Δ[1]).hom ≫
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) = 𝟙 (Δ[1] : SSet.{u}) := by
    simp [columnParameter]
  simp only [← Category.assoc, hP, Category.id_comp]

@[reassoc]
private theorem leftSide_source : stdSimplex.δ (1 : Fin 2) ≫ leftSide.{u} = cornerPoint := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftSide, cornerPoint, stdSimplex.δ_one_eq_const]

@[reassoc]
private theorem diagonal_source : stdSimplex.δ (1 : Fin 2) ≫ squareDiagonal.{u} = cornerPoint := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [squareDiagonal, cornerPoint]

private theorem diagonal_target :
    stdSimplex.δ (0 : Fin 2) ≫ squareDiagonal.{u} = stdSimplex.δ (0 : Fin 2) ≫ rightSide := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [squareDiagonal, rightSide, stdSimplex.δ_zero_eq_const]

open SSet.HomotopyCategory (homMk) in
private theorem initial_of_off_diagonal_square [X.Quasicategory]
    (hInitial : HasInitialObject X) (hPushouts : AdmitsPushouts X)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hDis : HasDisjointCoproducts X) (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (hq : IsColimitDiagram q) {i j : I} (hij : i ≠ j)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hRight : rightSide ≫ σ = summand q i) (hBottom : bottomSide ≫ σ = summand q j) :
    IsInitial X (upperLeftCorner σ) := by
  have hUpperT : stdSimplex.δ (0 : Fin 2) ≫ upperSide ≫ σ = sourcePoint q i := by
    rw [← Category.assoc, ← rightSide_source, Category.assoc, hRight, summand_source]
  have hLeftT : stdSimplex.δ (0 : Fin 2) ≫ leftSide ≫ σ = sourcePoint q j := by
    rw [← Category.assoc, ← bottomSide_source, Category.assoc, hBottom, summand_source]
  have hDiagT : stdSimplex.δ (0 : Fin 2) ≫ squareDiagonal ≫ σ = apexPoint q := by
    rw [← Category.assoc, diagonal_target, Category.assoc, hRight, summand_target]
  let u := edgeWithEndpoints (upperSide ≫ σ)
    (upperSide_source_assoc σ) hUpperT
  let v := edgeWithEndpoints (leftSide ≫ σ)
    (leftSide_source_assoc σ) hLeftT
  let g := edgeWithEndpoints (squareDiagonal ≫ σ)
    (diagonal_source_assoc σ) hDiagT
  have h₁ : homMk u ≫ homMk (summandEdge q i) = homMk g := by
    apply triangle_composition _ _ _ (squareTriangle 1 ≫ σ)
    · rw [← Category.assoc, squareTriangle_first_one]
      exact (edgeWithEndpoints_map _ _ _).symm
    · rw [← Category.assoc, squareTriangle_last_one, hRight]
      exact (edgeWithEndpoints_map _ _ _).symm
    · rw [← Category.assoc, triangle_diagonal]
      exact (edgeWithEndpoints_map _ _ _).symm
  have h₂ : homMk v ≫ homMk (summandEdge q j) = homMk g := by
    apply triangle_composition _ _ _ (squareTriangle 0 ≫ σ)
    · rw [← Category.assoc, squareTriangle_first_zero]
      exact (edgeWithEndpoints_map _ _ _).symm
    · rw [← Category.assoc, squareTriangle_last_zero, hBottom]
      exact (edgeWithEndpoints_map _ _ _).symm
    · rw [← Category.assoc, triangle_diagonal]
      exact (edgeWithEndpoints_map _ _ _).symm
  exact initial_of_off_diagonal_cone hInitial hPushouts hUnivInitial hDis q hq hij u v (h₁.trans h₂.symm)

private abbrev summandArrowPoint (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) (i : I) :
    (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X :=
  SSet.const ((arrowVertexEquiv X).symm (summand q i))

private theorem summandArrowPoint_target (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (i : I) : summandArrowPoint q i ≫ arrowEndpoint X 1 = apexPoint q := by
  rw [arrowEndpoint_of_point, summandArrowPoint, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
    edgeEndpointPoint_one, summand_target]

private theorem exists_cartesian_self_square [X.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ X, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject X) (hPushouts : AdmitsPushouts X)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hUnivFamily : HasUniversalColimitsOfShape (nerve (Discrete I)) X)
    (hDis : HasDisjointCoproducts X) (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (hq : IsColimitDiagram q) (i : I) :
    ∃ B : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
      stdSimplex.δ (0 : Fin 2) ≫ B = summandArrowPoint q i ∧
      B ≫ arrowEndpoint X 1 = summand q i ∧
      IsCartesianEdge (arrowEndpoint X 1) B ∧ IsEquivalenceEdge (B ≫ arrowEndpoint X 0) := by
  let K := nerve (Discrete I)
  have hCartFib := hUnivFamily.1
  obtain ⟨α, hCart, hEnd, hApex⟩ := exists_cartesian_coproduct_cone q i hCartFib
    (summandArrowPoint q i) (summandArrowPoint_target q i)
  let r := α ≫ arrowEndpoint X 0
  have hr : IsColimitDiagram r :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hCartFib hExist).1 hUnivFamily
      α hCart (hEnd.symm ▸ hq)
  have hCartLeg (j : I) : IsCartesianEdge (arrowEndpoint X 1) (summand α j) := by
    let e := summand (𝟙 (simplicialJoin K Δ[0])) j
    have he : e ≫ α = summand α j := by
      rw [← summand_comp, Category.id_comp]
    rw [← he]
    exact (isCartesianTransformation_iff_cartesianEdges α).1 hCart e
  have hTgt (j : I) : stdSimplex.δ (0 : Fin 2) ≫ summand α j = summandArrowPoint q i := by
    rw [summand_target, hApex]
  have hBottom (j : I) : bottomSide ≫ asCylinder (summand α j) = summand q j := by
    rw [cylinder_horizontal 1, ← summand_comp, hEnd]
  have hRight (j : I) : rightSide ≫ asCylinder (summand α j) = summand q i := by
    have h := cylinder_vertical 1 (summand α j)
    change rightSide ≫ asCylinder (summand α j) =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ summand α j)) at h
    rw [h, hTgt]
    exact (arrowVertexEquiv X).apply_symm_apply _ |>.trans rfl
  have hSource (j : I) (hj : j ≠ i) :
      IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand r j)) := by
    have hI := initial_of_off_diagonal_square hInitial hPushouts hUnivInitial hDis q hq (Ne.symm hj)
      (asCylinder (summand α j)) (hRight j) (hBottom j)
    change IsInitial X (SSet.yonedaEquiv (cornerPoint ≫ asCylinder (summand α j))) at hI
    rw [← upperSide_source, Category.assoc, cylinder_horizontal 0, ← summand_comp] at hI
    exact hI
  exact ⟨summand α i, hTgt i, by rw [← summand_comp, hEnd],
    hCartLeg i, (summand_comp α (arrowEndpoint X 0) i) ▸ summand_isEquivalence_of_other_initial r hr i hSource⟩

/-! ### Comparison with the supplied square -/

private theorem comparison_to_cartesian_square [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (A B : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X)
    (hTarget : stdSimplex.δ (0 : Fin 2) ≫ B = stdSimplex.δ (0 : Fin 2) ≫ A)
    (hBase : B ≫ arrowEndpoint X 1 = A ≫ arrowEndpoint X 1)
    (hB : IsCartesianEdge (arrowEndpoint X 1) B) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ (ihom Δ[1]).obj X,
      stdSimplex.δ (0 : Fin 3) ≫ t = B ∧ stdSimplex.δ (1 : Fin 3) ≫ t = A ∧
      (IsCartesianEdge (arrowEndpoint X 1) A ↔
        IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0)) := by
  obtain ⟨t, ht₀, ht₁, htBase⟩ :=
    exists_triangle_of_isCartesianEdge (arrowEndpoint X 1) hB hTarget hBase
  have hVertical : IsEquivalenceEdge ((stdSimplex.δ (2 : Fin 3) ≫ t) ≫ arrowEndpoint X 1) := by
    rw [Category.assoc, htBase, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc,
      stdSimplex.δ_one_eq_const]
    simp only [← Category.assoc, SSet.comp_const, SSet.const_comp]
    exact isEquivalenceEdge_const _
  have h := hp.isCartesianEdge_first_iff_long t (ht₀.symm ▸ hB)
  rw [ht₁] at h
  refine ⟨t, ht₀, ht₁, h.symm.trans ?_⟩
  rw [← Category.assoc]
  exact HigherToposTheory.isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _ hVertical

private theorem isEquivalenceEdge_iff_homMk [X.Quasicategory] {x y : (Δ[0] : SSet.{u}) ⟶ X}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hx : stdSimplex.δ (1 : Fin 2) ≫ f = x)
    (hy : stdSimplex.δ (0 : Fin 2) ≫ f = y) :
    IsEquivalenceEdge f ↔ IsIso (SSet.HomotopyCategory.homMk (edgeWithEndpoints f hx hy)) := by
  let a := SSet.Edge.mk' (SSet.yonedaEquiv f)
  let b := edgeWithEndpoints f hx hy
  have h : a.edge = b.edge := rfl
  exact ⟨isIso_homMk_of_edge_eq a b h, isIso_homMk_of_edge_eq b a h.symm⟩

private theorem isEquivalenceEdge_of_initial_endpoints [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hSource : IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)))
    (hTarget : IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))) :
    IsEquivalenceEdge f := by
  apply (isEquivalenceEdge_iff_homMk f rfl rfl).2
  exact isIso_of_isInitial (SimplicialMap.IsHInitial.of_isInitial hSource).isInitial_homotopyCategory.some
    (SimplicialMap.IsHInitial.of_isInitial hTarget).isInitial_homotopyCategory.some _

open SSet.HomotopyCategory (homMk) in
private theorem isEquivalenceEdge_long_iff_first [X.Quasicategory]
    (s : (Δ[2] : SSet.{u}) ⟶ X)
    (hLast : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ s)) :
    IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ s) ↔
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ s) := by
  have hFirst : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by decide
  have hMiddle : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
  have hTarget : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by decide
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ s =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ s := by
    rw [← Category.assoc, hFirst, Category.assoc]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ s =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ s := by
    rw [← Category.assoc, hMiddle, Category.assoc]
  have h₂ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ s =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ s := by
    rw [← Category.assoc, hTarget, Category.assoc]
  let e := edgeWithEndpoints (stdSimplex.δ (2 : Fin 3) ≫ s) h₀ h₁
  let f := edgeWithEndpoints (stdSimplex.δ (0 : Fin 3) ≫ s) rfl rfl
  let g := edgeWithEndpoints (stdSimplex.δ (1 : Fin 3) ≫ s) rfl h₂
  have hComp : homMk e ≫ homMk f = homMk g :=
    triangle_composition e f g s (edgeWithEndpoints_map _ _ _).symm
      (edgeWithEndpoints_map _ _ _).symm (edgeWithEndpoints_map _ _ _).symm
  have : IsIso (homMk f) := (isEquivalenceEdge_iff_homMk _ rfl rfl).1 hLast
  rw [isEquivalenceEdge_iff_homMk _ rfl h₂, isEquivalenceEdge_iff_homMk _ h₀ h₁]
  change IsIso (homMk g) ↔ IsIso (homMk e)
  rw [← hComp]
  exact isIso_comp_right_iff (homMk e) (homMk f)

private theorem cylinder_right_eq_iff
    (A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X)
    (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X) (i : I) :
    rightSide ≫ asCylinder A = summand q i ↔ stdSimplex.δ (0 : Fin 2) ≫ A = summandArrowPoint q i := by
  have h := cylinder_vertical 1 A
  change rightSide ≫ asCylinder A =
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ A)) at h
  have hq : arrowVertexEquiv X (SSet.yonedaEquiv (summandArrowPoint q i)) = summand q i := by
    rw [summandArrowPoint, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  exact ⟨fun e ↦ SSet.yonedaEquiv.injective ((arrowVertexEquiv X).injective
      (h.symm.trans (e.trans hq.symm))),
    fun e ↦ h.trans ((congrArg (arrowVertexEquiv X ∘ SSet.yonedaEquiv) e).trans hq)⟩

private theorem isPullback_cylinder_iff [X.Quasicategory]
    (A : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    IsLimitDiagram (cospanConeProductIso.hom ≫ asCylinder A) ↔
      IsCartesianEdge (arrowEndpoint X 1) A :=
  (isCartesianEdge_arrowTarget_iff_isLimitDiagram A).symm

private theorem corner_comparison_endpoints
    (t : (Δ[2] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
    let e := stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X 0
    stdSimplex.δ (1 : Fin 2) ≫ e = cornerPoint ≫ asCylinder (stdSimplex.δ (1 : Fin 3) ≫ t) ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = cornerPoint ≫ asCylinder (stdSimplex.δ (0 : Fin 3) ≫ t) := by
  dsimp only
  constructor
  · rw [← upperSide_source, Category.assoc, cylinder_horizontal 0, ← Category.assoc,
      ← Category.assoc, ← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from by decide]
    simp only [Category.assoc]
  · rw [← upperSide_source, Category.assoc, cylinder_horizontal 0, ← Category.assoc,
      ← Category.assoc, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from by decide]
    simp only [Category.assoc]

/-- **HTT Lemma 6.1.5.1.** For a small coproduct with universal colimits and disjoint
binary coproducts, the square on its actual two inclusion maps is a pullback precisely
when its upper-left object is initial for distinct indices, or its upper horizontal
map is an equivalence for equal indices. The colimit existence and universality
hypotheses are on the discrete indexing shape and the finite shapes used in the proof. -/
theorem coproduct_square_isPullback_iff [X.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ X, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject X) (hPushouts : AdmitsPushouts X)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hUnivFamily : HasUniversalColimitsOfShape (nerve (Discrete I)) X)
    (hDis : HasDisjointCoproducts X) (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (hq : IsColimitDiagram q) (i j : I)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hRight : rightSide ≫ σ = summand q i) (hBottom : bottomSide ≫ σ = summand q j) :
    (i ≠ j → (IsPullbackSquare σ ↔ IsInitial X (upperLeftCorner σ))) ∧
      (i = j → (IsPullbackSquare σ ↔ IsEquivalenceEdge (upperSide ≫ σ))) := by
  let A := asArrow σ
  have hA : asCylinder A = σ := asCylinder_asArrow σ
  have hAEnd : stdSimplex.δ (0 : Fin 2) ≫ A = summandArrowPoint q i :=
    (cylinder_right_eq_iff A q i).1 (by rw [hA]; exact hRight)
  have hABase : A ≫ arrowEndpoint X 1 = summand q j := by
    rw [← cylinder_horizontal 1, hA]
    exact hBottom
  have hAUpper : A ≫ arrowEndpoint X 0 = upperSide ≫ σ := by
    rw [← cylinder_horizontal 0, hA]
  have hp := hUnivFamily.1
  have hALim : IsPullbackSquare σ ↔ IsCartesianEdge (arrowEndpoint X 1) A := by
    rw [isPullbackSquare_iff_isLimitDiagram_cospan, ← hA]
    exact isPullback_cylinder_iff A
  constructor
  · intro hij
    have hσ : IsInitial X (upperLeftCorner σ) :=
      initial_of_off_diagonal_square hInitial hPushouts hUnivInitial hDis q hq hij σ hRight hBottom
    refine ⟨fun _ ↦ hσ, fun _ ↦ hALim.2 ?_⟩
    obtain ⟨B, hBEnd, hBBase, hB⟩ := hp.2 (summand q j) (summandArrowPoint q i)
      ((summandArrowPoint_target q i).trans (summand_target q j).symm)
    have hR := (cylinder_right_eq_iff B q i).2 hBEnd
    have hBottomB : bottomSide ≫ asCylinder B = summand q j :=
      (cylinder_horizontal 1 B).trans hBBase
    have hLowerB := initial_of_off_diagonal_square hInitial hPushouts hUnivInitial hDis q hq hij
      (asCylinder B) hR hBottomB
    obtain ⟨t, ht₀, ht₁, ht⟩ :=
      comparison_to_cartesian_square hp A B (hBEnd.trans hAEnd.symm) (hBBase.trans hABase.symm) hB
    have hEnds := corner_comparison_endpoints t
    apply ht.2 (isEquivalenceEdge_of_initial_endpoints _ ?_ ?_)
    · rw [hEnds.1, ht₁, hA]
      exact hσ
    · rw [hEnds.2, ht₀]
      exact hLowerB
  · rintro rfl
    obtain ⟨B, hBEnd, hBBase, hB, hTopB⟩ :=
      exists_cartesian_self_square hExist hInitial hPushouts hUnivInitial hUnivFamily hDis q hq i
    obtain ⟨t, ht₀, ht₁, ht⟩ :=
      comparison_to_cartesian_square hp A B (hBEnd.trans hAEnd.symm) (hBBase.trans hABase.symm) hB
    have hLong := isEquivalenceEdge_long_iff_first (t ≫ arrowEndpoint X 0)
      (by rw [← Category.assoc, ht₀]; exact hTopB)
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)), ht₁, hAUpper] at hLong
    exact hALim.trans (ht.trans hLong.symm)

/-- The pullback criterion under the usual global small-colimit hypotheses. -/
theorem coproduct_square_isPullback_iff_of_universal_colimits [X.Quasicategory]
    (hColim : HasSmallColimits X) (hUniv : HasUniversalColimits X)
    (hDis : HasDisjointCoproducts X) (q : simplicialJoin (nerve (Discrete I)) Δ[0] ⟶ X)
    (hq : IsColimitDiagram q) (i j : I)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hRight : rightSide ≫ σ = summand q i) (hBottom : bottomSide ≫ σ = summand q j) :
    (i ≠ j → (IsPullbackSquare σ ↔ IsInitial X (upperLeftCorner σ))) ∧
      (i = j → (IsPullbackSquare σ ↔ IsEquivalenceEdge (upperSide ≫ σ))) := by
  have hExist (d : nerve (Discrete I) ⟶ X) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨c, hBase, hc⟩ := hColim (nerve (Discrete I)) d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hBase⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hInitial : HasInitialObject X := by
    obtain ⟨c, _, hc⟩ := hColim (⊥_ SSet.{u}) (initial.to X)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u})) c).1 hc⟩
  exact coproduct_square_isPullback_iff hExist hInitial (hColim (Λ[2, 0] : SSet.{u}))
    (hUniv (⊥_ SSet.{u})) (hUniv (nerve (Discrete I))) hDis q hq i j σ hRight hBottom


end

end HigherToposTheory.DisjointCoproductPullback
