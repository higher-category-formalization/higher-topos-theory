module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.CofinalComposition
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Disjoint coproducts from colimit descent

[HTT Proposition 6.1.3.19 (iii)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573),
printed p. 555. Let `σ` be a pushout square with initial upper-left corner
`∅`, upper edge `∅ → X`, left edge `∅ → Y`, and apex `X ⨿ Y`. The printed
proof forms, in the arrow category, the pushout of `id_∅ → id_Y` along
`id_∅ → (∅ → X)`. In the present chart this is the transformation of
`Λ²₀`-cones `ᾱ(t, i, j) = σ(min(t, i), j)`. Its target is `σ` and its source
is the square constant in the first direction on the left edge of `σ`,
which is a pushout by cofinality. On the base horn its squares are
degenerate or have three initial corners, which is a pullback by HTT
Lemma 6.1.3.6. Colimit descent then makes `ᾱ` Cartesian. Its square over
the edge `(1, 0) → (1, 1)` is `σ` itself.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory.GiraudDisjointness

open HigherToposTheory.DisjointCoproductPullback

/-! ### The interval -/

/-- The vertex `k` of `Δ¹`. -/
abbrev vtx (k : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k

theorem interval_hom_ext {Y : SSet.{u}} {f g : Y ⟶ Δ[1]}
    (h : ∀ (n : ℕ) (y : Y _⦋n⦌) (k : Fin (n + 1)), f.app _ y k = g.app _ y k) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro y
  exact stdSimplex.ext _ _ (h n y)

theorem lift_const_one_intervalMin {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (SSet.const (vtx 1)) f ≫ intervalMin = f :=
  interval_hom_ext fun _ _ _ ↦ min_eq_right (Fin.le_last _)

theorem lift_const_zero_intervalMin {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift (SSet.const (vtx 0)) f ≫ intervalMin = SSet.const (vtx 0) :=
  interval_hom_ext fun _ _ _ ↦ min_eq_left (Fin.zero_le _)

theorem lift_intervalMin_const_one {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (SSet.const (vtx 1)) ≫ intervalMin = f :=
  interval_hom_ext fun _ _ _ ↦ min_eq_left (Fin.le_last _)

theorem lift_intervalMin_const_zero {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (SSet.const (vtx 0)) ≫ intervalMin = SSet.const (vtx 0) :=
  interval_hom_ext fun _ _ _ ↦ min_eq_right (Fin.zero_le _)

/-- Every endomorphism of `Δ¹` is constant or the identity. -/
theorem interval_endo_cases (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    f = SSet.const (vtx 0) ∨ f = SSet.const (vtx 1) ∨ f = 𝟙 _ := by
  obtain ⟨i, hi⟩ := stdSimplex.objMk₁_surjective (n := 1) (SSet.yonedaEquiv f)
  have hf : f = SSet.yonedaEquiv.symm (stdSimplex.objMk₁ i) := by
    rw [hi, Equiv.symm_apply_apply]
  subst hf
  fin_cases i
  · right; left
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · right; right
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · left
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

/-- Every edge of `Λ²₀` factors through one of its two faces. -/
theorem horn20_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    (∃ f : (Δ[1] : SSet.{u}) ⟶ Δ[1], e = f ≫ horn₂₀.ι₀₁) ∨
      ∃ f : (Δ[1] : SSet.{u}) ⟶ Δ[1], e = f ≫ horn₂₀.ι₀₂ := by
  have h := horn₂₀.isPushout.{u}.map ((evaluation _ (Type u)).obj (op ⦋1⦌))
  rcases Types.eq_or_eq_of_isPushout h (SSet.yonedaEquiv e) with ⟨x, hx⟩ | ⟨x, hx⟩
  · left
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx.symm
  · right
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx.symm

/-! ### Squares -/

variable {X : SSet.{u}}

/-- A square constant in its first coordinate is a pullback. -/
theorem isPullbackSquare_snd_comp [X.Quasicategory] (h : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ h) := by
  rw [← isPullbackSquare_swap]
  have : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd _ _ ≫ h = fst _ _ ≫ h := by
    simp
  rw [this]
  exact SlicePullback.isPullbackSquare_fst h

/-- A square whose two sides through the initial corner start at an initial
object and which factors through the minimum is a pullback (strict initial
objects, HTT Lemma 6.1.3.6). -/
theorem isPullbackSquare_intervalMin_comp [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X) (g : (Δ[1] : SSet.{u}) ⟶ X)
    (hg : LeanFormalizations.Quasicategories.IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g))) :
    IsPullbackSquare (intervalMin ≫ g) := by
  let A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry (intervalMin ≫ g)
  rw [← uncurry_curry (intervalMin ≫ g), ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  have hA1 : A ≫ arrowEndpoint X 1 = g := by
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc, lift_const_one_intervalMin,
      Category.id_comp]
  obtain ⟨B, hBEnd, hBBase, hB⟩ := hp.2 (A ≫ arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 2) ≫ A)
    (Category.assoc _ _ _)
  obtain ⟨t, ht₀, ht₁, ht⟩ := comparison_to_cartesian_square hp A B hBEnd hBBase hB
  have hEnds := corner_comparison_endpoints t
  have hCornerA : cornerPoint ≫ asCylinder A = stdSimplex.δ (1 : Fin 2) ≫ g := by
    rw [asCylinder, uncurry_curry]
    have : cornerPoint.{u} ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ intervalMin =
        stdSimplex.δ (1 : Fin 2) := by
      have hc : cornerPoint.{u} ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
          lift (SSet.const (vtx 0)) (SSet.const (vtx 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [cornerPoint, stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, hc, lift_const_zero_intervalMin, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, ← Category.assoc, Category.assoc cornerPoint, this]
  have hCornerB : LeanFormalizations.Quasicategories.IsInitial X (SSet.yonedaEquiv (cornerPoint ≫ asCylinder B)) := by
    let m := leftSide ≫ asCylinder B
    have hTarget : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) := by
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ leftSide ≫ asCylinder B) = _
      rw [← Category.assoc, ← bottomSide_source, Category.assoc, cylinder_horizontal 1 B,
        hBBase, hA1]
    have hmi : LeanFormalizations.Quasicategories.IsInitial X (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      have := edge_endpoint m (0 : Fin 2)
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m) =
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at this
      rw [← this, hTarget]
      exact hg
    have hmj := isInitial_of_edge_to_isInitial hUniv m hmi
    have := edge_endpoint m (1 : Fin 2)
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m) =
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) at this
    rw [← this] at hmj
    change LeanFormalizations.Quasicategories.IsInitial X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ leftSide ≫ asCylinder B))
      at hmj
    rwa [leftSide_source_assoc] at hmj
  apply ht.2 (isEquivalenceEdge_of_initial_endpoints _ ?_ ?_)
  · rw [hEnds.1, ht₁, hCornerA]
    exact hg
  · rw [hEnds.2, ht₀]
    exact hCornerB

/-! ### Degenerate pushout squares -/

/-- Two maps from a join into `Δ¹` agree once they agree on both factors. -/
theorem interval_join_hom_ext {K L : SSet.{u}} {f g : simplicialJoin K L ⟶ Δ[1]}
    (hL : simplicialJoinInl K L ≫ f = simplicialJoinInl K L ≫ g)
    (hR : simplicialJoinInr K L ≫ f = simplicialJoinInr K L ≫ g) : f = g := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 1).hom).1
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, hL, Category.assoc]
  · rw [← Category.assoc, hR, Category.assoc]

/-- The collapse `Δ¹ ⋆ Δ⁰ ≅ Δ² → Δ¹` identifying the last two vertices. -/
noncomputable def coneCollapse : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫
    stdSimplex.map (SimplexCategory.σ 1)

theorem inl_coneCollapse :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ coneCollapse = 𝟙 _ := by
  have h := congrArg (· ≫ stdSimplex.map (SimplexCategory.σ 1))
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 1 0)
  simp only [Category.assoc] at h
  refine h.trans ?_
  rw [← Functor.map_comp,
    show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ 1 = 𝟙 _ from by decide,
    CategoryTheory.Functor.map_id]

theorem inr_coneCollapse :
    simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ coneCollapse = SSet.const (vtx 1) := by
  have h := congrArg (· ≫ stdSimplex.map (SimplexCategory.σ 1))
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 1 0)
  simp only [Category.assoc] at h
  refine h.trans ?_
  rw [← Functor.map_comp,
    show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ 1 = SimplexCategory.δ 0 from
      by decide]
  exact stdSimplex.δ_zero_eq_const

/-- The second projection of the base of the span cone. -/
noncomputable abbrev spanSecond : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ snd _ _

theorem inr_rightConeIso_snd :
    simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (vtx 1) := by
  have h := horn20RightConeIsoSquare_hom_inr.{u}
  have h' : simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom =
        (simplicialJoinInr (horn 2 (0 : Fin 3) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) ≫ squareIsoNerve.inv := by
    simp
  rw [← Category.assoc, h', h]
  erw [SSet.const_comp, SSet.const_comp]
  rfl

theorem rightConeIso_snd :
    horn20RightConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
      simplicialJoinBifunctor.map (spanSecond ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse := by
  apply interval_join_hom_ext
  · rw [← Category.assoc (simplicialJoinInl _ _) (simplicialJoinBifunctor.map _),
      simplicialJoinInl_naturality, Category.assoc, inl_coneCollapse, Category.comp_id]
  · rw [← Category.assoc (simplicialJoinInr _ _) (simplicialJoinBifunctor.map _),
      simplicialJoinInr_naturality, Category.assoc, inr_coneCollapse, Category.id_comp,
      inr_rightConeIso_snd]

/-- The projection `Span → [1]` onto the second coordinate. -/
def spanSecondFunctor : SpanPoset.{u} ⥤ ULift.{u} (Fin 2) where
  obj s := ⟨s.down.1.2⟩
  map {x y} h := homOfLE (show (⟨x.down.1.2⟩ : ULift.{u} (Fin 2)) ≤ ⟨y.down.1.2⟩ from
    have hxy : x ≤ y := leOfHom h
    hxy.2)

theorem spanSecond_eq :
    spanSecond.{u} = horn20IsoNerveSpan.hom ≫ nerveMap spanSecondFunctor ≫
      (stdSimplex.isoNerve.{u} 1).inv := by
  have h := horn20RightConeIsoSquare_hom_inl.{u}
  rw [show spanSecond.{u} = (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
      squareIsoNerve.hom) ≫ squareIsoNerve.inv ≫ snd _ _ by simp, h, Category.assoc]
  congr 1

theorem isCofinal_spanSecond : IsCofinal (spanSecond.{u}) := by
  rw [spanSecond_eq]
  refine (isCofinal_of_isIso _).comp (IsCofinal.comp ?_ (isCofinal_of_isIso _))
  refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
  let s : SpanPoset.{u} := ⟨⟨((0 : Fin 2), d.down), by simp⟩⟩
  let c : StructuredArrow d spanSecondFunctor.{u} := StructuredArrow.mk (Y := s) (𝟙 d)
  refine isWeaklyContractible_nerve_of_isInitial (c := c) ?_
  refine IsInitial.ofUniqueHom
    (fun Y ↦ StructuredArrow.homMk (homOfLE (show s ≤ Y.right from
      have h1 : d ≤ spanSecondFunctor.obj Y.right := leOfHom Y.hom
      ⟨Fin.zero_le _, h1⟩)) (Subsingleton.elim _ _))
    (fun _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _))

variable {X : SSet.{u}}

theorem isColimitDiagram_coneCollapse_comp [X.Quasicategory] (h : (Δ[1] : SSet.{u}) ⟶ X) :
    IsColimitDiagram (coneCollapse ≫ h) := by
  apply (IsCofinal.isColimitDiagram_reindex_iff isCofinal_terminalEndpoint (coneCollapse ≫ h)).1
  change IsColimitDiagram (simplicialJoinBifunctor.map
    (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse ≫ h)
  have hc : simplicialJoinBifunctor.map
      (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse.{u} =
        SSet.const (vtx 1) := by
    apply interval_join_hom_ext
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, inl_coneCollapse,
        Category.comp_id, SSet.comp_const]
      exact stdSimplex.δ_zero_eq_const
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, inr_coneCollapse,
        SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, hc, SSet.const_comp]
  have key := isColimitDiagram_pointCone_of_isEquivalenceEdge
    (isEquivalenceEdge_const (h.app (op ⦋0⦌) (vtx 1)))
  rw [SSet.comp_const] at key
  exact key

/-- A square constant in its first coordinate is a pushout. -/
theorem isPushoutSquare_snd_comp [X.Quasicategory] (h : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPushoutSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ h) := by
  have e : horn20RightConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ h =
      simplicialJoinBifunctor.map (spanSecond ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneCollapse ≫ h := by
    rw [← Category.assoc, rightConeIso_snd, Category.assoc]
  change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ snd _ _ ≫ h)
  rw [e]
  exact (IsCofinal.isColimitDiagram_reindex_iff isCofinal_spanSecond (coneCollapse ≫ h)).2
    (isColimitDiagram_coneCollapse_comp h)

/-! ### The transformation of the printed proof -/

/-- The cube `(t, i, j) ↦ (min(t, i), j)`. -/
noncomputable def cube :
    (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ intervalMin) (snd _ _ ≫ snd _ _)

theorem whiskerLeft_cube {Y : SSet.{u}} (γ : Y ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    ((Δ[1] : SSet.{u}) ◁ γ) ≫ cube =
      lift (lift (fst _ _) (snd _ _ ≫ γ ≫ fst _ _) ≫ intervalMin) (snd _ _ ≫ γ ≫ snd _ _) := by
  simp only [cube, comp_lift, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.whiskerLeft_snd]

/-- The left edge `j ↦ (0, j)` of the square. -/
abbrev leftEdge : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (vtx 0)) (𝟙 _)

theorem leftCylinderEndpoint_one_cube :
    leftCylinderEndpoint 1 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ cube = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cube, leftCylinderEndpoint, comp_lift, lift_fst, ← Category.assoc, lift_snd,
      Category.id_comp]
    exact lift_const_one_intervalMin _
  · simp [cube, leftCylinderEndpoint]

theorem leftCylinderEndpoint_zero_cube :
    leftCylinderEndpoint 0 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ cube = snd _ _ ≫ leftEdge := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cube, leftCylinderEndpoint, comp_lift, lift_fst, ← Category.assoc, lift_snd,
      Category.id_comp, leftEdge]
    rw [lift_const_zero_intervalMin, SSet.comp_const]
  · simp [cube, leftCylinderEndpoint]

/-- The transformation `ᾱ(t, i, j) = σ(min(t, i), j)` of `Λ²₀`-cones. -/
noncomputable def descentTransformation (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)

theorem edge_descentTransformation (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone (Λ[2, 0] : SSet.{u})) :
    uncurry (e ≫ descentTransformation σ) =
      ((Δ[1] : SSet.{u}) ◁ (e ≫ horn20RightConeIsoSquare.hom)) ≫ cube ≫ σ := by
  have h : e ≫ descentTransformation σ =
      (e ≫ horn20RightConeIsoSquare.hom) ≫ curry (cube ≫ σ) := (Category.assoc _ _ _).symm
  rw [h, ← curry_natural_left, uncurry_curry]

theorem isPullbackSquare_base_edge [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hσ : LeanFormalizations.Quasicategories.IsInitial X (upperLeftCorner σ))
    (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    IsPullbackSquare (((Δ[1] : SSet.{u}) ◁
      (e ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom)) ≫ cube ≫ σ) := by
  rcases horn20_edge_cases e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · have hγ : (f ≫ horn₂₀.ι₀₁) ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
        f ≫ upperSide := by
      rw [Category.assoc]
      exact congrArg (f ≫ ·) squareBase_first
    rw [hγ, ← Category.assoc, whiskerLeft_cube]
    simp only [Category.assoc, upperSide, lift_fst, lift_snd, Category.comp_id, SSet.comp_const]
    rcases interval_endo_cases f with rfl | rfl | rfl
    · rw [SSet.comp_const, lift_intervalMin_const_zero,
        show lift (SSet.const (vtx 0)) (SSet.const (vtx 0)) =
          snd (Δ[1] : SSet.{u}) Δ[1] ≫ lift (SSet.const (vtx 0)) (SSet.const (vtx 0)) by
          simp [SSet.comp_const], Category.assoc]
      exact isPullbackSquare_snd_comp _
    · rw [SSet.comp_const, lift_intervalMin_const_one,
        show lift (fst (Δ[1] : SSet.{u}) Δ[1]) (SSet.const (vtx 0)) =
          fst (Δ[1] : SSet.{u}) Δ[1] ≫ upperSide by simp [upperSide, SSet.comp_const],
        Category.assoc]
      exact SlicePullback.isPullbackSquare_fst _
    · rw [Category.comp_id,
        show lift (lift (fst (Δ[1] : SSet.{u}) Δ[1]) (snd _ _) ≫ intervalMin) (SSet.const (vtx 0)) =
          intervalMin ≫ upperSide by simp [upperSide, SSet.comp_const], Category.assoc]
      refine isPullbackSquare_intervalMin_comp hp hUniv _ ?_
      rw [← Category.assoc, upperSide_source]
      exact hσ
  · have hγ : (f ≫ horn₂₀.ι₀₂) ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
        f ≫ leftEdge := by
      rw [Category.assoc]
      exact congrArg (f ≫ ·) squareBase_second
    rw [hγ, ← Category.assoc, whiskerLeft_cube]
    simp only [Category.assoc, leftEdge, lift_fst, lift_snd, SSet.comp_const, Category.comp_id]
    rw [lift_intervalMin_const_zero,
      show lift (SSet.const (vtx 0)) (snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) =
        snd (Δ[1] : SSet.{u}) Δ[1] ≫ lift (SSet.const (vtx 0)) f by
        simp [SSet.comp_const], Category.assoc]
    exact isPullbackSquare_snd_comp _

/-- The base horn of the span cone has degreewise small simplices. -/
theorem small_horn20 : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := fun d ↦
  small_of_injective (f := fun x : (Λ[2, 0] : SSet.{u}).obj d ↦
      ((stdSimplex.objEquiv x.1).toOrderHom : Fin _ → Fin 3))
    fun _ _ h ↦ Subtype.ext (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)))

/-- **HTT Proposition 6.1.3.19 (iii)**, following the printed argument: with
pullbacks and universal empty colimits, colimit descent makes coproducts
disjoint. -/
theorem hasDisjointCoproducts_of_hasColimitDescent [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hDesc : HasColimitDescent.{w, u} X) : HasDisjointCoproducts X := by
  let : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_horn20
  intro σ hσ0 hσ
  have h1 : IsColimitDiagram (descentTransformation σ ≫ arrowEndpoint X 1) := by
    have e : descentTransformation σ ≫ arrowEndpoint X 1 = horn20RightConeIsoSquare.hom ≫ σ := by
      change (horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)) ≫ arrowEndpoint X 1 = _
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint 1 _),
        leftCylinderEndpoint_one_cube, Category.id_comp]
    exact (congrArg IsColimitDiagram e).mpr hσ
  have h0 : IsColimitDiagram (descentTransformation σ ≫ arrowEndpoint X 0) := by
    have e : descentTransformation σ ≫ arrowEndpoint X 0 =
        horn20RightConeIsoSquare.hom ≫ snd _ _ ≫ leftEdge ≫ σ := by
      change (horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)) ≫ arrowEndpoint X 0 = _
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint 0 _),
        leftCylinderEndpoint_zero_cube, Category.assoc]
    exact (congrArg IsColimitDiagram e).mpr (isPushoutSquare_snd_comp (leftEdge ≫ σ))
  have hK : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ descentTransformation σ) := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    have key := isPullbackSquare_base_edge hp hUniv σ hσ0 e
    rw [← Category.assoc e] at key
    exact (congrArg IsPullbackSquare
      (edge_descentTransformation σ (e ≫ simplicialJoinInl _ _))).mpr key
  have hα : IsCartesianTransformation (descentTransformation σ) := (hDesc _ _ h1 hK).1 h0
  have hEdge := (isCartesianTransformation_iff_cartesianEdges _).1 hα
    (rightSide ≫ horn20RightConeIsoSquare.inv)
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, edge_descentTransformation] at hEdge
  have h4 : ((Δ[1] : SSet.{u}) ◁
      ((rightSide ≫ horn20RightConeIsoSquare.inv) ≫ horn20RightConeIsoSquare.hom)) ≫ cube ≫ σ =
        σ := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, whiskerLeft_cube]
    simp only [rightSide, lift_fst, lift_snd, SSet.comp_const, Category.comp_id,
      lift_intervalMin_const_one, lift_fst_snd, Category.id_comp]
  exact h4 ▸ hEdge

end HigherToposTheory.GiraudDisjointness

namespace HigherToposTheory

/-- **HTT Proposition 6.1.3.19 (iii).** If `X` admits pullbacks and small
colimits and satisfies colimit descent, coproducts in `X` are disjoint. -/
theorem HasColimitDescent.hasDisjointCoproducts {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hDesc : HasColimitDescent.{w, u} X) :
    DisjointCoproductPullback.HasDisjointCoproducts X := by
  let : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := fun d ↦
    small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1}))
      (fun x _ _ ↦ PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type u))).app d x))
  exact GiraudDisjointness.hasDisjointCoproducts_of_hasColimitDescent hp
    (hDesc.hasSmallUniversalColimits hp hColim (⊥_ SSet.{u})) hDesc

end HigherToposTheory
