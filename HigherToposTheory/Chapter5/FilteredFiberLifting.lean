module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter3.CylinderLifting
import HigherToposTheory.Chapter4.PointwiseKanExtensionRelativeCells
import HigherToposTheory.Chapter5.ConeCylinderComparison
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Right cones through coCartesian fibrations with filtered fibers

[HTT Lemma 5.4.4.1, printed p. 431](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=449)
considers a coCartesian fibration `q : Y ⟶ X` whose fiber over each vertex is
`τ`-filtered. For `τ`-small `K`, every square from the inclusion `K ⊆ K▷` to `q` then has a
diagonal filler (`hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers`).

## Route

Suppose `f : K ⟶ Y` lies over the restriction of a cone `p̄ : K ⋆ Δ⁰ ⟶ X` with cone
point `x`. The printed proof uses Proposition A.2.3.1 to replace `K ⋆ Δ⁰` by the fat join
`K ⋄ Δ⁰`, the cylinder `Δ¹ × K` with its end at `1` collapsed. It lifts the cylinder,
extends its end in the fiber `Y_x` over a right cone, and fills an inner horn in `Y^K`.

The Book has no Joyal model structure on `SSet / X` in which to apply A.2.3.1, and it
proves HTT Proposition 3.3.1.7 only over quasicategory bases. We therefore never form the
fat join. The three printed steps are carried out on `(Δ¹ × K) ⋆ Δ⁰` instead.

* The collapse `coneCylinderCollapse K : Δ¹ × K ⟶ K ⋆ Δ⁰` of the Book extends to a map
  `(Δ¹ × K) ⋆ Δ⁰ ⟶ K ⋆ Δ⁰` (`cylinderConeCollapse`), using the join associator and
  `Δ⁰ ⋆ Δ⁰ ⟶ Δ⁰`. Over `{0} × K` it restricts to the identity of `K ⋆ Δ⁰`.
* A coCartesian fibration lifts the cylinder `Δ¹ × K ⟶ X` from its end at `0`
  (`exists_leftCylinderLift_zero_of_isCocartesianFibration`, through Propositions 3.1.1.6 and
  3.1.2.3 for `qᵒᵖ`). This is the printed edge `C̃ ⟶ D̃'`.
* The end of that lift at `1` lies in `Y_x`, so `τ`-filteredness extends it over `K ⋆ Δ⁰`.
  This is the printed edge `D̃' ⟶ D̃`.
* The inclusion of `(Δ¹ × K) ∪ ({1} × K) ⋆ Δ⁰` into `(Δ¹ × K) ⋆ Δ⁰` is inner anodyne
  (HTT Lemma 2.1.2.3, since `{1} × K ⊆ Δ¹ × K` is right anodyne). The inner fibration `q`
  lifts it, which replaces the printed horn filling. Restricting along `{0} × K` gives the
  cone.

The proof uses neither the regularity of `τ` nor the filteredness of the fibers other
than the fiber over the cone point.

The cylinder lift is `HigherToposTheory.Chapter3.CylinderLifting`. The final lifting step is
the Book `PointwiseKanExtension.exists_joinedLift_of_rightAnodyne`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

/-! ### The collapse of the joined cylinder -/

@[reassoc]
private theorem inl_joinMap {X Z X' Z' : SSet.{u}} (f : X ⟶ X') (g : Z ⟶ Z') :
    simplicialJoinInl X Z ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      f ≫ simplicialJoinInl X' Z' :=
  simplicialJoinInl_naturality f g

@[reassoc]
private theorem inr_joinMap {X Z X' Z' : SSet.{u}} (f : X ⟶ X') (g : Z ⟶ Z') :
    simplicialJoinInr X Z ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      g ≫ simplicialJoinInr X' Z' :=
  simplicialJoinInr_naturality f g

@[reassoc]
private theorem joinMap_comp {X X' X'' Z Z' Z'' : SSet.{u}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Z ⟶ Z') (g' : Z' ⟶ Z'') :
    simplicialJoinBifunctor.map (f ×ₘ g) ≫ simplicialJoinBifunctor.map (f' ×ₘ g') =
      simplicialJoinBifunctor.map ((f ≫ f') ×ₘ (g ≫ g')) :=
  (simplicialJoinBifunctor.map_comp (f ×ₘ g) (f' ×ₘ g')).symm

private theorem joinMap_id (X Z : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Z) = 𝟙 (simplicialJoin X Z) :=
  simplicialJoinBifunctor.map_id (X, Z)

/-- The shared join associator, with the Book join in its type. -/
private def joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

@[reassoc]
private theorem inl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

@[reassoc]
private theorem mapInl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator X Y Z

@[reassoc]
private theorem mapInr_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

/-- The map `(Δ¹ × K) ⋆ Δ⁰ ⟶ K ⋆ Δ⁰` that is the Book collapse `coneCylinderCollapse` on
`Δ¹ × K` and fixes the cone point. It joins the collapse with `Δ⁰`, reassociates
`(K ⋆ Δ⁰) ⋆ Δ⁰` and merges the two cone points. -/
private def cylinderConeCollapse (K : SSet.{u}) :
    simplicialJoin ((Δ[1] : SSet.{u}) ⊗ K) Δ[0] ⟶ simplicialJoin K Δ[0] :=
  simplicialJoinBifunctor.map (coneCylinderCollapse K ×ₘ 𝟙 Δ[0]) ≫
    (joinAssoc K Δ[0] Δ[0]).hom ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ toPoint (simplicialJoin Δ[0] Δ[0]))

/-- On `Δ¹ × K` the joined collapse is the Book collapse. -/
private theorem inl_cylinderConeCollapse (K : SSet.{u}) :
    simplicialJoinInl _ _ ≫ cylinderConeCollapse K = coneCylinderCollapse K := by
  rw [cylinderConeCollapse, inl_joinMap_assoc, inl_joinAssoc_assoc, joinMap_comp,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.comp_id, joinMap_id,
    Category.comp_id]

/-- Over `{0} × K` the joined collapse restricts to the identity of `K ⋆ Δ⁰`. -/
private theorem endpoint_zero_cylinderConeCollapse (K : SSet.{u}) :
    simplicialJoinBifunctor.map (leftCylinderEndpoint 0 K ×ₘ 𝟙 Δ[0]) ≫
      cylinderConeCollapse K = 𝟙 _ := by
  rw [cylinderConeCollapse, joinMap_comp_assoc, leftCylinderEndpoint_zero_coneCylinderCollapse,
    Category.comp_id, mapInl_joinAssoc_assoc, joinMap_comp,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.comp_id, joinMap_id]

/-- Over `{1} × K` the joined collapse is constant at the cone point. -/
private theorem endpoint_one_cylinderConeCollapse (K : SSet.{u}) :
    simplicialJoinBifunctor.map (leftCylinderEndpoint 1 K ×ₘ 𝟙 Δ[0]) ≫
      cylinderConeCollapse K = toPoint _ ≫ simplicialJoinInr K Δ[0] := by
  have h : leftCylinderEndpoint 1 K ≫ coneCylinderCollapse K =
      toPoint K ≫ simplicialJoinInr K Δ[0] :=
    leftCylinderEndpoint_one_coneCylinderCollapse K
  have h' : simplicialJoinBifunctor.map ((toPoint K ≫ simplicialJoinInr K Δ[0]) ×ₘ
      𝟙 (Δ[0] : SSet.{u})) = simplicialJoinBifunctor.map (toPoint K ×ₘ 𝟙 Δ[0]) ≫
        simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 Δ[0]) := by
    rw [joinMap_comp, Category.comp_id]
  rw [cylinderConeCollapse, joinMap_comp_assoc, h, Category.comp_id, h', Category.assoc,
    mapInr_joinAssoc_assoc, inr_joinMap, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (toPoint _)]

/-! ### The lemma -/

/-- The lifting problem of HTT Lemma 5.4.4.1, with the join written out. -/
private theorem exists_simplicialJoin_lift {Y X : SSet.{u}} {q : Y ⟶ X}
    (hq : IsCocartesianFibration q) {τ : Cardinal.{v}}
    (hfib : ∀ x : X _⦋0⦌,
      IsKappaFiltered (pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) τ)
    {K : SSet.{u}} (hK : HasCardinalLT K.N τ) (f : K ⟶ Y)
    (cone : simplicialJoin K Δ[0] ⟶ X) (w : f ≫ q = simplicialJoinInl K Δ[0] ≫ cone) :
    ∃ l : simplicialJoin K Δ[0] ⟶ Y, simplicialJoinInl K Δ[0] ≫ l = f ∧ l ≫ q = cone := by
  have : InnerFibration q :=
    (innerFibration_iff q).2 ((isCocartesianFibration_iff_shared q).1 hq).1
  let x : X _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ cone)
  have hx : SSet.const x = simplicialJoinInr K Δ[0] ≫ cone := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  -- Lift the cylinder from `f` towards the fiber over `x`.
  obtain ⟨G, hG₀, hG⟩ := exists_leftCylinderLift_zero_of_isCocartesianFibration hq f
    (coneCylinderCollapse K ≫ cone) (by
      rw [← Category.assoc, leftCylinderEndpoint_zero_coneCylinderCollapse, w])
  -- Extend its end over a right cone in the fiber.
  let d := leftCylinderEndpoint 1 K ≫ G
  have hd : d ≫ q = toPoint K ≫ SSet.const x := by
    rw [Category.assoc, hG, ← Category.assoc, leftCylinderEndpoint_one_coneCylinderCollapse,
      Category.assoc, hx]
  obtain ⟨c, hc⟩ := (hfib x).2.2 hK (pullback.lift d (toPoint K) hd)
  let c' : simplicialJoin K Δ[0] ⟶ Y := c ≫ pullback.fst q (SSet.const x)
  have hc' : simplicialJoinInl K Δ[0] ≫ c' = d := by
    change (simplicialRightConeDiagram.app K ≫ c) ≫ _ = d
    rw [hc, pullback.lift_fst]
  have hc'q : c' ≫ q = toPoint _ ≫ SSet.const x := by
    change c ≫ pullback.fst q _ ≫ q = _
    rw [pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (toPoint _)]
    rfl
  -- Fill the joined cylinder `(Δ¹ × K) ⋆ Δ⁰`.
  let E := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let hE : IsInitial E := Subcomplex.isInitialBot
  let j : E ⟶ Δ[0] := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let L := (Δ[1] : SSet.{u}) ⊗ K
  have hL : IsIso (simplicialJoinInl L E) := (simplicialJoinRightUnitIso hE L).isIso_hom
  have hK' : IsIso (simplicialJoinInl K E) := (simplicialJoinRightUnitIso hE K).isIso_hom
  let b : simplicialJoin L E ⟶ Y := inv (simplicialJoinInl L E) ≫ G
  have hb : simplicialJoinInl L E ≫ b = G := IsIso.hom_inv_id_assoc _ _
  have hs : LeanFormalizations.Quasicategories.rightAnodyneExtensions
      (leftCylinderEndpoint 1 K) := by
    rw [← LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint]
    exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalCylinderEndpoint K)
      (MorphismProperty.of_isIso _ _)
  have h₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ c' =
      simplicialJoinBifunctor.map (leftCylinderEndpoint 1 K ×ₘ 𝟙 E) ≫ b := by
    rw [← cancel_epi (simplicialJoinInl K E), inl_joinMap_assoc, Category.id_comp, hc',
      inl_joinMap_assoc, hb]
  have h₂ : b ≫ q = simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ cylinderConeCollapse K ≫ cone := by
    rw [← cancel_epi (simplicialJoinInl L E), reassoc_of% hb, hG, inl_joinMap_assoc,
      Category.id_comp, ← Category.assoc, inl_cylinderConeCollapse]
  have h₃ : c' ≫ q = simplicialJoinBifunctor.map (leftCylinderEndpoint 1 K ×ₘ 𝟙 Δ[0]) ≫
      cylinderConeCollapse K ≫ cone := by
    rw [hc'q, ← Category.assoc, endpoint_one_cylinderConeCollapse, Category.assoc, hx]
  obtain ⟨F, hF, hFq⟩ := PointwiseKanExtension.exists_joinedLift_of_rightAnodyne hs j q b
    (cylinderConeCollapse K ≫ cone) c' h₁ h₂ h₃
  refine ⟨simplicialJoinBifunctor.map (leftCylinderEndpoint 0 K ×ₘ 𝟙 Δ[0]) ≫ F, ?_, ?_⟩
  · have hinl : simplicialJoinInl L Δ[0] =
        simplicialJoinInl L E ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ j) := by
      rw [inl_joinMap, Category.id_comp]
    rw [inl_joinMap_assoc, hinl, Category.assoc, hF, hb, hG₀]
  · rw [Category.assoc, hFq, ← Category.assoc, endpoint_zero_cylinderConeCollapse,
      Category.id_comp]

/-- HTT Lemma 5.4.4.1. Suppose each vertex fiber `Y ×_X {x}` of the coCartesian fibration
`q : Y ⟶ X` is `τ`-filtered, and `K` is `τ`-small. A map `K ⟶ Y` whose image in `X` extends to
a cone `K▷ ⟶ X` then extends to a cone `K▷ ⟶ Y` over that one.

The printed hypothesis that `τ` is regular is omitted. Whenever `X` has a vertex, the fiber
hypothesis implies it, since regularity is part of `IsKappaFiltered`. The proof only uses the
fiber over the cone point. -/
theorem hasLiftingProperty_simplicialRightCone_of_isKappaFiltered_fibers {Y X : SSet.{u}}
    {q : Y ⟶ X} (hq : IsCocartesianFibration q) {τ : Cardinal.{v}}
    (hfib : ∀ x : X _⦋0⦌,
      IsKappaFiltered (pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) τ)
    {K : SSet.{u}} (hK : HasCardinalLT K.N τ) :
    HasLiftingProperty (simplicialRightConeDiagram.app K) q := by
  refine ⟨fun {f cone} sq ↦ ?_⟩
  obtain ⟨l, hl, hlq⟩ := exists_simplicialJoin_lift hq hfib hK f cone sq.w
  exact CommSq.HasLift.mk' ⟨l, hl, hlq⟩

end

end HigherToposTheory
