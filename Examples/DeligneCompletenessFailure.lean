module

import HigherToposTheory.Chapter6.DeligneCompletenessFailure
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.SheafLocalHomotopyDimension
import HigherToposTheory.Chapter7.SheafStalks
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Examples and Negative Controls for HTT Remark 6.5.4.7 (`DeligneCompletenessFailure`)

Three concrete witnesses exercising the exported declarations of
`HigherToposTheory.DeligneCompletenessFailure` with narrow imports:

1. **Positive witness 1 (non-identity final object of `RTop` at symbolic universe `u`)**:
   `presheaves (Δ[0] : SSet.{u})` is an ∞-topos equivalent to `spaces.{u}` via
   `presheaves.pointIso.{u}`, yielding a distinct final object `t₀` of `RTop.{u}`. Exercising
   `hasEnoughPoints_spaces`, `hasEnoughPoints_iff_of_categoricalEquivalence`,
   `hasEnoughPoints_iff_of_isFinal_RTop`, and `hypercompletion_eq_top_of_hasEnoughPoints` at
   symbolic universe `u` proves that `presheaves Δ[0]` has enough points, is hypercomplete, and
   detects equivalences via geometric morphisms out of `t₀`.
2. **Positive witness 2 (non-trivial 2-point space `ULift.{1} Bool` with two non-homotopic `RTopPoint`s)**:
   `B = ULift.{1} Bool` is finite, so `Shv(B)` is locally of homotopy dimension `≤ 0`, has enough
   points, and is hypercomplete (`hypercompletion_eq_top_of_hasEnoughPoints`). The morphism
   `f : skyscraperSheaf (ULift.up false) PEmpty ⟶ skyscraperSheaf (ULift.up false) PUnit` has an
   invertible stalk at `ULift.up true` and a non-invertible stalk at `ULift.up false`, proving via
   `isIso_map_inverseImage_iff_of_homMk_rTopPoint_eq` that `rTopPointOfInfinityToposPoint` sends
   `pointOfSpace (ULift.up false)` and `pointOfSpace (ULift.up true)` to distinct morphisms in
   `h(RTop.{0})`, while also exercising `hasEnoughPoints_iff_forall_rTopPoint_exists`.
3. **Negative control (failure of ∞-categorical Deligne completeness on coherent
   `ULift.{1} ThreePointSpace.Sequences.{0}`)**:
   Exercises `remark_6_5_4_7`, `coherentSpace_sheafTopos_not_always_hasEnoughPoints`,
   `exists_stalkwiseIso_not_isIso_sheavesOfSpace_sequences`, and
   `isNConnective_top_map_inverseImage`. Although `X = ULift.{1} ThreePointSpace.Sequences.{0}` is
   coherent, its classical sites have enough points, and `Shv(X)` admits explicit `RTopPoint`s
   (e.g., at `fun _ ↦ ThreePointSpace.generic`), `Shv(X)` is not hypercomplete, fails
   `HasEnoughPoints`, and contains an `∞`-connective non-equivalence whose stalks are `∞`-connective
   equivalences at every point.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.DeligneCompletenessFailure
open HigherToposTheory.EnoughPointsHypercompleteness
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.DeligneCompletenessFailure

noncomputable section

universe u

/-! ### Positive witness 1: non-identity final object `presheaves Δ[0]` in `RTop.{u}` -/

private local instance : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0

private local instance : (presheaves (Δ[0] : SSet.{u})).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

private theorem isInfinityTopos_presheaves_point :
    IsInfinityTopos.{u, u + 1} (presheaves (Δ[0] : SSet.{u})) :=
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

/-- Positive witness 1 (symbolic universe `u`): `presheaves (Δ[0] : SSet.{u})` gives a final
object `t₀` of `RTop.{u}` distinct from `spacesRTopVertex.{u}`, has enough points (via
`hasEnoughPoints_spaces` and `hasEnoughPoints_iff_of_categoricalEquivalence`), is hypercomplete
(`hypercompletion_eq_top_of_hasEnoughPoints`), and equivalences in any ∞-topos are equivalently
detected by geometric morphisms out of `t₀` (`hasEnoughPoints_iff_of_isFinal_RTop`). -/
example :
    let P₀ : SSet.{u + 1} := presheaves (Δ[0] : SSet.{u})
    let t₀ : (RTop.{u} : SSet.{u + 2}) _⦋0⦌ := toposVertex isInfinityTopos_presheaves_point.{u}
    IsFinal (RTop.{u} : SSet.{u + 2}) t₀ ∧
    HasEnoughPoints P₀ ∧
    hypercompletion P₀ = ⊤ ∧
    (∀ ⦃a b : P₀ _⦋0⦌⦄ (f : Edge a b),
      (∀ p : GeometricMorphism.{u, u + 1} (vertexCarrier t₀.val) P₀,
        IsIso (homMk (f.map p.inverseImage))) →
      IsIso (homMk f)) := by
  intro P₀ t₀
  have hCat : SSet.categoricalEquivalences presheaves.pointIso.{u}.inv :=
    SSet.categoricalEquivalences.of_isIso presheaves.pointIso.{u}.inv
  obtain ⟨φ, hφ_eq, -, -⟩ :=
    exists_geometricMorphism_of_equivalence isInfinityTopos_spaces.{u}
      isInfinityTopos_presheaves_point.{u} hCat
  let e : RTopPoint isInfinityTopos_presheaves_point.{u} := rTopPointOfInfinityToposPoint φ
  have heIso : IsIso (homMk e) := by
    have heMk : IsIso (homMk (Edge.mk' e.edge)) := by
      rw [isIso_homMk_rTop_iff]
      obtain ⟨h₁, h₀, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
      have hfun' : edgeFunctor e.edge.1 =
          eqToHom (congrArg Subtype.val h₁) ≫ φ.pushforward ≫
            eqToHom (congrArg Subtype.val h₀).symm := hfun
      rw [hfun', hφ_eq]
      exact SSet.categoricalEquivalences.comp_mem _ _
          (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val h₁)))
        (SSet.categoricalEquivalences.comp_mem _ _ hCat
          (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val h₀).symm)))
    have hAux : ∀ {x y : (RTop.{u} : SSet.{u + 2}) _⦋0⦌} (e' : Edge x y),
        IsIso (homMk (Edge.mk' e'.edge)) → IsIso (homMk e') := by
      rintro x y ⟨s, rfl, rfl⟩ h
      exact h
    exact hAux e heMk
  have : (RTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_RTop.{u}
  have ht₀ : IsFinal (RTop.{u} : SSet.{u + 2}) t₀ :=
    isFinal_of_iso (asIso (homMk e)) isFinal_spaces_RTop.{u}
  have hP₀pts : HasEnoughPoints P₀ :=
    (hasEnoughPoints_iff_of_categoricalEquivalence isInfinityTopos_spaces.{u}
      isInfinityTopos_presheaves_point.{u} hCat).1 hasEnoughPoints_spaces.{u}
  exact ⟨ht₀, hP₀pts,
    hypercompletion_eq_top_of_hasEnoughPoints isInfinityTopos_presheaves_point.{u} hP₀pts,
    (hasEnoughPoints_iff_of_isFinal_RTop ht₀).1 hP₀pts⟩

/-! ### Positive witness 2: two-point discrete space `ULift.{1} Bool` and `RTopPoint`s -/

/-- Positive witness 2: on the discrete 2-point space `B = ULift.{1} Bool`, `Shv(B)` is locally of
homotopy dimension `≤ 0`, has enough points, is hypercomplete, admits two non-homotopic
`RTopPoint`s (`false` and `true`, separated by a skyscraper morphism whose stalk is an equivalence
at `true` but not at `false`), and satisfies the intrinsic `RTopPoint` characterization of enough
points. -/
example :
    let B : Type 1 := ULift.{1} Bool
    let hB : IsInfinityTopos.{0, 1} (sheavesOfSpace B spaces.{0} : SSet.{1}) :=
      isInfinityTopos_sheavesOfSpace B
    (∃ p₁ p₂ : RTopPoint hB, homMk p₁ ≠ homMk p₂) ∧
    HasEnoughPoints (sheavesOfSpace B spaces.{0} : SSet.{1}) ∧
    hypercompletion (sheavesOfSpace B spaces.{0} : SSet.{1}) = ⊤ ∧
    (∀ ⦃F G : (sheavesOfSpace B spaces.{0} : SSet.{1}) _⦋0⦌⦄ (f : Edge F G),
      (∀ e : RTopPoint hB, ∃ p : InfinityToposPoint (sheavesOfSpace B spaces.{0} : SSet.{1}),
        rTopPointOfInfinityToposPoint p = e ∧ IsIso (homMk (f.map p.inverseImage))) →
      IsIso (homMk f)) := by
  intro B hB
  have hloc : IsLocallyOfHomotopyDimensionLE.{0} (sheavesOfSpace B spaces.{0} : SSet.{1}) 0 :=
    isLocallyOfHomotopyDimensionLE_zero_of_forall_finite fun _ ↦
      ⟨⊤, trivial, Set.finite_univ⟩
  have hpts : HasEnoughPoints (sheavesOfSpace B spaces.{0} : SSet.{1}) :=
    hloc.hasEnoughPoints_sheavesOfSpace
  let pF : InfinityToposPoint (sheavesOfSpace B spaces.{0} : SSet.{1}) :=
    pointOfSpace (ULift.up false)
  let pT : InfinityToposPoint (sheavesOfSpace B spaces.{0} : SSet.{1}) :=
    pointOfSpace (ULift.up true)
  let F := skyscraperSheaf (ULift.up false : B) PEmpty.{1}
  obtain ⟨f, -⟩ := exists_edge_skyscraperSheaf F (ULift.up false : B) PUnit.{1}
    (fun _ _ _ ↦ PUnit.unit) (fun _ _ _ _ _ ↦ rfl)
  have hfT : IsIso (homMk (f.map pT.inverseImage)) := by
    rw [isIso_map_pointOfSpace_iff]
    refine isStalkEquivalence_of_forall_exists fun V hV ↦ ?_
    let W : Opens B := ⟨{ULift.up true}, isOpen_discrete _⟩
    have hWV : W ≤ V := by
      intro b hb
      rcases Set.mem_singleton_iff.1 hb with rfl
      exact hV
    refine ⟨W, hWV, Set.mem_singleton _, ?_⟩
    have hnotF : ULift.up false ∉ W := fun h ↦
      Bool.noConfusion (congrArg ULift.down (Set.mem_singleton_iff.1 h))
    have : IsEmpty (PLift (ULift.up false ∈ W)) := ⟨fun h ↦ hnotF h.down⟩
    let _ : Unique (PLift (ULift.up false ∈ W) → PEmpty.{1}) := Pi.uniqueOfIsEmpty _
    let _ : Unique (PLift (ULift.up false ∈ W) → PUnit.{1}) := Pi.uniqueOfIsEmpty _
    have hFW : IsFinal spaces.{0} (sheafValue F W) :=
      sheafValue_skyscraperSheaf _ _ W ▸ isFinal_ofKan_discreteKan _
    have hGW : IsFinal spaces.{0} (sheafValue (skyscraperSheaf (ULift.up false : B) PUnit.{1}) W) :=
      sheafValue_skyscraperSheaf _ _ W ▸ isFinal_ofKan_discreteKan _
    obtain ⟨u⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
      (ToposShape.isWeaklyContractible_leftMappingSpace_of_isFinal (sheafValue F W) hGW)
    obtain ⟨iso⟩ := ToposShape.nonempty_iso_of_isFinal hFW hGW
    have heq : homMk (sheafValueMap f W) = iso.hom :=
      (u.uniq _).trans (u.uniq _).symm
    rw [heq]
    exact iso.isIso_hom
  have hfF : ¬ IsIso (homMk (f.map pF.inverseImage)) := by
    intro hiso
    let U : Opens B := ⟨{ULift.up false}, isOpen_discrete _⟩
    let c := (skyscraperSectionsEquiv (ULift.up false : B) PUnit.{1} U).symm fun _ ↦ PUnit.unit
    obtain ⟨W, _, hWmem, d, -⟩ :=
      exists_restriction_mem_range_of_isIso_map hiso (Set.mem_singleton (ULift.up false)) c
    exact (skyscraperSectionsEquiv (ULift.up false : B) PEmpty.{1} W d ⟨hWmem⟩).elim
  have hne : homMk (rTopPointOfInfinityToposPoint pF) ≠
      homMk (rTopPointOfInfinityToposPoint pT) := fun heq ↦
    hfF ((isIso_map_inverseImage_iff_of_homMk_rTopPoint_eq heq f).2 hfT)
  exact ⟨⟨rTopPointOfInfinityToposPoint pF, rTopPointOfInfinityToposPoint pT, hne⟩, hpts,
    hypercompletion_eq_top_of_hasEnoughPoints hB hpts,
    (hasEnoughPoints_iff_forall_rTopPoint_exists hB).1 hpts⟩

/-! ### Negative control: failure of ∞-categorical Deligne completeness on coherent `Sequences` -/

/-- Negative control (HTT Remark 6.5.4.7): on the coherent space
`X = ULift.{1} ThreePointSpace.Sequences.{0}` from Counterexample 6.5.4.5, the classical sites
`compactOpenTopology X` and `Opens.grothendieckTopology X` have enough points and `Shv(X)` admits
concrete `RTopPoint`s in `RTop.{0}` (so `Shv(X)` is non-vacuously pointed), yet `Shv(X)` is not
hypercomplete, fails `HasEnoughPoints`, and contains an `∞`-connective morphism `f` whose stalks
at all points are `∞`-connective equivalences in `spaces.{0}` yet which is not an equivalence. -/
example :
    let X : Type 1 := ULift.{1} ThreePointSpace.Sequences.{0}
    let hX : IsInfinityTopos.{0, 1} (sheavesOfSpace X spaces.{0} : SSet.{1}) :=
      isInfinityTopos_sheavesOfSpace X
    Nonempty (RTopPoint hX) ∧
    CompactSpace X ∧ QuasiSeparatedSpace X ∧ PrespectralSpace X ∧
    (letI : QuasiSeparatedSpace X := quasiSeparatedSpace_ulift;
      GrothendieckTopology.HasEnoughPoints.{1} (compactOpenTopology X)) ∧
    GrothendieckTopology.HasEnoughPoints.{1} (Opens.grothendieckTopology X) ∧
    hypercompletion (sheavesOfSpace X spaces.{0} : SSet.{1}) ≠ ⊤ ∧
    ¬ HasEnoughPoints (sheavesOfSpace X spaces.{0} : SSet.{1}) ∧
    (∃ (F G : (sheavesOfSpace X spaces.{0} : SSet.{1}) _⦋0⦌) (f : Edge F G),
      IsNConnective ⊤ f ∧
      (∀ p : InfinityToposPoint (sheavesOfSpace X spaces.{0} : SSet.{1}),
        IsNConnective ⊤ (f.map p.inverseImage) ∧ IsIso (homMk (f.map p.inverseImage))) ∧
      ¬ IsIso (homMk f)) := by
  intro X hX
  let pGen : RTopPoint hX :=
    rTopPointOfInfinityToposPoint (pointOfSpace (ULift.up fun _ ↦ ThreePointSpace.generic))
  obtain ⟨_, _, _, hStalk, _, hComp, hQS, hPre, hCO, hOp, _, hNe, hNotPts,
      ⟨F, G, f, hfConn, hfIso, hfNotIso⟩⟩ := remark_6_5_4_7.{0}
  exact ⟨⟨pGen⟩, hComp, hQS, hPre, hCO, hOp, hNe, hNotPts,
    ⟨F, G, f, hfConn, fun p ↦ hStalk _ f hfConn p, hfNotIso⟩⟩

end

end HigherToposTheory.Examples.DeligneCompletenessFailure
