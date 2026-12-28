module

public import HigherToposTheory.Chapter7.HypercoverDisplayedComparison
import all HigherToposTheory.Chapter7.HypercoverSpaceDiagram
import all HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.SpacesColimitExistence
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Comparing the original split and full displayed hypercover colimits

Both comparisons use the same bounded opposite index. Restricting an original
split displayed-cocone factor recovers the mate on this index, including its
original apex. An isomorphism of bounded coefficient diagrams transports the
mate from split to full.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverDisplayedColimit

open FilteredDiagonalBaseChange
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison (coneApex_restrict)

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section

private theorem coneEdgeShape_naturality {A B : SSet.{u}} (i : A ⟶ B) :
    (i ▷ (Δ[1] : SSet.{u})) ≫ coneEdgeShape B =
      coneEdgeShape A ≫ simplicialRightConeFunctor.map i := by
  let T := (Δ[0] : SSet.{u})
  have h :
      (i ▷ (Δ[1] : SSet.{u})) ≫
        lift (lift (fst B Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (snd B Δ[1]) =
      lift (lift (fst A Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (snd A Δ[1]) ≫
        ((i ⊗ₘ 𝟙 T) ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
        rw [whiskerRight_fst, lift_fst_assoc]
      · apply stdSimplex.isTerminalObj₀.hom_ext
    · simp
      rw [lift_snd]
  rw [coneEdgeShape, coneEdgeShape, reassoc_of% h, Category.assoc,
    fatJoinCylinderComparison_naturality]
  rfl

private theorem displayedCocone_pre_edge {A B Y : SSet.{u}} (i : A ⟶ B)
    (q : simplicialRightCone B ⟶ Y)
    {F : B ⟶ Y} (hq : colimitConeDiagram q = F)
    (hr : colimitConeDiagram (simplicialRightConeFunctor.map i ≫ q) = i ≫ F) :
    ((displayedCocone q hq).map ((pre i).app Y)).edge =
      (displayedCocone (simplicialRightConeFunctor.map i ≫ q) hr).edge := by
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (((pre i).app Y).app (op ⦋1⦌) (displayedCocone q hq).edge) = _
  rw [← SSet.yonedaEquiv_symm_comp, displayedCocone_edge q hq, displayedCocone_edge _ hr]
  change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (colimitConeNaturalTransformation q))) ≫
    (pre i).app Y = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (colimitConeNaturalTransformation (simplicialRightConeFunctor.map i ≫ q)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_pre_app, colimitConeNaturalTransformation, colimitConeNaturalTransformation,
    uncurry_curry, uncurry_curry, ← Category.assoc, coneEdgeShape_naturality, Category.assoc]
  rfl

private theorem homotopyEdge_pre {A B Y : SSet.{u}} (i : A ⟶ B)
    {F G : B ⟶ Y} (H : SSet.Homotopy F G) :
    (((functorSimplicialSetEdgeEquiv F G).symm H).map ((pre i).app Y)).edge =
      ((functorSimplicialSetEdgeEquiv (i ≫ F) (i ≫ G)).symm
        (SliceClassification.homotopyPrecomp i H)).edge := by
  apply (functorSimplicialSetSimplexEquiv A Y ⦋1⦌).injective
  have h (s : (functorSimplicialSet B Y) _⦋1⦌) :
      functorSimplicialSetSimplexEquiv A Y ⦋1⦌ (((pre i).app Y).app (op ⦋1⦌) s) =
        (i ▷ (Δ[1] : SSet.{u})) ≫ functorSimplicialSetSimplexEquiv B Y ⦋1⦌ s := by
    change uncurry (SSet.yonedaEquiv.symm (((pre i).app Y).app (op ⦋1⦌) s)) =
      (i ▷ (Δ[1] : SSet.{u})) ≫ uncurry (SSet.yonedaEquiv.symm s)
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  change functorSimplicialSetSimplexEquiv A Y ⦋1⦌ (((pre i).app Y).app (op ⦋1⦌)
    ((functorSimplicialSetEdgeEquiv F G).symm H).edge) = _
  rw [h, functorSimplicialSetEdgeEquiv_symm_apply_edge, Equiv.apply_symm_apply,
    functorSimplicialSetEdgeEquiv_symm_apply_edge, Equiv.apply_symm_apply]
  rfl

/-- Restrict a comparison cylinder while keeping its actual constant target. -/
def restrictConstantHomotopy {A B Y : SSet.{u}} (i : A ⟶ B)
    {F : B ⟶ Y} {x : Y _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) :
    SSet.Homotopy (i ≫ F) (SSet.const x) :=
  SSet.comp_const i x ▸ SliceClassification.homotopyPrecomp i H

private theorem homotopyEdge_cast_target {A Y : SSet.{u}} {F G G' : A ⟶ Y}
    (h : G = G') (H : SSet.Homotopy F G) :
    ((functorSimplicialSetEdgeEquiv F G').symm (h ▸ H)).edge =
      ((functorSimplicialSetEdgeEquiv F G).symm H).edge := by
  cases h
  rfl

/-- Restriction preserves the class equation for a displayed cocone factor. -/
theorem restrictCoconeFactor {A B Y : SSet.{u}} (i : A ⟶ B)
    (q : simplicialRightCone B ⟶ Y)
    {F : B ⟶ Y} (hq : colimitConeDiagram q = F)
    (hr : colimitConeDiagram (simplicialRightConeFunctor.map i ≫ q) = i ≫ F)
    (ha : colimitConeApex (simplicialRightConeFunctor.map i ≫ q) = colimitConeApex q)
    {x : Y _⦋0⦌} (H : SSet.Homotopy F (SSet.const x)) (e : Edge (colimitConeApex q) x)
    (he : homMk (displayedCocone q hq) ≫ homMk (e.map (diagonalFunctor B Y)) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex B Y x).symm)) :
    homMk (displayedCocone (simplicialRightConeFunctor.map i ≫ q) hr) ≫
        homMk ((e.ofEq ha.symm rfl).map (diagonalFunctor A Y)) =
      homMk ((functorSimplicialSetEdgeEquiv (i ≫ F) (SSet.const x)).symm (restrictConstantHomotopy i H)) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex A Y x).symm) := by
  let P := (pre i).app Y
  have h := congrArg (mapHomotopyCategory P).map he
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk, eqToHom_map] at h
  have hc := homMk_transport ((displayedCocone q hq).map P) _ (displayedCocone_pre_edge i q hq hr)
  have ht : ((e.map (diagonalFunctor B Y)).map P).edge =
      ((e.ofEq ha.symm rfl).map (diagonalFunctor A Y)).edge := by
    change (diagonalFunctor B Y ≫ P).app (op ⦋1⦌) e.edge = (diagonalFunctor A Y).app (op ⦋1⦌) e.edge
    rw [diagonalFunctor_comp_pre]
  have hd := homMk_transport ((e.map (diagonalFunctor B Y)).map P) _ ht
  have hh : (((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H).map P).edge =
      ((functorSimplicialSetEdgeEquiv (i ≫ F) (SSet.const x)).symm (restrictConstantHomotopy i H)).edge :=
    (homotopyEdge_pre i H).trans (homotopyEdge_cast_target (SSet.comp_const i x) (SliceClassification.homotopyPrecomp i H)).symm
  have hf := homMk_transport _ _ hh
  rw [hc, hd, hf] at h
  have hsrc : P.app (op ⦋0⦌) (coconeDiagramVertex F) = coconeDiagramVertex (i ≫ F) :=
    HigherToposTheory.pre_vertex i F
  have htgt : (diagonalFunctor A Y).app (op ⦋0⦌) x =
      P.app (op ⦋0⦌) ((diagonalFunctor B Y).app (op ⦋0⦌) x) := by
    change _ = (diagonalFunctor B Y ≫ P).app _ x
    rw [diagonalFunctor_comp_pre]
  apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk htgt))).1
  apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hsrc))).1
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h


/-- The original displayed factor restricts to the chosen comparison mate. -/
theorem restrictedCoconeFactor_mate {A I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ A) {F : A ⟶ spaces.{u}} {q : simplicialRightCone A ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = F)
    (hc : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q))
    {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy F (SSet.const x))
    (e : Edge (colimitConeApex q) x)
    (he : homMk (displayedCocone q hq) ≫ homMk (e.map (diagonalFunctor A spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex A spaces.{u} x).symm)) :
    homMk e = (restrictedColimitIso i hq hc).hom ≫ homMk (comparisonEdge (restrictConstantHomotopy i H)) := by
  let r := simplicialRightConeFunctor.map i ≫ q
  let hr := colimitConeDiagram_restrict i q hq
  let hA := coneApex_restrict i q
  let δ := mapHomotopyCategory (diagonalFunctor I spaces.{u})
  let b := comparisonEdge (restrictConstantHomotopy i H)
  have hR := restrictCoconeFactor i q hq hr hA H e he
  have hE : homMk (e.ofEq hA.symm rfl) =
      eqToHom (congrArg HomotopyCategory.mk hA) ≫ homMk e := by
    simpa only [eqToHom_refl, Category.comp_id] using homMk_transport (e.ofEq hA.symm rfl) e rfl
  rw [← mapHomotopyCategory_map_homMk, hE] at hR
  apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hA))).1
  apply (displayedCocone_bijective r hc hr x).injective
  change homMk (displayedCocone r hr) ≫ δ.map (eqToHom (congrArg HomotopyCategory.mk hA) ≫ homMk e) =
    homMk (displayedCocone r hr) ≫ δ.map (eqToHom (congrArg HomotopyCategory.mk hA) ≫
      (restrictedColimitIso i hq hc).hom ≫ homMk b)
  rw [hR, ← Category.assoc (eqToHom _), Functor.map_comp, ← Category.assoc,
    restrictedColimitIso_unit, mapHomotopyCategory_map_homMk]
  exact (comparisonEdge_cocone _).symm

end

end HigherToposTheory.HypercoverDisplayedColimit

namespace HigherToposTheory.DerivedHypercoverColimit

open HypercoverIndex CoherentHypercoverIndex HypercoverInitiality HypercoverDisplayedColimit
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison (coneApex_restrict)
open FilteredDiagonalBaseChange

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

local notation "SplitIndex" => IndexNerve (ObjectClass.split J X)

private abbrev FullBounded :=
  fullSubcategory (IndexNerve (ObjectClass.all J X)) (IsCoded (ObjectClass.all J X))

private abbrev SplitBounded :=
  fullSubcategory (IndexNerve (ObjectClass.split J X)) (IsCoded (ObjectClass.split J X))

private theorem splitInclusion_decode_vertex (a : BoundedSplitHypercover.Index J X) :
    (splitNerveInclusion (J := J) (X := X)).app (op ⦋0⦌)
      (simplicialNerveVertex (complete (decode (ObjectClass.split J X) a))) =
    simplicialNerveVertex (complete (decode (ObjectClass.all J X) a)) := by
  apply (simplicialNerveVertexEquiv _).injective
  rfl

private theorem isCoded_split_iff (v : SplitIndex _⦋0⦌) :
    IsCoded (ObjectClass.split J X) (HomotopyCategory.mk v) ↔
      IsCoded (ObjectClass.all J X) (HomotopyCategory.mk
        ((splitNerveInclusion (J := J) (X := X)).app (op ⦋0⦌) v)) := by
  change (∃ a : BoundedSplitHypercover.Index J X,
    simplicialNerveVertex (complete (decode (ObjectClass.split J X) a)) = v) ↔
    (∃ a : BoundedSplitHypercover.Index J X,
      simplicialNerveVertex (complete (decode (ObjectClass.all J X) a)) =
        (splitNerveInclusion (J := J) (X := X)).app (op ⦋0⦌) v)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (splitInclusion_decode_vertex J X a).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, splitSimplex_injective J X _ ((splitInclusion_decode_vertex J X a).trans ha)⟩

private theorem hasCodedVertices_iff (n : SimplexCategoryᵒᵖ) (v : (SplitIndex).obj n) :
    v ∈ (SplitBounded J X).obj n ↔
      (splitNerveInclusion (J := J) (X := X)).app n v ∈ (FullBounded J X).obj n := by
  constructor
  · intro hv f
    rw [← (splitNerveInclusion (J := J) (X := X)).naturality_apply]
    exact (isCoded_split_iff J X _).1 (hv f)
  · intro hv f
    apply (isCoded_split_iff J X _).2
    rw [(splitNerveInclusion (J := J) (X := X)).naturality_apply]
    exact hv f

private def splitBoundedToFull : (SplitBounded J X : SSet.{u + 1}) ⟶ FullBounded J X :=
  Subcomplex.lift ((SplitBounded J X).ι ≫ splitNerveInclusion) (by
    rintro n _ ⟨v, rfl⟩
    exact (hasCodedVertices_iff J X n v.val).1 v.property)

private theorem splitBoundedToFull_comp :
    splitBoundedToFull J X ≫ (FullBounded J X).ι =
      (SplitBounded J X).ι ≫ splitNerveInclusion :=
  Subcomplex.lift_ι _ _

private def splitBoundedIso : (SplitBounded J X : SSet.{u + 1}) ≅ FullBounded J X := by
  have h : IsIso (splitBoundedToFull J X) := (NatTrans.isIso_iff_isIso_app _).2 fun n =>
    (CategoryTheory.isIso_iff_bijective _).2 ⟨
      fun a b h => Subtype.ext (splitSimplex_injective J X n (congrArg Subtype.val h)),
      fun a => by
        let v := splitSimplex J X n a
        have hv : (splitNerveInclusion (J := J) (X := X)).app n v = a.val := splitSimplex_image J X n a
        let b : (SplitBounded J X : SSet.{u + 1}).obj n :=
          ⟨v, (hasCodedVertices_iff J X n v).2 (hv.symm ▸ a.property)⟩
        exact ⟨b, Subtype.ext hv⟩⟩
  exact asIso (splitBoundedToFull J X)

private theorem splitBoundedIso_inv_comp :
    (splitBoundedIso J X).inv ≫ (SplitBounded J X).ι = boundedToSplit J X := by
  have h : (splitBoundedIso J X).inv ≫ (SplitBounded J X).ι ≫ splitNerveInclusion =
      (FullBounded J X).ι := by
    rw [← splitBoundedToFull_comp, ← Category.assoc]
    change ((splitBoundedIso J X).inv ≫ (splitBoundedIso J X).hom) ≫ _ = _
    rw [Iso.inv_hom_id, Category.id_comp]
  have h' : ((splitBoundedIso J X).inv ≫ (SplitBounded J X).ι) ≫ splitNerveInclusion =
      boundedToSplit J X ≫ splitNerveInclusion := by
    rw [Category.assoc, h, boundedToSplit_comp]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  exact splitSimplex_injective J X n (congrArg (fun f => f.app n v) h')

/-- The projection of the same bounded opposite index to the original split nerve. -/
abbrev boundedSplitProjection : BoundedCoefficientIndex J X ⟶ (SplitIndex).op :=
  (smallOppositeIso J X).hom ≫ SSet.opFunctor.map (smallToSplit J X)

theorem boundedSplitProjection_comp :
    boundedSplitProjection J X ≫ SSet.opFunctor.map splitNerveInclusion = smallOppositeInclusion J X := by
  unfold boundedSplitProjection smallOppositeInclusion
  rw [Category.assoc, ← Functor.map_comp, smallToSplit_comp]

/-- The common bounded opposite index is also cofinal for the original split diagram. -/
theorem boundedSplitProjection_cofinal : IsCofinal (boundedSplitProjection J X) := by
  let e := smallIndexIso (ObjectClass.all J X) ≪≫ (splitBoundedIso J X).symm ≪≫
    (smallIndexIso (ObjectClass.split J X)).symm
  have h : smallToSplit J X = e.hom ≫ smallInclusion (ObjectClass.split J X) := by
    change _ = (((smallIndexIso (ObjectClass.all J X)).hom ≫ (splitBoundedIso J X).inv) ≫
      (smallIndexIso (ObjectClass.split J X)).inv) ≫
        (smallIndexIso (ObjectClass.split J X)).hom ≫ (SplitBounded J X).ι
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, splitBoundedIso_inv_comp, smallToSplit]
  unfold boundedSplitProjection
  rw [h, Functor.map_comp, ← Category.assoc]
  exact ((isCofinal_of_isIso (smallOppositeIso J X).hom).comp
    (isCofinal_of_isIso (SSet.opFunctor.map e.hom))).comp
    (coherent_small_op_cofinal (ObjectClass.split J X))

private theorem split_colimit_restrict_iff
    (q : simplicialRightCone (SplitIndex).op ⟶ spaces.{u}) :
    IsColimitDiagram q ↔
      IsColimitDiagram (simplicialRightConeFunctor.map (boundedSplitProjection J X) ≫ q) :=
  isColimitDiagram_restrict_iff (boundedSplitProjection_cofinal J X) q

/-- The split colimit, with its original apex, compared to the common bounded colimit. -/
def splitToBoundedColimitIso {F : (SplitIndex).op ⟶ spaces.{u}}
    {q : simplicialRightCone (SplitIndex).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = F) (hc : IsColimitDiagram q) :
    HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk ((spaceColimitFunctor (BoundedCoefficientIndex J X)).app (op ⦋0⦌)
        (coconeDiagramVertex (boundedSplitProjection J X ≫ F))) :=
  restrictedColimitIso (boundedSplitProjection J X) hq ((split_colimit_restrict_iff J X q).mp hc)

/-- The original split displayed comparison has an actual colimit and comparison edge.
It reads back at every original vertex, and its class restricts to the common bounded mate. -/
theorem exists_splitDisplayedComparison {F : (SplitIndex).op ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌}
    (H : SSet.Homotopy F (SSet.const x)) :
    let i := boundedSplitProjection J X
    ∃ (q : simplicialRightCone (SplitIndex).op ⟶ spaces.{u})
      (hq : colimitConeDiagram q = F) (hc : IsColimitDiagram q) (d : Edge (colimitConeApex q) x),
      (homMk d = (splitToBoundedColimitIso J X hq hc).hom ≫
        homMk (comparisonEdge (restrictConstantHomotopy i H))) ∧
      (homMk (displayedCocone q hq) ≫ homMk (d.map (diagonalFunctor (SplitIndex).op spaces.{u})) =
        homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (coconeDiagonal_eq_constVertex (SplitIndex).op spaces.{u} x).symm)) ∧
      ∀ j : (SplitIndex).op _⦋0⦌,
        homMk (displayedConeLeg q hq rfl j) ≫ homMk d =
          homMk (SliceClassification.homEdge H j) ≫
            eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) := by
  dsimp only
  let i := boundedSplitProjection J X
  obtain ⟨r, hr, hcol⟩ := exists_colimitDiagram_spaces (i ≫ F)
  obtain ⟨q, hq, hc⟩ :=
    exists_colimitDiagram_of_cofinal_restriction (boundedSplitProjection_cofinal J X) F hr hcol
  obtain ⟨d, hd⟩ := exists_displayedCoconeFactor q hc hq H
  exact ⟨q, hq, hc, d,
    restrictedCoconeFactor_mate i hq ((split_colimit_restrict_iff J X q).mp hc) H d hd,
    hd, cocone_leg_class q hq rfl _ (displayedCocone_edge q hq) H d hd⟩

local notation "FullIndex" => IndexNerve (ObjectClass.all J X)

/-- From the original full colimit to the original split colimit through the common
bounded index and the oriented comparison of its two coefficient diagrams. -/
def fullToSplitColimitIso (K : KanCat.{u})
    {G : (SplitIndex).op ⟶ spaces.{u}}
    (s : HomotopyCategory.mk (coconeDiagramVertex (boundedCoefficientDiagram J X K)) ≅
      HomotopyCategory.mk (coconeDiagramVertex (boundedSplitProjection J X ≫ G)))
    {q : simplicialRightCone (FullIndex).op ⟶ spaces.{u}} {r : simplicialRightCone (SplitIndex).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q)
    (hr : colimitConeDiagram r = G) (hd : IsColimitDiagram r) :
    HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk (colimitConeApex r) :=
  fullToBoundedColimitIso J X K hq hc ≪≫
    (mapHomotopyCategory (spaceColimitFunctor (BoundedCoefficientIndex J X))).mapIso s ≪≫
    (splitToBoundedColimitIso J X hr hd).symm

private theorem exists_transportedMate {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {F G : I ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌}
    (s : HomotopyCategory.mk (coconeDiagramVertex F) ≅ HomotopyCategory.mk (coconeDiagramVertex G))
    (H : SSet.Homotopy G (SSet.const x)) :
    ∃ H' : SSet.Homotopy F (SSet.const x),
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm H') =
        s.hom ≫ homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ∧
      homMk (comparisonEdge H') =
        (mapHomotopyCategory (spaceColimitFunctor I)).map s.hom ≫ homMk (comparisonEdge H) := by
  let : (functorSimplicialSet I spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let A := spaceColimitSectionAdjunction I
  let b := (functorSimplicialSetEdgeEquiv G (SSet.const x)).symm H
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (s.hom ≫ homMk b)
  let H' := functorSimplicialSetEdgeEquiv F (SSet.const x) e
  have hH' : homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm H') =
      s.hom ≫ homMk b := by
    exact (congrArg homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm_apply_apply e)).trans he
  refine ⟨H', hH', ?_⟩
  apply (A.homEquiv (HomotopyCategory.mk (coconeDiagramVertex F)) (HomotopyCategory.mk x)).injective
  have mate {D : I ⟶ spaces.{u}} (P : SSet.Homotopy D (SSet.const x)) :
      A.homEquiv (HomotopyCategory.mk (coconeDiagramVertex D)) (HomotopyCategory.mk x)
        (homMk (comparisonEdge P)) =
        homMk ((functorSimplicialSetEdgeEquiv D (SSet.const x)).symm P) ≫
          eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} x).symm) := by
    erw [Adjunction.homEquiv_unit, colimitAdjunction_unit, mapHomotopyCategory_map_homMk]
    exact comparisonEdge_cocone P
  erw [A.homEquiv_naturality_left, mate, mate, hH', Category.assoc]
  rfl

/-- The fixed full and split comparisons into the same target are represented by actual
edges on their original colimit cones. The isomorphism of their apexes is induced by
the isomorphism of the two coefficient diagrams on the common bounded index. -/
theorem exists_originalFullSplitComparison (K : KanCat.{u})
    {G : (SplitIndex).op ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌}
    (H : SSet.Homotopy G (SSet.const x))
    (s : HomotopyCategory.mk (coconeDiagramVertex (boundedCoefficientDiagram J X K)) ≅
      HomotopyCategory.mk (coconeDiagramVertex (boundedSplitProjection J X ≫ G)))
    {q : simplicialRightCone (FullIndex).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q) :
    let i := smallOppositeInclusion J X
    let r := simplicialRightConeFunctor.map i ≫ q
    let hr := colimitConeDiagram_restrict i q hq
    let B := BoundedCoefficientIndex J X
    let H₀ := restrictConstantHomotopy (boundedSplitProjection J X) H
    ∃ (H' : SSet.Homotopy (boundedCoefficientDiagram J X K) (SSet.const x))
      (e : Edge (colimitConeApex q) x),
      (homMk ((functorSimplicialSetEdgeEquiv _ _).symm H') =
        s.hom ≫ homMk ((functorSimplicialSetEdgeEquiv _ _).symm H₀)) ∧
      (homMk e = (fullToBoundedColimitIso J X K hq hc).hom ≫
        (mapHomotopyCategory (spaceColimitFunctor B)).map s.hom ≫ homMk (comparisonEdge H₀)) ∧
      (homMk (displayedCocone r hr) ≫
        homMk ((e.ofEq (coneApex_restrict i q).symm rfl).map (diagonalFunctor B spaces.{u})) =
        homMk ((functorSimplicialSetEdgeEquiv _ _).symm H') ≫
          eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex B spaces.{u} x).symm)) ∧
      (∀ j : B _⦋0⦌,
        homMk (displayedConeLeg q hq rfl (i.app (op ⦋0⦌) j)) ≫ homMk e =
          homMk (SliceClassification.homEdge H' j) ≫
            eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j))) ∧
      ∃ (r' : simplicialRightCone (SplitIndex).op ⟶ spaces.{u})
        (hr' : colimitConeDiagram r' = G) (hd' : IsColimitDiagram r') (d : Edge (colimitConeApex r') x),
        (homMk (displayedCocone r' hr') ≫ homMk (d.map (diagonalFunctor (SplitIndex).op spaces.{u})) =
          homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (coconeDiagonal_eq_constVertex (SplitIndex).op spaces.{u} x).symm)) ∧
        (∀ j : (SplitIndex).op _⦋0⦌,
          homMk (displayedConeLeg r' hr' rfl j) ≫ homMk d =
            homMk (SliceClassification.homEdge H j) ≫
              eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j))) ∧
        homMk e = (fullToSplitColimitIso J X K s hq hc hr' hd').hom ≫ homMk d := by
  dsimp only
  obtain ⟨H', hH', hMate⟩ := exists_transportedMate s (restrictConstantHomotopy (boundedSplitProjection J X) H)
  obtain ⟨e, he, hFull, hFullLeg⟩ := exists_fullDisplayedComparison J X K hq hc H'
  have he' := he.trans (congrArg ((fullToBoundedColimitIso J X K hq hc).hom ≫ ·) hMate)
  obtain ⟨r, hr, hd, d, hSplitMate, hSplit, hSplitLeg⟩ := exists_splitDisplayedComparison J X H
  refine ⟨H', e, hH', he', hFull, hFullLeg, r, hr, hd, d, hSplit, hSplitLeg, ?_⟩
  rw [he', hSplitMate, fullToSplitColimitIso]
  erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  let jF := fullToBoundedColimitIso J X K hq hc
  let jS := splitToBoundedColimitIso J X hr hd
  let w := (mapHomotopyCategory (spaceColimitFunctor (BoundedCoefficientIndex J X))).map s.hom
  let m := homMk (comparisonEdge (restrictConstantHomotopy (boundedSplitProjection J X) H))
  change jF.hom ≫ w ≫ m = (jF.hom ≫ w ≫ jS.inv) ≫ jS.hom ≫ m
  calc
    _ = jF.hom ≫ w ≫ jS.inv ≫ jS.hom ≫ m :=
      congrArg (fun b => jF.hom ≫ w ≫ b) (jS.inv_hom_id_assoc m).symm
    _ = _ := ((Category.assoc jF.hom (w ≫ jS.inv) (jS.hom ≫ m)).trans
      (congrArg (jF.hom ≫ ·) (Category.assoc w jS.inv (jS.hom ≫ m)))).symm

end

end HigherToposTheory.DerivedHypercoverColimit
