module

public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter3.BicartesianDualClassification
public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
public import HigherToposTheory.Chapter5.SliceAdjunction
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import HigherToposTheory.Chapter6.CategoryValuedSheaves
public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter6.LargeSheafTopoi
public import HigherToposTheory.Chapter6.LimitsInSlices
public import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
public import HigherToposTheory.Chapter6.YonedaPullbackDetection
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter6.LTopCoherentNerve
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.ToposSectionProperties
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Sheaves on `LTop^op` and universal morphisms on mounted `LTop`

This module wires the mounted ∞-category `LTop`
([HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619),
`HigherToposTheory/Chapter6/LTopSubcategory.lean`) and the mounted universe-enlarged geometric
morphisms `LargeUniverseToposSheaves.largeGeometricMorphism`
([HTT Remark 6.3.5.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=645),
`HigherToposTheory/Chapter6/LargeSheafTopoi.lean`) into
`HigherToposTheory/Chapter6/UniversalToposSheafMorphisms.lean` (Hub `#3892`) to formalize:

- [HTT Notation 6.3.5.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=646)
  (April 9, 2017, printed p. 628): the classifying étale slice functors
  `etaleSliceFunctor hX : U(Xᵒᵖ) ⟶ LTop` of `targetEval X : Fun(Δ¹, X) ⟶ X`, the sheaf condition
  `IsLTopSheaf`, the full subcategory `lTopSheaves` (`Shv̂(LTopᵒᵖ) ⊆ Fun(LTop, Ŝ)`), canonical
  independence from the choice of classifier (`isLTopSheaf_iff_of_classifier`), and the left-exact
  restriction functors `lTopSheafRestriction hX : lTopSheaves ⟶ largeSheaves X`.
- [HTT Definition 6.3.5.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
  (April 9, 2017, printed p. 630): the relative Cartesian correspondence over `X ⊗ Δ[1]` for
  `relSlicePhi f : Fun(Δ¹, X) ⟶ X ×_Y Fun(Δ¹, Y)`, the certified classifying base-change natural
  transformation `etaleSliceComparison f` in `LTop` (`classifies_etaleSliceComparison`,
  `areHomotopic_etaleSliceComparison`), the direct-image comparison `lTopDirectImageComparison f`
  (characterized publicly by `lTopDirectImageComparison_h_ι` and
  `uncurry_lTopDirectImageComparison_h_ι`), the adjunct comparison transformation
  `lTopBaseChangeComparison f : f̂^* F_X ⟶ F_Y` certified in the functor quasicategory
  `Fun(lTopSheaves, largeSheaves Y)` (`lTopBaseChangeComparison_adjunct`,
  `areHomotopic_lTopBaseChangeComparison_of_functorCategory_eq`,
  `isPullbackSquare_inducedLTopSquare_iff_of_areHomotopic`), the concrete
  `lTopUniversalMorphismSystem`, and `IsUniversalLTopSheafMorphism`.
- [HTT Remark 6.3.5.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
  (April 9, 2017, printed p. 630): unconditional closure of `IsUniversalLTopSheafMorphism` under
  equivalences (`isUniversalLTopSheafMorphism_of_isEquivalence`,
  `isUniversalLTopSheafMorphism_const`), composition and left cancellation
  (`isUniversalLTopSheafMorphism_comp`, `isUniversalLTopSheafMorphism_left_iff_outer_of_right`,
  `isUniversalLTopSheafMorphism_of_comp_right`), and pullbacks
  (`isUniversalLTopSheafMorphism_of_pullback`, `isUniversalLTopSheafMorphism_of_pullback_vertical`,
  `isPullbackStableArrowClass_universalLTopSheafMorphisms`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.LTopUniversalSheafMorphisms

noncomputable section

/-! ### Pullback isomorphism helpers -/

private def pullbackIsoOfIsoOver {A A' B C : SSet.{v}} {p : A ⟶ B} {p' : A' ⟶ B}
    (e : A ≅ A') (he : e.hom ≫ p' = p) (u : C ⟶ B) :
    pullback p u ≅ pullback p' u where
  hom := pullback.lift (pullback.fst p u ≫ e.hom) (pullback.snd p u)
    (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (pullback.fst p' u ≫ e.inv) (pullback.snd p' u)
    (by rw [Category.assoc, (Iso.inv_comp_eq e).2 he.symm, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[simp]
private theorem pullbackIsoOfIsoOver_hom_fst {A A' B C : SSet.{v}} {p : A ⟶ B} {p' : A' ⟶ B}
    (e : A ≅ A') (he : e.hom ≫ p' = p) (u : C ⟶ B) :
    (pullbackIsoOfIsoOver e he u).hom ≫ pullback.fst p' u = pullback.fst p u ≫ e.hom :=
  pullback.lift_fst _ _ _

@[simp]
private theorem pullbackIsoOfIsoOver_hom_snd {A A' B C : SSet.{v}} {p : A ⟶ B} {p' : A' ⟶ B}
    (e : A ≅ A') (he : e.hom ≫ p' = p) (u : C ⟶ B) :
    (pullbackIsoOfIsoOver e he u).hom ≫ pullback.snd p' u = pullback.snd p u :=
  pullback.lift_snd _ _ _

private def pullbackCompIso {A B C D : SSet.{v}} (p : A ⟶ B) (u : C ⟶ B) (v : D ⟶ C) :
    pullback p (v ≫ u) ≅ pullback (pullback.snd p u) v where
  hom := pullback.lift
    (pullback.lift (pullback.fst p (v ≫ u)) (pullback.snd p (v ≫ u) ≫ v)
      (by rw [Category.assoc, pullback.condition]))
    (pullback.snd p (v ≫ u))
    (pullback.lift_snd _ _ _)
  inv := pullback.lift
    (pullback.fst (pullback.snd p u) v ≫ pullback.fst p u)
    (pullback.snd (pullback.snd p u) v)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp
      · simp [pullback.condition.symm]
    · simp

@[simp]
private theorem pullbackCompIso_hom_fst_fst {A B C D : SSet.{v}} (p : A ⟶ B) (u : C ⟶ B) (v : D ⟶ C) :
    (pullbackCompIso p u v).hom ≫ pullback.fst (pullback.snd p u) v ≫ pullback.fst p u =
      pullback.fst p (v ≫ u) := by
  dsimp only [pullbackCompIso]
  rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]

@[simp]
private theorem pullbackCompIso_hom_snd {A B C D : SSet.{v}} (p : A ⟶ B) (u : C ⟶ B) (v : D ⟶ C) :
    (pullbackCompIso p u v).hom ≫ pullback.snd (pullback.snd p u) v = pullback.snd p (v ≫ u) :=
  pullback.lift_snd _ _ _

@[simp]
private theorem pullbackCompIso_inv_snd {A B C D : SSet.{v}} (p : A ⟶ B) (u : C ⟶ B) (v : D ⟶ C) :
    (pullbackCompIso p u v).inv ≫ pullback.snd p (v ≫ u) = pullback.snd (pullback.snd p u) v :=
  pullback.lift_snd _ _ _

@[simp]
private theorem pullbackCompIso_inv_fst {A B C D : SSet.{v}} (p : A ⟶ B) (u : C ⟶ B) (v : D ⟶ C) :
    (pullbackCompIso p u v).inv ≫ pullback.fst p (v ≫ u) =
      pullback.fst (pullback.snd p u) v ≫ pullback.fst p u :=
  pullback.lift_fst _ _ _

private theorem eqToIso_pullback_hom_fst {A B C : SSet.{v}} (p : A ⟶ B) {u₁ u₂ : C ⟶ B}
    (h : u₁ = u₂) :
    (eqToIso (congrArg (fun u : C ⟶ B ↦ pullback p u) h)).hom ≫ pullback.fst p u₂ =
      pullback.fst p u₁ := by
  subst h; exact Category.id_comp _

private theorem eqToIso_pullback_hom_snd {A B C : SSet.{v}} (p : A ⟶ B) {u₁ u₂ : C ⟶ B}
    (h : u₁ = u₂) :
    (eqToIso (congrArg (fun u : C ⟶ B ↦ pullback p u) h)).hom ≫ pullback.snd p u₂ =
      pullback.snd p u₁ := by
  subst h; exact Category.id_comp _

private theorem fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

set_option backward.isDefEq.respectTransparency false in
private theorem areEquivalentFunctors_associatedRight_of_isoOver
    {E E' S S' : SSet.{v}} {p : E ⟶ S} {p' : E' ⟶ S'}
    {e : (Δ[1] : SSet.{v}) ⟶ S} {e' : (Δ[1] : SSet.{v}) ⟶ S'}
    (hp' : IsCartesianFibration (pullback.snd p' e'))
    (iso : pullback p e ≅ pullback p' e')
    (hiso : iso.hom ≫ pullback.snd p' e' = pullback.snd p e)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    {g' : pullback p' (edgeEndpointPoint e' 1) ⟶ pullback p' (edgeEndpointPoint e' 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    (hg' : (IntervalCorrespondence.ofEdge p' e').IsAssociatedRight g') :
    AreEquivalentFunctors g g' := by
  let : InnerFibration (pullback.snd p' e') := hp'.1
  let : (correspondenceFiber (pullback.snd p' e') 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd p' e') _)
  let : (correspondenceFiber (pullback.snd p' e') 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd p' e') _)
  let : (pullback p' (edgeEndpointPoint e' 0)).Quasicategory :=
    quasicategory_of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p' e' 0).symm
  let : (pullback p' (edgeEndpointPoint e' 1)).Quasicategory :=
    quasicategory_of_iso (SimplicialCorrespondence.edgeEndpointFiberIso p' e' 1).symm
  let φ (i : Fin 2) : pullback p (edgeEndpointPoint e i) ≅ pullback p' (edgeEndpointPoint e' i) :=
    (SimplicialCorrespondence.edgeEndpointFiberIso p e i).symm ≪≫
      pullbackIsoOfIsoOver iso hiso (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≪≫
      SimplicialCorrespondence.edgeEndpointFiberIso p' e' i
  have hφ_incl (i : Fin 2) :
      ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
        pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ iso.hom =
      (φ i).hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e' i).inv ≫
        pullback.fst (pullback.snd p' e') (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    dsimp only [φ]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [pullbackIsoOfIsoOver_hom_fst]
  obtain ⟨G, hG⟩ := hg
  let A := pullback p (edgeEndpointPoint e 1)
  let A' := pullback p' (edgeEndpointPoint e' 1)
  let Ghom : A ⊗ (Δ[1] : SSet.{v}) ⟶ pullback p e := G.hom
  have hGover : Ghom ≫ pullback.snd p e = snd A (Δ[1] : SSet.{v}) := G.over
  have hGsrc : IntervalCorrespondence.intervalFace A 0 ≫ Ghom =
      g ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
        pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := G.atSource
  have hGtgt : IntervalCorrespondence.intervalFace A 1 ≫ Ghom =
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
        pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := G.atTarget
  let H : A' ⊗ (Δ[1] : SSet.{v}) ⟶ pullback p' e' :=
    ((φ 1).inv ▷ (Δ[1] : SSet.{v})) ≫ Ghom ≫ iso.hom
  have hOver : H ≫ pullback.snd p' e' = snd A' (Δ[1] : SSet.{v}) := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, hiso, hGover, whiskerRight_snd]
  have hFace (i : Fin 2) :
      IntervalCorrespondence.intervalFace A' i ≫ ((φ 1).inv ▷ (Δ[1] : SSet.{v})) =
        (φ 1).inv ≫ IntervalCorrespondence.intervalFace A i := by
    unfold IntervalCorrespondence.intervalFace
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp, Category.assoc,
        lift_fst, Category.comp_id]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
  have hgTrans : (IntervalCorrespondence.ofEdge p' e').IsAssociatedRight
      ((φ 1).inv ≫ g ≫ (φ 0).hom) := by
    refine ⟨⟨H, hOver, ?_, ?_⟩, ?_⟩
    · dsimp only [H]
      rw [← Category.assoc, hFace 0, Category.assoc,
        ← Category.assoc (IntervalCorrespondence.intervalFace A 0), hGsrc,
        Category.assoc, Category.assoc,
        ← Category.assoc (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv, hφ_incl 0]
      rfl
    · dsimp only [H]
      rw [← Category.assoc, hFace 1, Category.assoc,
        ← Category.assoc (IntervalCorrespondence.intervalFace A 1), hGtgt, Category.assoc,
        ← Category.assoc (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv, hφ_incl 1,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rfl
    · intro y
      let x : A _⦋0⦌ := (φ 1).inv.app (op ⦋0⦌) y
      have hEdge : lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v})) ≫ H =
          (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ Ghom) ≫ iso.hom := by
        dsimp only [H]
        rw [← Category.assoc, ← Category.assoc]
        congr 1; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
        · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
      rw [hEdge]
      have hSq : IsPullback iso.inv (pullback.snd p' e') (pullback.snd p e) (𝟙 (Δ[1] : SSet.{v})) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← hiso, Iso.inv_hom_id_assoc]⟩
      refine isCartesianEdge_of_isPullback hSq _ ?_
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact hG x
  have hHom : AreHomotopic ((φ 1).inv ≫ g ≫ (φ 0).hom) g' :=
    (IntervalCorrespondence.ofEdge p' e').areHomotopic_of_isAssociatedRight hp' hgTrans hg'
  refine ⟨(φ 1).hom, (φ 0).hom, categoricalEquivalences.of_isIso _,
    categoricalEquivalences.of_isIso _, ?_⟩
  have hL := hHom.comp_left (φ 1).hom
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hL

/-! ### Section 1: Cartesian classifiers factoring through `LTop` -/

section LTopClassifierFactorization

private theorem exists_eq_oppositeOfClassifier_local {S : SSet.{v + 1}}
    (ψ : S ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ χ : S.op ⟶ catInfinity.{v}, oppositeOfClassifier χ = ψ := by
  obtain ⟨χ, hχ⟩ := opEquivalence.functor.map_surjective
    (opFunctorCompOpFunctorIso.hom.app S ≫ ψ ≫ catInfinity.oppositeIso.inv)
  refine ⟨χ, ?_⟩
  unfold oppositeOfClassifier
  have h : opFunctor.map χ =
      opFunctorCompOpFunctorIso.hom.app S ≫ ψ ≫ catInfinity.oppositeIso.inv := hχ
  rw [h, ← Category.assoc, ← Category.assoc]
  have hi : opFunctorCompOpFunctorIso.inv.app S ≫ opFunctorCompOpFunctorIso.hom.app S = 𝟙 S :=
    (opFunctorCompOpFunctorIso.app S).inv_hom_id
  rw [hi, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem exists_largeCartesianClassifier_from_small {E S : SSet.{v}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) :
    ∃ χ : ((SSet.uliftFunctor.{v + 1, v}).obj S).op ⟶ catInfinity.{v},
      ClassifiesLargeCartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map p)
        (oppositeOfClassifier χ) := by
  obtain ⟨ψ, hψ⟩ := exists_classifiesCartesianFibration hp
  obtain ⟨χ, rfl⟩ := exists_eq_oppositeOfClassifier_local ψ
  exact ⟨χ, hψ.classifiesLarge⟩

private theorem surj_opEdgeMap {S : SSet.{v}} (e' : (Δ[1] : SSet.{v}) ⟶ S.op) :
    ∃ e : (Δ[1] : SSet.{v}) ⟶ S, opEdgeMap e = e' := by
  let e : (Δ[1] : SSet.{v}) ⟶ S :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e' ≫ opFunctorCompOpFunctorIso.hom.app S
  refine ⟨e, ?_⟩
  dsimp only [opEdgeMap, e]
  have h1 : (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
      opFunctorCompOpFunctorIso.inv.app Δ[1] := by
    ext ⟨⟨n⟩⟩ x
    apply stdSimplex.ext
    intro i
    change ((x : (Δ[1] : SSet.{v}) _⦋n⦌) i.rev.rev).rev.rev = (x : (Δ[1] : SSet.{v}) _⦋n⦌) i
    rw [Fin.rev_rev, Fin.rev_rev]
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, h1]
  have hnat := opFunctorCompOpFunctorIso.inv.naturality e'
  change opFunctorCompOpFunctorIso.inv.app Δ[1] ≫ opFunctor.map (opFunctor.map e') =
    e' ≫ opFunctorCompOpFunctorIso.inv.app S.op at hnat
  rw [hnat, Category.assoc]
  have hcancel : opFunctorCompOpFunctorIso.inv.app S.op ≫
      opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = 𝟙 S.op := by
    ext ⟨⟨n⟩⟩ x; rfl
  rw [hcancel, Category.comp_id]

/-- A Cartesian fibration `p : X ⟶ S` in `SSet.{u + 2}` whose classifying functor
`χ : Sᵒᵖ ⟶ largeCatInfinity.{u}` satisfies
`ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ)` factors through `LTop.{u}` when every
strict vertex fiber is an ∞-topos and every Cartesian edge pullback preserves `u`-small colimits
and is left exact. -/
theorem factorsThrough_LTop_of_classifiesLargeCartesian
    {X S : SSet.{u + 2}} {p : X ⟶ S} {χ : S.op ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ))
    (hFib : ∀ t : (Δ[0] : SSet.{u + 2}) ⟶ S, IsInfinityTopos.{u, u + 2} (pullback p t))
    (hPull : ∀ (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
      PresheafAmbient.PreservesSmallColimits.{u} g ∧ IsLeftExact g) :
    FactorsThroughSubcategory χ LTop.{u} := by
  rw [factorsThrough_LTop_iff_edge]
  intro e'
  obtain ⟨e, rfl⟩ := surj_opEdgeMap e'
  let : InnerFibration p := hχ.1.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  have hpEdge : IsCartesianFibration (pullback.snd p e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight hpEdge
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      opEdgeMap e ≫ χ = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hEq := hχ.areEquivalentFunctors_edge e hg hF
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 C.2
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 D.2
  obtain ⟨a, b, ha, hb, -⟩ := id hEq
  rw [hF, mem_LTop_catInfinityEdgeOf_iff]
  have hC : IsInfinityTopos.{u, u + 1} C.1 :=
    (isInfinityTopos_ulift_iff C.1).1
      ((isInfinityTopos_iff_of_categoricalEquivalences ha).1 (hFib (edgeEndpointPoint e 1)))
  have hD : IsInfinityTopos.{u, u + 1} D.1 :=
    (isInfinityTopos_ulift_iff D.1).1
      ((isInfinityTopos_iff_of_categoricalEquivalences hb).1 (hFib (edgeEndpointPoint e 0)))
  obtain ⟨hCol, hLex⟩ := hPull e g hg
  refine ⟨hC, hD, ?_, ?_⟩
  · exact (preservesSmallColimits_ulift_iff.{u, u + 1} F).1
      ((hEq.preservesSmallColimits_iff.{u}).1 hCol)
  · have hLexF : IsLeftExact F := (isLeftExact_ulift_iff F).1 (hEq.isLeftExact_iff.1 hLex)
    intro K hK c hc
    exact (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).1 hLexF hK hc

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{v + 1, v} := by
  unfold SSet.uliftFunctor
  infer_instance

private theorem uliftTensor_app_local {A B : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v + 1, v}).obj A).obj d)
    (b : ((SSet.uliftFunctor.{v + 1, v}).obj B).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A B).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} A B) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} A B) d) ⟨a, b⟩)

private theorem ulift_edgeEndpointPoint_local {S : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ S)
    (i : Fin 2) :
    (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (edgeEndpointPoint e i) =
      edgeEndpointPoint ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map e) i := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private def uliftFiberIsoLocal {E S : SSet.{v}} (p : E ⟶ S) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    (SSet.uliftFunctor.{v + 1, v}).obj (pullback p t) ≅
      pullback ((SSet.uliftFunctor.{v + 1, v}).map p)
        ((uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map t) :=
  ((IsPullback.of_hasPullback p t).map SSet.uliftFunctor.{v + 1, v} |>.of_iso
    (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋0⦌) (Iso.refl _)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (Category.id_comp _ |>.symm)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (by simp)).isoPullback

private def uliftEdgePullbackIsoLocal {E S : SSet.{v}} (p : E ⟶ S) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (SSet.uliftFunctor.{v + 1, v}).obj (pullback p e) ≅
      pullback ((SSet.uliftFunctor.{v + 1, v}).map p)
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) :=
  ((IsPullback.of_hasPullback p e).map SSet.uliftFunctor.{v + 1, v} |>.of_iso
    (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋1⦌) (Iso.refl _)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (Category.id_comp _ |>.symm)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (by simp)).isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem ulift_isAssociatedRight_local {E S : SSet.{v}} {p : E ⟶ S}
    (e₀ : (Δ[1] : SSet.{v}) ⟶ S)
    {g₀ : pullback p (edgeEndpointPoint e₀ 1) ⟶ pullback p (edgeEndpointPoint e₀ 0)}
    (hg₀ : (IntervalCorrespondence.ofEdge p e₀).IsAssociatedRight g₀) :
    let U := SSet.uliftFunctor.{v + 1, v}
    let e' := (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ U.map e₀
    let φ (i : Fin 2) : U.obj (pullback p (edgeEndpointPoint e₀ i)) ≅
        pullback (U.map p) (edgeEndpointPoint e' i) :=
      uliftFiberIsoLocal p (edgeEndpointPoint e₀ i) ≪≫
        eqToIso (congrArg (fun t : (Δ[0] : SSet.{v + 1}) ⟶ U.obj S ↦ pullback (U.map p) t)
          (ulift_edgeEndpointPoint_local e₀ i))
    (IntervalCorrespondence.ofEdge (U.map p) e').IsAssociatedRight
      ((φ 1).inv ≫ U.map g₀ ≫ (φ 0).hom) := by
  intro U e' φ
  obtain ⟨G, hG⟩ := hg₀
  let A := pullback p (edgeEndpointPoint e₀ 1)
  let A' := pullback (U.map p) (edgeEndpointPoint e' 1)
  let Ghom : A ⊗ (Δ[1] : SSet.{v}) ⟶ pullback p e₀ := G.hom
  have hGover : Ghom ≫ pullback.snd p e₀ = snd A (Δ[1] : SSet.{v}) := G.over
  have hGsrc : IntervalCorrespondence.intervalFace A 0 ≫ Ghom =
      g₀ ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p e₀ 0).inv ≫
        pullback.fst (pullback.snd p e₀) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := G.atSource
  have hGtgt : IntervalCorrespondence.intervalFace A 1 ≫ Ghom =
      (SimplicialCorrespondence.edgeEndpointFiberIso p e₀ 1).inv ≫
        pullback.fst (pullback.snd p e₀) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := G.atTarget
  let μ : U.obj A ⊗ U.obj (Δ[1] : SSet.{v}) ⟶ U.obj (A ⊗ (Δ[1] : SSet.{v})) :=
    Functor.LaxMonoidal.μ U A (Δ[1] : SSet.{v})
  let H : A' ⊗ (Δ[1] : SSet.{v + 1}) ⟶ pullback (U.map p) e' :=
    ((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ ≫ U.map Ghom ≫
      (uliftEdgePullbackIsoLocal p e₀).hom
  have hOver : H ≫ pullback.snd (U.map p) e' = snd A' (Δ[1] : SSet.{v + 1}) := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, Category.assoc,
      show (uliftEdgePullbackIsoLocal p e₀).hom ≫ pullback.snd (U.map p) e' =
        U.map (pullback.snd p e₀) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom from
        IsPullback.isoPullback_hom_snd _,
      ← Category.assoc (U.map Ghom), ← U.map_comp, hGover]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
    change (uliftStdIso.{v, v + 1} ⦋1⦌).hom.app d
      ((U.map (snd A (Δ[1] : SSet.{v}))).app d
        (μ.app d ⟨(φ 1).inv.app d a, (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d t⟩)) = t
    rw [uliftTensor_app_local]
    change ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom).app d t = t
    rw [Iso.inv_hom_id]; rfl
  have hFace (i : Fin 2) :
      IntervalCorrespondence.intervalFace A' i ≫
          (((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ) =
        (φ 1).inv ≫ U.map (IntervalCorrespondence.intervalFace A i) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    change μ.app d ⟨(φ 1).inv.app d a, (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d
      ((SSet.const (stdSimplex.obj₀Equiv.symm i) : A' ⟶ Δ[1]).app d a)⟩ = _
    rw [uliftTensor_app_local]
    apply ULift.ext; apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
  have hIncl (i : Fin 2) :
      U.map ((SimplicialCorrespondence.edgeEndpointFiberIso p e₀ i).inv ≫
          pullback.fst (pullback.snd p e₀) _) ≫ (uliftEdgePullbackIsoLocal p e₀).hom =
        (φ i).hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (U.map p) e' i).inv ≫
          pullback.fst (pullback.snd (U.map p) e') _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, show (uliftEdgePullbackIsoLocal p e₀).hom ≫ pullback.fst (U.map p) e' =
          U.map (pullback.fst p e₀) from IsPullback.isoPullback_hom_fst _,
        ← U.map_comp, Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
        ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      dsimp only [φ]
      rw [Iso.trans_hom, Category.assoc,
        eqToIso_pullback_hom_fst (U.map p) (ulift_edgeEndpointPoint_local e₀ i)]
      exact (IsPullback.isoPullback_hom_fst _).symm
    · rw [Category.assoc, show (uliftEdgePullbackIsoLocal p e₀).hom ≫ pullback.snd (U.map p) e' =
          U.map (pullback.snd p e₀) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom from
          IsPullback.isoPullback_hom_snd _,
        ← Category.assoc, ← U.map_comp, Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
  refine ⟨⟨H, hOver, ?_, ?_⟩, ?_⟩
  · dsimp only [H]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc (IntervalCorrespondence.intervalFace A' 0), hFace 0, Category.assoc,
      Category.assoc, ← U.map_comp_assoc, hGsrc, U.map_comp, Category.assoc, Category.assoc]
    exact congrArg ((φ 1).inv ≫ U.map g₀ ≫ ·) (hIncl 0)
  · dsimp only [H]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc (IntervalCorrespondence.intervalFace A' 1), hFace 1, Category.assoc,
      Category.assoc, ← U.map_comp_assoc, hGtgt]
    have h1 := hIncl 1
    change U.map ((SimplicialCorrespondence.edgeEndpointFiberIso p e₀ 1).inv ≫
        pullback.fst (pullback.snd p e₀) _) ≫ (uliftEdgePullbackIsoLocal p e₀).hom =
      (φ 1).hom ≫ (IntervalCorrespondence.ofEdge (U.map p) e').targetInclusion at h1
    rw [h1, Iso.inv_hom_id_assoc]
  · intro x
    let x₀ : A _⦋0⦌ := ((φ 1).inv.app (op ⦋0⦌) x).down
    have hEdge : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v + 1})) ≫ H =
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
          U.map (lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{v})) ≫ Ghom)) ≫
          (uliftEdgePullbackIsoLocal p e₀).hom := by
      dsimp only [H]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, U.map_comp, ← Category.assoc]
      congr 1; congr 1
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      change μ.app d ⟨(φ 1).inv.app d ((SSet.const x).app d s),
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d s⟩ = _
      rw [uliftTensor_app_local]
      apply ULift.ext; apply Prod.ext
      · change ((φ 1).inv.app d ((SSet.const x).app d s)).down =
          (SSet.const x₀).app d ((uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d s).down
        have hnat := ConcreteCategory.congr_hom
          (NatTrans.congr_app (SSet.const_comp x (φ 1).inv) d) s
        exact congrArg ULift.down hnat
      · rfl
    rw [hEdge]
    have hCartU : IsCartesianEdge (U.map (pullback.snd p e₀))
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
          U.map (lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{v})) ≫ G.hom)) :=
      isCartesianEdge_uliftFunctor_map (hG x₀)
    have hPullIso : IsPullback (uliftEdgePullbackIsoLocal p e₀).inv
        (pullback.snd (U.map p) e') (U.map (pullback.snd p e₀))
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      have hsnd : (uliftEdgePullbackIsoLocal p e₀).hom ≫ pullback.snd (U.map p) e' =
          U.map (pullback.snd p e₀) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom :=
        IsPullback.isoPullback_hom_snd _
      rw [Iso.inv_comp_eq, ← Category.assoc, hsnd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine isCartesianEdge_of_isPullback hPullIso _ ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hCartU

/-- Lift a small Cartesian fibration `p : E ⟶ S` in `SSet.{u + 1}` whose fibers are ∞-topoi and
whose edge pullback functors are `LTop`-morphisms to a classifying functor
`χ : (U S)ᵒᵖ ⟶ LTop.{u}`. -/
theorem exists_LTop_classifier_of_small {E S : SSet.{u + 1}} {p : E ⟶ S}
    (hp : IsCartesianFibration p)
    (hFib : ∀ s : (Δ[0] : SSet.{u + 1}) ⟶ S, IsInfinityTopos.{u, u + 1} (pullback p s))
    (hPull : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g → IsLTopMorphism.{u} g) :
    ∃ χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ (LTop.{u} : SSet.{u + 2}),
      ClassifiesLargeCartesianFibration ((SSet.uliftFunctor.{u + 2, u + 1}).map p)
        (oppositeOfClassifier (χ ≫ LTop.{u}.ι)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, u + 2}
  obtain ⟨χ₀, hχ₀⟩ := exists_largeCartesianClassifier_from_small hp
  have hFac : FactorsThroughSubcategory χ₀ LTop.{u} := by
    refine factorsThrough_LTop_of_classifiesLargeCartesian hχ₀ (fun t ↦ ?_) (fun e g hg ↦ ?_)
    · let s : (Δ[0] : SSet.{u + 1}) ⟶ S := ff.preimage ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom ≫ t)
      have hs : (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ U.map s = t := by
        dsimp only [s]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
      let : InnerFibration p := hp.innerFibration
      let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
      let : (U.obj (pullback p s)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
      let : InnerFibration (U.map p) := hχ₀.1.innerFibration
      let : (pullback (U.map p) t).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (U.map p) t)
      have hTop : IsInfinityTopos.{u, u + 2} (U.obj (pullback p s)) :=
        (isInfinityTopos_ulift_iff (pullback p s)).2 (hFib s)
      let iso : U.obj (pullback p s) ≅ pullback (U.map p) t :=
        uliftFiberIsoLocal p s ≪≫ eqToIso (congrArg (fun k ↦ pullback (U.map p) k) hs)
      exact (isInfinityTopos_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso iso.hom)).1 hTop
    · let e₀ : (Δ[1] : SSet.{u + 1}) ⟶ S := ff.preimage ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ≫ e)
      have he₀ : (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map e₀ = e := by
        dsimp only [e₀]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
      let : InnerFibration p := hp.innerFibration
      let : (pullback p (edgeEndpointPoint e₀ 1)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p _)
      let : (pullback p (edgeEndpointPoint e₀ 0)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p _)
      have hpEdge₀ : IsCartesianFibration (pullback.snd p e₀) :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e₀) hp
      obtain ⟨g₀, hg₀⟩ := (IntervalCorrespondence.ofEdge p e₀).exists_isAssociatedRight hpEdge₀
      have hg₀M : IsLTopMorphism.{u} g₀ := hPull e₀ g₀ hg₀
      have hFib1 : IsInfinityTopos.{u, u + 1} (pullback p (edgeEndpointPoint e₀ 1)) :=
        hFib (edgeEndpointPoint e₀ 1)
      have hLex₀ : IsLeftExact g₀ :=
        (isLeftExact_iff_preservesFiniteLimits hFib1.exists_finiteLimitDiagram g₀).2
          fun K hK c hc ↦ hg₀M.2 K c hc
      have hMain : ∀ (e1 : (Δ[1] : SSet.{u + 2}) ⟶ U.obj S)
          (he1 : (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map e₀ = e1)
          (g1 : pullback (U.map p) (edgeEndpointPoint e1 1) ⟶
            pullback (U.map p) (edgeEndpointPoint e1 0)),
          (IntervalCorrespondence.ofEdge (U.map p) e1).IsAssociatedRight g1 →
          PresheafAmbient.PreservesSmallColimits.{u} g1 ∧ IsLeftExact g1 := by
        rintro _ rfl g1 hg1
        let e' := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map e₀
        let φ (i : Fin 2) : U.obj (pullback p (edgeEndpointPoint e₀ i)) ≅
            pullback (U.map p) (edgeEndpointPoint e' i) :=
          uliftFiberIsoLocal p (edgeEndpointPoint e₀ i) ≪≫
            eqToIso (congrArg (fun t ↦ pullback (U.map p) t) (ulift_edgeEndpointPoint_local e₀ i))
        let g' := (φ 1).inv ≫ U.map g₀ ≫ (φ 0).hom
        have hg' := ulift_isAssociatedRight_local e₀ hg₀
        let : InnerFibration (U.map p) := hχ₀.1.innerFibration
        let : (pullback (U.map p) (edgeEndpointPoint e' 1)).Quasicategory :=
          quasicategory_of_innerFibration (pullback.snd (U.map p) _)
        let : (pullback (U.map p) (edgeEndpointPoint e' 0)).Quasicategory :=
          quasicategory_of_innerFibration (pullback.snd (U.map p) _)
        let : (U.obj (pullback p (edgeEndpointPoint e₀ 1))).Quasicategory :=
          (quasicategory_ulift_iff _).2 inferInstance
        let : (U.obj (pullback p (edgeEndpointPoint e₀ 0))).Quasicategory :=
          (quasicategory_ulift_iff _).2 inferInstance
        have hHom : AreHomotopic g1 g' :=
          (IntervalCorrespondence.ofEdge (U.map p) e').areHomotopic_of_isAssociatedRight
            (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (U.map p) e') hχ₀.1)
            hg1 hg'
        have hEqG : AreEquivalentFunctors g' (U.map g₀) :=
          AreEquivalentFunctors.of_iso (φ 1).symm (φ 0).symm (by dsimp only [g']; simp)
        have hColG' : PresheafAmbient.PreservesSmallColimits.{u} g' :=
          (hEqG.preservesSmallColimits_iff.{u}).2
            ((preservesSmallColimits_ulift_iff.{u, u + 1} g₀).2 hg₀M.1)
        have hLexG' : IsLeftExact g' :=
          hEqG.isLeftExact_iff.2 ((isLeftExact_ulift_iff g₀).2 hLex₀)
        exact ⟨(preservesSmallColimits_iff_of_areHomotopic hHom).2 hColG',
          isLeftExact_of_areHomotopic_of_finiteLimits
            ((isInfinityTopos_iff_of_categoricalEquivalences
              (categoricalEquivalences.of_isIso (φ 1).hom)).1
              ((isInfinityTopos_ulift_iff _).2 hFib1)).admitsFiniteColimits_op hHom.symm hLexG'⟩
      exact hMain e he₀ g hg
  obtain ⟨χ, rfl⟩ := hFac
  exact ⟨χ, hχ₀⟩

/-- Two `LTop`-valued classifiers of the same Cartesian fibration are homotopic inside `LTop.{u}`. -/
theorem areHomotopic_LTop_classifiers {E S : SSet.{u + 2}} {p : E ⟶ S}
    {χ₀ χ₁ : S.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (h₀ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier (χ₀ ≫ LTop.{u}.ι)))
    (h₁ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier (χ₁ ≫ LTop.{u}.ι))) :
    AreHomotopic χ₀ χ₁ :=
  areHomotopic_of_comp_LTop_ι (areHomotopic_oppositeOfClassifier_iff.1 (h₀.areHomotopic h₁))

end LTopClassifierFactorization

/-! ### Section 2: Relative Cartesian correspondence over `S ⊗ Δ[1]` -/

section RelativeCorrespondence

variable {S E₀ E₁ : SSet.{v}} {p₀ : E₀ ⟶ S} {p₁ : E₁ ⟶ S} (Φ : E₁ ⟶ E₀)

/-- The projection `(totalOver Φ).left ⟶ S ⊗ Δ[1]` for a morphism `Φ : E₁ ⟶ E₀` over `S`. -/
@[expose] def relCorrProj (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) :
    (totalOver Φ).left ⟶ S ⊗ (Δ[1] : SSet.{v}) :=
  lift ((probeEquiv Φ (totalOver Φ) (𝟙 _)).base ≫ p₀) (totalOver Φ).hom

@[reassoc (attr := simp)]
theorem relCorrProj_fst (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) :
    relCorrProj p₀ Φ ≫ fst S (Δ[1] : SSet.{v}) = (probeEquiv Φ (totalOver Φ) (𝟙 _)).base ≫ p₀ :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem relCorrProj_snd (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) :
    relCorrProj p₀ Φ ≫ snd S (Δ[1] : SSet.{v}) = (totalOver Φ).hom :=
  lift_snd _ _

private abbrev colorLocal (K : SSet.{v}) (i : Fin 2) : K ⟶ (Δ[1] : SSet.{v}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private theorem colored_one_local (K : SSet.{v}) :
    colored (Over.mk (colorLocal K 1)) = ⊤ := by
  ext ⟨⟨n⟩⟩ z
  change (colorLocal K 1).app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌) ↔ True
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton]
  exact iff_true_intro fun _ ↦ rfl

private def coloredTopLocal {A : Over (Δ[1] : SSet.{v})} (h : colored A = ⊤) :
    (colored A : SSet.{v}) ≅ A.left :=
  Subcomplex.eqToIso h ≪≫ Subcomplex.topIso A.left

private theorem coloredTopLocal_hom {A : Over (Δ[1] : SSet.{v})} (h : colored A = ⊤) :
    (coloredTopLocal h).hom = (colored A).ι := rfl

private theorem coloredMap_isIso_of_le_local {A : SSet.{v}} (H : A.Subcomplex)
    (b : A ⟶ (Δ[1] : SSet.{v})) (h : colored (Over.mk b) ≤ H) :
    IsIso (coloredMap (diagramOver H.ι b)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro d
  apply (isIso_iff_bijective _).2
  have hcomp := NatTrans.congr_app (coloredMap_ι (diagramOver H.ι b)) d
  constructor
  · intro x y eq
    have hx := ConcreteCategory.congr_hom hcomp x
    have hy := ConcreteCategory.congr_hom hcomp y
    change ((colored (Over.mk b)).ι.app d) ((coloredMap (diagramOver H.ι b)).app d x) =
      (H.ι.app d) ((colored (Over.mk (H.ι ≫ b))).ι.app d x) at hx
    change ((colored (Over.mk b)).ι.app d) ((coloredMap (diagramOver H.ι b)).app d y) =
      (H.ι.app d) ((colored (Over.mk (H.ι ≫ b))).ι.app d y) at hy
    rw [eq] at hx
    exact Subtype.ext (Subtype.ext (hx.symm.trans hy))
  · intro y
    let x : (colored (Over.mk (H.ι ≫ b)) : SSet.{v}).obj d := ⟨⟨y.val, h d y.property⟩, y.property⟩
    have hx := ConcreteCategory.congr_hom hcomp x
    change ((coloredMap (diagramOver H.ι b)).app d x).val = y.val at hx
    exact ⟨x, Subtype.ext hx⟩

private theorem simplex_app_apply_local {m n : ℕ} (b : (Δ[n] : SSet.{v}) ⟶ Δ[1])
    (x : (Δ[n] : SSet.{v}) _⦋m⦌) (j : Fin (m + 1)) :
    (b.app (op ⦋m⦌) x) j = (SSet.yonedaEquiv b) (x j) := by
  have h := stdSimplex.map_objEquiv_op_apply (SSet.yonedaEquiv b) x
  rw [Equiv.symm_apply_apply] at h
  rw [← h]; rfl

private theorem colored_simplex_le_horn_local {n : ℕ} (b : (Δ[n] : SSet.{v}) ⟶ Δ[1])
    (i : Fin (n + 1)) (hi : i ≠ 0) (hb : (SSet.yonedaEquiv b) 0 = 0) :
    colored (Over.mk b) ≤ horn n i := by
  rintro ⟨⟨m⟩⟩ (x : (Δ[n] : SSet.{v}) _⦋m⦌) hx
  rw [mem_horn_iff_notMem_range]
  refine ⟨0, hi.symm, ?_⟩
  rintro ⟨k, hk⟩
  change b.app (op ⦋m⦌) x ∈ final.obj (op ⦋m⦌) at hx
  have h1 := (stdSimplex.mem_face_iff _ _).1 hx k
  rw [simplex_app_apply_local] at h1
  change x k = 0 at hk
  rw [hk, hb] at h1
  exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) h1

private theorem simplex_zero_or_one_local {n : ℕ} (b : (Δ[n] : SSet.{v}) ⟶ Δ[1]) :
    (SSet.yonedaEquiv b) 0 = 0 ∨ b = colorLocal (Δ[n] : SSet.{v}) 1 := by
  by_cases hb : (SSet.yonedaEquiv b) 0 = 0
  · exact Or.inl hb
  · right
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    have h1 : (SSet.yonedaEquiv b) 0 = 1 := Fin.eq_one_of_ne_zero _ hb
    have hi := stdSimplex.monotone_apply (SSet.yonedaEquiv b) (Fin.zero_le i)
    have hc : (SSet.yonedaEquiv (colorLocal (Δ[n] : SSet.{v}) 1)) i = 1 := rfl
    rw [hc]
    change (SSet.yonedaEquiv b) 0 ≤ (SSet.yonedaEquiv b) i at hi
    rw [h1] at hi
    exact (Fin.le_last _).antisymm hi

private theorem intervalEdge_cases_local (c : (Δ[1] : SSet.{v}) ⟶ Δ[1]) :
    c = colorLocal Δ[1] 0 ∨ c = 𝟙 Δ[1] ∨ c = colorLocal Δ[1] 1 := by
  let f := SSet.yonedaEquiv c
  have h01 : f 0 ≤ f 1 := stdSimplex.monotone_apply f (by decide)
  by_cases h0 : f 0 = 0
  · by_cases h1 : f 1 = 0
    · left
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i
      fin_cases i; exact h0; exact h1
    · right; left
      have h1' : f 1 = 1 := Fin.eq_one_of_ne_zero _ h1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i
      fin_cases i; exact h0; exact h1'
  · right; right
    have h0' : f 0 = 1 := Fin.eq_one_of_ne_zero _ h0
    have h1' : f 1 = 1 := (Fin.le_last _).antisymm (le_trans (le_of_eq h0'.symm) h01)
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i
    fin_cases i; exact h0'; exact h1'

private theorem probe_base_comp_p₀ {A : Over (Δ[1] : SSet.{v})} (f : A ⟶ totalOver Φ) :
    (probeEquiv Φ A f).base ≫ p₀ = f.left ≫ relCorrProj p₀ Φ ≫ fst S (Δ[1] : SSet.{v}) := by
  rw [relCorrProj_fst, ← Category.assoc]
  have h := probeEquiv_precomp_base Φ f (𝟙 (totalOver Φ))
  rw [Category.comp_id] at h
  rw [h]

private def oneLabelLocal {A : Over (Δ[1] : SSet.{v})} (hA : colored A = ⊤) (s : A ⟶ totalOver Φ) :
    A.left ⟶ E₁ :=
  (coloredTopLocal hA).inv ≫ (probeEquiv Φ A s).label

private theorem oneLabelLocal_comp_Φ {A : Over (Δ[1] : SSet.{v})} (hA : colored A = ⊤)
    (s : A ⟶ totalOver Φ) :
    oneLabelLocal Φ hA s ≫ Φ = (probeEquiv Φ A s).base := by
  rw [oneLabelLocal, Category.assoc, ← (probeEquiv Φ A s).comm, ← coloredTopLocal_hom hA,
    Iso.inv_hom_id_assoc]

private theorem oneLabelLocal_precomp {A B : Over (Δ[1] : SSet.{v})} (a : A ⟶ B)
    (hA : colored A = ⊤) (hB : colored B = ⊤) (s : B ⟶ totalOver Φ) :
    oneLabelLocal Φ hA (a ≫ s) = a.left ≫ oneLabelLocal Φ hB s := by
  have : IsIso (colored A).ι := by rw [← coloredTopLocal_hom hA]; infer_instance
  apply (cancel_epi (colored A).ι).1
  rw [oneLabelLocal, ← coloredTopLocal_hom hA, Iso.hom_inv_id_assoc,
    probeEquiv_precomp_label, oneLabelLocal, coloredTopLocal_hom hA, ← coloredMap_ι_assoc,
    ← coloredTopLocal_hom hB, Iso.hom_inv_id_assoc]

private theorem hasLift_relCorrProj_of_probe {A B : SSet.{v}} {i : A ⟶ B}
    {f : A ⟶ (totalOver Φ).left} {g : B ⟶ S ⊗ (Δ[1] : SSet.{v})}
    (sq : CommSq f i (relCorrProj p₀ Φ) g)
    (t : Over.mk (g ≫ snd S Δ[1]) ⟶ totalOver Φ)
    (ht_left : diagramOver i (g ≫ snd S Δ[1]) ≫ t =
      Over.homMk f (by
        change f ≫ (totalOver Φ).hom = i ≫ g ≫ snd S Δ[1]
        rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, sq.w, Category.assoc]))
    (ht_base : (probeEquiv Φ (Over.mk (g ≫ snd S Δ[1])) t).base ≫ p₀ = g ≫ fst S Δ[1]) :
    sq.HasLift := by
  refine CommSq.HasLift.mk' ⟨t.left, congrArg Over.Hom.left ht_left, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, relCorrProj_fst]
    exact (probe_base_comp_p₀ Φ t).symm.trans ht_base
  · rw [Category.assoc, relCorrProj_snd]
    exact Over.w t

/-- The relative correspondence projection `relCorrProj p₀ Φ : (totalOver Φ).left ⟶ S ⊗ Δ[1]` is
an inner fibration whenever `p₀` and `p₁` are inner fibrations and `Φ ≫ p₀ = p₁`. -/
theorem innerFibration_relCorrProj [InnerFibration p₀] [InnerFibration p₁]
    (hΦ : Φ ≫ p₀ = p₁) : InnerFibration (relCorrProj p₀ Φ) := by
  constructor
  intro A B a ha
  obtain @⟨n, k, hk, hn⟩ := ha
  constructor
  intro f g sq
  let j := (horn (n + 2) k : (Δ[n + 2] : SSet.{v}).Subcomplex).ι
  let bS : (Δ[n + 2] : SSet.{v}) ⟶ S := g ≫ fst S Δ[1]
  let bI : (Δ[n + 2] : SSet.{v}) ⟶ Δ[1] := g ≫ snd S Δ[1]
  let s : Over.mk (j ≫ bI) ⟶ totalOver Φ :=
    Over.homMk f (by
      change f ≫ (totalOver Φ).hom = j ≫ g ≫ snd S Δ[1]
      rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, sq.w, Category.assoc])
  let aMap := diagramOver j bI
  rcases simplex_zero_or_one_local bI with h0 | h1
  · let : IsIso (coloredMap aMap) :=
      coloredMap_isIso_of_le_local _ bI (colored_simplex_le_horn_local bI k (ne_of_gt hk) h0)
    let c := (probeEquiv Φ (Over.mk (j ≫ bI)) s).base
    have hsq₀ : CommSq c j p₀ bS := ⟨by
      have h := probe_base_comp_p₀ (p₀ := p₀) Φ s
      rw [h]
      change f ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] = j ≫ g ≫ fst S Δ[1]
      rw [← Category.assoc, sq.w, Category.assoc]⟩
    have hLift₀ : HasLiftingProperty j p₀ :=
      ((innerFibration_iff p₀).1 inferInstance) _ (innerHornInclusions.intro k hk hn)
    obtain ⟨l₀⟩ := (hLift₀.sq_hasLift hsq₀).exists_lift
    let lbl := inv (coloredMap aMap) ≫ (probeEquiv Φ (Over.mk (j ≫ bI)) s).label
    have hcomm : (colored (Over.mk bI)).ι ≫ l₀.l = lbl ≫ Φ := by
      apply (cancel_epi (coloredMap aMap)).1
      calc coloredMap aMap ≫ (colored (Over.mk bI)).ι ≫ l₀.l
          = (colored (Over.mk (j ≫ bI))).ι ≫ j ≫ l₀.l := coloredMap_ι_assoc _ _
        _ = (probeEquiv Φ (Over.mk (j ≫ bI)) s).label ≫ Φ := by
            rw [l₀.fac_left, (probeEquiv Φ (Over.mk (j ≫ bI)) s).comm]
        _ = coloredMap aMap ≫ lbl ≫ Φ := by simp [lbl]
    let t : Over.mk bI ⟶ totalOver Φ := (probeEquiv Φ (Over.mk bI)).symm ⟨l₀.l, lbl, hcomm⟩
    have ht : probeEquiv Φ (Over.mk bI) t = ⟨l₀.l, lbl, hcomm⟩ := Equiv.apply_symm_apply _ _
    refine hasLift_relCorrProj_of_probe Φ sq t (probeEquiv_ext Φ ?_ ?_) ?_
    · rw [probeEquiv_precomp_base, ht]; exact l₀.fac_left
    · rw [probeEquiv_precomp_label, ht]; exact IsIso.hom_inv_id_assoc _ _
    · rw [ht]; exact l₀.fac_right
  · have hA : colored (Over.mk (j ≫ bI)) = ⊤ := by
      rw [h1]; exact colored_one_local (Λ[n + 2, k] : SSet.{v})
    let q := oneLabelLocal Φ hA s
    have hsq₁ : CommSq q j p₁ bS := ⟨by
      calc q ≫ p₁ = oneLabelLocal Φ hA s ≫ (Φ ≫ p₀) := by rw [hΦ]
        _ = (oneLabelLocal Φ hA s ≫ Φ) ≫ p₀ := (Category.assoc _ _ _).symm
        _ = (probeEquiv Φ _ s).base ≫ p₀ := by rw [oneLabelLocal_comp_Φ]
        _ = f ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] := probe_base_comp_p₀ Φ s
        _ = j ≫ bS := by rw [← Category.assoc, sq.w, Category.assoc]⟩
    have hLift₁ : HasLiftingProperty j p₁ :=
      ((innerFibration_iff p₁).1 inferInstance) _ (innerHornInclusions.intro k hk hn)
    obtain ⟨l₁⟩ := (hLift₁.sq_hasLift hsq₁).exists_lift
    let t : Over.mk bI ⟶ totalOver Φ :=
      (probeEquiv Φ (Over.mk bI)).symm ⟨l₁.l ≫ Φ, (colored (Over.mk bI)).ι ≫ l₁.l,
        (Category.assoc _ _ _).symm⟩
    have ht : probeEquiv Φ (Over.mk bI) t =
        ⟨l₁.l ≫ Φ, (colored (Over.mk bI)).ι ≫ l₁.l, (Category.assoc _ _ _).symm⟩ :=
      Equiv.apply_symm_apply _ _
    have hl : (colored (Over.mk (j ≫ bI))).ι ≫ j ≫ l₁.l =
        (probeEquiv Φ (Over.mk (j ≫ bI)) s).label := by
      rw [l₁.fac_left]
      dsimp only [q, oneLabelLocal]
      rw [← coloredTopLocal_hom hA, Iso.hom_inv_id_assoc]
    refine hasLift_relCorrProj_of_probe Φ sq t (probeEquiv_ext Φ ?_ ?_) ?_
    · rw [probeEquiv_precomp_base, ht]
      change j ≫ l₁.l ≫ Φ = _
      rw [← Category.assoc, l₁.fac_left]
      exact oneLabelLocal_comp_Φ Φ hA s
    · rw [probeEquiv_precomp_label, ht]
      exact (coloredMap_ι_assoc aMap l₁.l).trans hl
    · rw [ht, Category.assoc, hΦ]
      exact l₁.fac_right

private theorem isCartesianEdge_relCorrProj (hΦ : Φ ≫ p₀ = p₁) {c : (Δ[1] : SSet.{v}) ⟶ Δ[1]}
    (E : Over.mk c ⟶ totalOver Φ)
    (hC : IsCartesianEdge p₀ (probeEquiv Φ (Over.mk c) E).base)
    (hD : ∀ h : colored (Over.mk c) = ⊤, IsCartesianEdge p₁ (oneLabelLocal Φ h E)) :
    IsCartesianEdge (relCorrProj p₀ Φ) E.left := by
  rw [HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n f g sq hEdge
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let bS := g ≫ fst S Δ[1]
  let bI := g ≫ snd S Δ[1]
  let s : Over.mk (j ≫ bI) ⟶ totalOver Φ :=
    Over.homMk f (by
      change f ≫ (totalOver Φ).hom = j ≫ g ≫ snd S Δ[1]
      rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, sq.w, Category.assoc])
  let aMap := diagramOver j bI
  let e := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{v} n
  have he : e ≫ j ≫ bI = c := by
    have hsnd : f ≫ (totalOver Φ).hom = j ≫ bI := by
      rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, sq.w, Category.assoc]
    rw [← hsnd, ← Category.assoc, hEdge]
    exact Over.w E
  let edgeIn : Over.mk c ⟶ Over.mk (j ≫ bI) := Over.homMk e he
  have hs : edgeIn ≫ s = E := Over.OverMorphism.ext hEdge
  rcases simplex_zero_or_one_local bI with h0 | h1
  · have hLast : Fin.last (0 + n + 2) ≠ 0 := by
      intro hz; have := congrArg Fin.val hz; simp at this
    let : IsIso (coloredMap aMap) :=
      coloredMap_isIso_of_le_local _ bI (colored_simplex_le_horn_local bI _ hLast h0)
    let baseSq : CommSq (probeEquiv Φ _ s).base j p₀ bS := ⟨by
      rw [probe_base_comp_p₀]
      change f ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] = j ≫ g ≫ fst S Δ[1]
      rw [← Category.assoc, sq.w, Category.assoc]⟩
    have hb : e ≫ (probeEquiv Φ _ s).base = (probeEquiv Φ _ E).base :=
      (probeEquiv_precomp_base Φ edgeIn s).symm.trans
        (congrArg (fun k ↦ (probeEquiv Φ _ k).base) hs)
    obtain ⟨l₀⟩ := ((HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn p₀ _).1
      hC n baseSq hb).exists_lift
    let lbl := inv (coloredMap aMap) ≫ (probeEquiv Φ _ s).label
    have hcomm : (colored (Over.mk bI)).ι ≫ l₀.l = lbl ≫ Φ := by
      apply (cancel_epi (coloredMap aMap)).1
      calc coloredMap aMap ≫ (colored (Over.mk bI)).ι ≫ l₀.l
          = (colored (Over.mk (j ≫ bI))).ι ≫ j ≫ l₀.l := coloredMap_ι_assoc _ _
        _ = (probeEquiv Φ _ s).label ≫ Φ := by rw [l₀.fac_left, (probeEquiv Φ _ s).comm]
        _ = coloredMap aMap ≫ lbl ≫ Φ := by simp [lbl]
    let t : Over.mk bI ⟶ totalOver Φ := (probeEquiv Φ (Over.mk bI)).symm ⟨l₀.l, lbl, hcomm⟩
    have ht : probeEquiv Φ (Over.mk bI) t = ⟨l₀.l, lbl, hcomm⟩ := Equiv.apply_symm_apply _ _
    refine hasLift_relCorrProj_of_probe Φ sq t (probeEquiv_ext Φ ?_ ?_) ?_
    · rw [probeEquiv_precomp_base, ht]; exact l₀.fac_left
    · rw [probeEquiv_precomp_label, ht]; exact IsIso.hom_inv_id_assoc _ _
    · rw [ht]; exact l₀.fac_right
  · have hA : colored (Over.mk (j ≫ bI)) = ⊤ := by
      rw [h1]; exact colored_one_local _
    have hE : colored (Over.mk c) = ⊤ := by
      rw [← he, h1]; exact colored_one_local _
    let labelSq : CommSq (oneLabelLocal Φ hA s) j p₁ bS := ⟨by
      calc oneLabelLocal Φ hA s ≫ p₁ = oneLabelLocal Φ hA s ≫ (Φ ≫ p₀) := by rw [hΦ]
        _ = (oneLabelLocal Φ hA s ≫ Φ) ≫ p₀ := (Category.assoc _ _ _).symm
        _ = (probeEquiv Φ _ s).base ≫ p₀ := by rw [oneLabelLocal_comp_Φ]
        _ = f ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] := probe_base_comp_p₀ Φ s
        _ = j ≫ bS := by rw [← Category.assoc, sq.w, Category.assoc]⟩
    have hb : e ≫ oneLabelLocal Φ hA s = oneLabelLocal Φ hE E :=
      (oneLabelLocal_precomp Φ edgeIn hE hA s).symm.trans (congrArg (oneLabelLocal Φ hE) hs)
    obtain ⟨l₁⟩ := ((HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn p₁ _).1
      (hD hE) n labelSq hb).exists_lift
    let t : Over.mk bI ⟶ totalOver Φ :=
      (probeEquiv Φ (Over.mk bI)).symm ⟨l₁.l ≫ Φ, (colored (Over.mk bI)).ι ≫ l₁.l,
        (Category.assoc _ _ _).symm⟩
    have ht : probeEquiv Φ (Over.mk bI) t =
        ⟨l₁.l ≫ Φ, (colored (Over.mk bI)).ι ≫ l₁.l, (Category.assoc _ _ _).symm⟩ :=
      Equiv.apply_symm_apply _ _
    have hl : (colored (Over.mk (j ≫ bI))).ι ≫ j ≫ l₁.l = (probeEquiv Φ _ s).label := by
      rw [l₁.fac_left, oneLabelLocal, ← coloredTopLocal_hom hA, Iso.hom_inv_id_assoc]
    refine hasLift_relCorrProj_of_probe Φ sq t (probeEquiv_ext Φ ?_ ?_) ?_
    · rw [probeEquiv_precomp_base, ht]
      change j ≫ l₁.l ≫ Φ = _
      rw [← Category.assoc, l₁.fac_left, oneLabelLocal_comp_Φ]
    · rw [probeEquiv_precomp_label, ht]
      exact (coloredMap_ι_assoc aMap l₁.l).trans hl
    · rw [ht, Category.assoc, hΦ]
      exact l₁.fac_right

private theorem coloredMap_isIso_atTarget_local {c : (Δ[1] : SSet.{v}) ⟶ Δ[1]}
    (hc : c = colorLocal Δ[1] 0 ∨ c = 𝟙 Δ[1]) :
    IsIso (coloredMap (diagramOver (stdSimplex.δ (0 : Fin 2)) c)) := by
  rcases hc with rfl | rfl
  · have hA : colored (Over.mk (stdSimplex.δ (0 : Fin 2) ≫ colorLocal Δ[1] 0)) = ⊥ :=
      colored_zero Δ[0]
    have hB : colored (Over.mk (colorLocal Δ[1] 0)) = ⊥ := colored_zero Δ[1]
    exact isIso_of_isInitial (hA.symm ▸ Subcomplex.isInitialBot)
      (hB.symm ▸ Subcomplex.isInitialBot) _
  · have hA : colored (Over.mk (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1])) = ⊤ := by
      rw [Category.comp_id, stdSimplex.δ_zero_eq_const]; exact colored_one_local Δ[0]
    let hT := stdSimplex.isTerminalObj₀.ofIso (coloredTopLocal hA).symm
    have hB : IsTerminal (colored (Over.mk (𝟙 (Δ[1] : SSet.{v}))) : SSet.{v}) := by
      have heq : colored (Over.mk (𝟙 (Δ[1] : SSet.{v}))) = final := Subcomplex.preimage_id _
      rw [heq]
      exact stdSimplex.isTerminalObj₀.ofIso (stdSimplex.faceSingletonIso (1 : Fin 2))
    exact isIso_of_isTerminal hT hB _

private theorem colored_not_top_atSource_local {c : (Δ[1] : SSet.{v}) ⟶ Δ[1]}
    (hc : c = colorLocal Δ[1] 0 ∨ c = 𝟙 Δ[1]) :
    colored (Over.mk c) ≠ ⊤ := by
  intro h
  have hz : (SSet.yonedaEquiv c) 0 = 0 := by rcases hc with rfl | rfl <;> rfl
  have hi : colored (Over.mk c) ≤ horn 1 1 := colored_simplex_le_horn_local c 1 (by decide) hz
  rw [h] at hi
  have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) ∈
      (horn 1 1 : (Δ[1] : SSet.{v}).Subcomplex).obj (op ⦋0⦌) :=
    hi _ (by trivial)
  rw [mem_horn_iff_notMem_range] at hv
  rcases hv with ⟨k, hk, hn⟩
  have hk' : k = 0 := by fin_cases k; rfl; contradiction
  subst k; exact hn ⟨0, rfl⟩

/-- If `p₀ : E₀ ⟶ S` and `p₁ : E₁ ⟶ S` are Cartesian fibrations and `Φ : E₁ ⟶ E₀` over `S`
preserves Cartesian edges, then `relCorrProj p₀ Φ : (totalOver Φ).left ⟶ S ⊗ Δ[1]` is a Cartesian
fibration. -/
theorem isCartesianFibration_relCorrProj (hΦ : Φ ≫ p₀ = p₁)
    (hp₀ : IsCartesianFibration p₀) (hp₁ : IsCartesianFibration p₁)
    (hCart : ∀ e : (Δ[1] : SSet.{v}) ⟶ E₁, IsCartesianEdge p₁ e → IsCartesianEdge p₀ (e ≫ Φ)) :
    IsCartesianFibration (relCorrProj p₀ Φ) := by
  let : InnerFibration p₀ := hp₀.1
  let : InnerFibration p₁ := hp₁.1
  refine ⟨innerFibration_relCorrProj Φ hΦ, ?_⟩
  intro b y hy
  let bS := b ≫ fst S Δ[1]
  let bI := b ≫ snd S Δ[1]
  let d := stdSimplex.δ.{v} (0 : Fin 2)
  let v : Over.mk (d ≫ bI) ⟶ totalOver Φ :=
    Over.homMk y (by
      change y ≫ (totalOver Φ).hom = d ≫ b ≫ snd S Δ[1]
      rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, hy, Category.assoc])
  let aMap := diagramOver d bI
  have hv : (probeEquiv Φ _ v).base ≫ p₀ = d ≫ bS := by
    rw [probe_base_comp_p₀]
    change y ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] = d ≫ b ≫ fst S Δ[1]
    rw [← Category.assoc, hy, Category.assoc]
  by_cases h1 : bI = colorLocal Δ[1] 1
  · have hV : colored (Over.mk (d ≫ bI)) = ⊤ := by
      rw [h1]; exact colored_one_local Δ[0]
    have hv₁ : oneLabelLocal Φ hV v ≫ p₁ = d ≫ bS :=
      calc oneLabelLocal Φ hV v ≫ p₁ = oneLabelLocal Φ hV v ≫ (Φ ≫ p₀) := by rw [hΦ]
        _ = (oneLabelLocal Φ hV v ≫ Φ) ≫ p₀ := (Category.assoc _ _ _).symm
        _ = (probeEquiv Φ _ v).base ≫ p₀ := by rw [oneLabelLocal_comp_Φ]
        _ = d ≫ bS := hv
    obtain ⟨e₁, he₁, he₁Base, he₁Cart⟩ := hp₁.2 bS (oneLabelLocal Φ hV v) hv₁
    let t : Over.mk bI ⟶ totalOver Φ :=
      (probeEquiv Φ (Over.mk bI)).symm ⟨e₁ ≫ Φ, (colored (Over.mk bI)).ι ≫ e₁,
        (Category.assoc _ _ _).symm⟩
    have ht : probeEquiv Φ (Over.mk bI) t =
        ⟨e₁ ≫ Φ, (colored (Over.mk bI)).ι ≫ e₁, (Category.assoc _ _ _).symm⟩ :=
      Equiv.apply_symm_apply _ _
    have hat : aMap ≫ t = v := by
      refine probeEquiv_ext Φ ?_ ?_
      · rw [probeEquiv_precomp_base, ht]
        change d ≫ e₁ ≫ Φ = _
        rw [← Category.assoc, he₁, oneLabelLocal_comp_Φ]
      · rw [probeEquiv_precomp_label, ht, coloredMap_ι_assoc]
        change (colored (Over.mk (d ≫ bI))).ι ≫ d ≫ e₁ = _
        rw [he₁, oneLabelLocal, ← coloredTopLocal_hom hV, Iso.hom_inv_id_assoc]
    refine ⟨t.left, congrArg Over.Hom.left hat, ?_,
      isCartesianEdge_relCorrProj Φ hΦ t (by rw [ht]; exact hCart e₁ he₁Cart) (fun hB ↦ ?_)⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, relCorrProj_fst]
        exact (probe_base_comp_p₀ Φ t).symm.trans (by rw [ht, Category.assoc, hΦ, he₁Base])
      · rw [Category.assoc, relCorrProj_snd]; exact Over.w t
    · have hlbl : oneLabelLocal Φ hB t = e₁ := by
        rw [oneLabelLocal, ht]
        change (coloredTopLocal hB).inv ≫ (colored (Over.mk bI)).ι ≫ e₁ = e₁
        rw [← coloredTopLocal_hom hB, Iso.inv_hom_id_assoc]
      rwa [hlbl]
  · have hc : bI = colorLocal Δ[1] 0 ∨ bI = 𝟙 Δ[1] :=
      (intervalEdge_cases_local bI).elim Or.inl (fun ht ↦ Or.inr (ht.resolve_right h1))
    let : IsIso (coloredMap aMap) := coloredMap_isIso_atTarget_local hc
    obtain ⟨e₀, he₀, he₀Base, he₀Cart⟩ := hp₀.2 bS (probeEquiv Φ _ v).base hv
    let lbl := inv (coloredMap aMap) ≫ (probeEquiv Φ _ v).label
    have hcomm : (colored (Over.mk bI)).ι ≫ e₀ = lbl ≫ Φ := by
      apply (cancel_epi (coloredMap aMap)).1
      calc coloredMap aMap ≫ (colored (Over.mk bI)).ι ≫ e₀
          = (colored (Over.mk (d ≫ bI))).ι ≫ d ≫ e₀ := coloredMap_ι_assoc _ _
        _ = (probeEquiv Φ _ v).label ≫ Φ := by rw [he₀, (probeEquiv Φ _ v).comm]
        _ = coloredMap aMap ≫ lbl ≫ Φ := by simp [lbl]
    let t : Over.mk bI ⟶ totalOver Φ := (probeEquiv Φ (Over.mk bI)).symm ⟨e₀, lbl, hcomm⟩
    have ht : probeEquiv Φ (Over.mk bI) t = ⟨e₀, lbl, hcomm⟩ := Equiv.apply_symm_apply _ _
    have hat : aMap ≫ t = v := by
      refine probeEquiv_ext Φ ?_ ?_
      · rw [probeEquiv_precomp_base, ht]; exact he₀
      · rw [probeEquiv_precomp_label, ht]; exact IsIso.hom_inv_id_assoc _ _
    refine ⟨t.left, congrArg Over.Hom.left hat, ?_,
      isCartesianEdge_relCorrProj Φ hΦ t (by rw [ht]; exact he₀Cart)
        (fun hn ↦ (colored_not_top_atSource_local hc hn).elim)⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, relCorrProj_fst]
      exact (probe_base_comp_p₀ Φ t).symm.trans (by rw [ht, he₀Base])
    · rw [Category.assoc, relCorrProj_snd]; exact Over.w t

/-- The fiber of `relCorrProj p₀ Φ` over `S × {0}` (`SSet.ι₀`) is strictly isomorphic over `S` to
`E₀`. -/
def relCorrPullbackZeroIso (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) :
    pullback (relCorrProj p₀ Φ) (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) ≅ E₀ :=
  let P := pullback (relCorrProj p₀ Φ) (SSet.ι₀ : S ⟶ S ⊗ Δ[1])
  let a₁ : Over.mk (colorLocal P 0) ⟶ totalOver Φ :=
    Over.homMk (pullback.fst _ _) (by
      change pullback.fst _ _ ≫ (totalOver Φ).hom = colorLocal P 0
      rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, pullback.condition, Category.assoc,
        SSet.ι₀_snd, SSet.comp_const])
  let t₀ : Over.mk (colorLocal E₀ 0) ⟶ totalOver Φ :=
    (probeEquiv Φ (Over.mk (colorLocal E₀ 0))).symm
      ⟨𝟙 E₀, (colored_zero E₀ ▸ SSet.Subcomplex.isInitialBot).to E₁,
        (colored_zero E₀ ▸ SSet.Subcomplex.isInitialBot).hom_ext _ _⟩
  have ht₀ : probeEquiv Φ (Over.mk (colorLocal E₀ 0)) t₀ =
      ⟨𝟙 E₀, (colored_zero E₀ ▸ SSet.Subcomplex.isInitialBot).to E₁,
        (colored_zero E₀ ▸ SSet.Subcomplex.isInitialBot).hom_ext _ _⟩ :=
    Equiv.apply_symm_apply _ _
  have ht₀_proj : t₀.left ≫ relCorrProj p₀ Φ = p₀ ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, SSet.ι₀_fst, Category.comp_id]
      have h := (probe_base_comp_p₀ (p₀ := p₀) Φ t₀).symm
      rw [ht₀] at h
      exact h.trans (Category.id_comp p₀)
    · rw [Category.assoc, relCorrProj_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
      exact Over.w t₀
  { hom := (probeEquiv Φ (Over.mk (colorLocal P 0)) a₁).base
    inv := pullback.lift t₀.left p₀ ht₀_proj
    hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        let m : Over.mk (colorLocal P 0) ⟶ Over.mk (colorLocal E₀ 0) :=
          Over.homMk (probeEquiv Φ _ a₁).base (SSet.comp_const _ _)
        have heq : m ≫ t₀ = a₁ := by
          refine probeEquiv_ext Φ ?_
            ((colored_zero P ▸ SSet.Subcomplex.isInitialBot).hom_ext _ _)
          rw [probeEquiv_precomp_base, ht₀]
          exact Category.comp_id _
        exact congrArg Over.Hom.left heq
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp, probe_base_comp_p₀]
        change pullback.fst _ _ ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] = pullback.snd _ _
        rw [← Category.assoc, pullback.condition, Category.assoc, SSet.ι₀_fst, Category.comp_id]
    inv_hom_id := by
      let i : Over.mk (colorLocal E₀ 0) ⟶ Over.mk (colorLocal P 0) :=
        Over.homMk (pullback.lift t₀.left p₀ ht₀_proj) (SSet.comp_const _ _)
      have hcomp : i ≫ a₁ = t₀ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      have h := probeEquiv_precomp_base Φ i a₁
      rw [hcomp, ht₀] at h
      exact h.symm }

theorem relCorrPullbackZeroIso_hom_p₀ (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) :
    (relCorrPullbackZeroIso p₀ Φ).hom ≫ p₀ =
      pullback.snd (relCorrProj p₀ Φ) (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) := by
  dsimp only [relCorrPullbackZeroIso]
  rw [probe_base_comp_p₀]
  change pullback.fst _ _ ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] = pullback.snd _ _
  rw [← Category.assoc, pullback.condition, Category.assoc, SSet.ι₀_fst, Category.comp_id]

/-- The fiber of `relCorrProj p₀ Φ` over `S × {1}` (`SSet.ι₁`) is strictly isomorphic over `S` to
`E₁`. -/
def relCorrPullbackOneIso (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) (hΦ : Φ ≫ p₀ = p₁) :
    pullback (relCorrProj p₀ Φ) (SSet.ι₁ : S ⟶ S ⊗ Δ[1]) ≅ E₁ :=
  let P := pullback (relCorrProj p₀ Φ) (SSet.ι₁ : S ⟶ S ⊗ Δ[1])
  let a₁ : Over.mk (colorLocal P 1) ⟶ totalOver Φ :=
    Over.homMk (pullback.fst _ _) (by
      change pullback.fst _ _ ≫ (totalOver Φ).hom = colorLocal P 1
      rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, pullback.condition, Category.assoc,
        SSet.ι₁_snd, SSet.comp_const])
  let t₁ : Over.mk (colorLocal E₁ 1) ⟶ totalOver Φ :=
    (probeEquiv Φ (Over.mk (colorLocal E₁ 1))).symm
      ⟨Φ, (colored (Over.mk (colorLocal E₁ 1))).ι, (Category.comp_id _).symm⟩
  have ht₁ : probeEquiv Φ (Over.mk (colorLocal E₁ 1)) t₁ =
      ⟨Φ, (colored (Over.mk (colorLocal E₁ 1))).ι, (Category.comp_id _).symm⟩ :=
    Equiv.apply_symm_apply _ _
  have ht₁_proj : t₁.left ≫ relCorrProj p₀ Φ = p₁ ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, SSet.ι₁_fst, Category.comp_id]
      have h := (probe_base_comp_p₀ (p₀ := p₀) Φ t₁).symm
      rw [ht₁] at h
      exact h.trans hΦ
    · rw [Category.assoc, relCorrProj_snd, Category.assoc, SSet.ι₁_snd, SSet.comp_const]
      exact Over.w t₁
  { hom := oneLabelLocal Φ (colored_one_local P) a₁
    inv := pullback.lift t₁.left p₁ ht₁_proj
    hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        let m : Over.mk (colorLocal P 1) ⟶ Over.mk (colorLocal E₁ 1) :=
          Over.homMk (oneLabelLocal Φ (colored_one_local P) a₁) (SSet.comp_const _ _)
        have heq : m ≫ t₁ = a₁ := by
          refine probeEquiv_ext Φ ?_ ?_
          · rw [probeEquiv_precomp_base, ht₁]
            exact oneLabelLocal_comp_Φ Φ (colored_one_local P) a₁
          · rw [probeEquiv_precomp_label, ht₁, coloredMap_ι]
            change (colored (Over.mk (colorLocal P 1))).ι ≫
              oneLabelLocal Φ (colored_one_local P) a₁ = _
            rw [oneLabelLocal, ← coloredTopLocal_hom (colored_one_local P), Iso.hom_inv_id_assoc]
        exact congrArg Over.Hom.left heq
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        calc oneLabelLocal Φ (colored_one_local P) a₁ ≫ p₁
            = oneLabelLocal Φ (colored_one_local P) a₁ ≫ (Φ ≫ p₀) := by rw [hΦ]
          _ = (oneLabelLocal Φ (colored_one_local P) a₁ ≫ Φ) ≫ p₀ := (Category.assoc _ _ _).symm
          _ = (probeEquiv Φ _ a₁).base ≫ p₀ := by rw [oneLabelLocal_comp_Φ]
          _ = pullback.fst _ _ ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] := probe_base_comp_p₀ Φ a₁
          _ = pullback.snd _ _ := by
              rw [← Category.assoc, pullback.condition, Category.assoc, SSet.ι₁_fst, Category.comp_id]
    inv_hom_id := by
      let i : Over.mk (colorLocal E₁ 1) ⟶ Over.mk (colorLocal P 1) :=
        Over.homMk (pullback.lift t₁.left p₁ ht₁_proj) (SSet.comp_const _ _)
      have hcomp : i ≫ a₁ = t₁ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      have h := oneLabelLocal_precomp Φ i (colored_one_local E₁) (colored_one_local P) a₁
      rw [hcomp] at h
      refine h.symm.trans ?_
      rw [oneLabelLocal, ht₁]
      change (coloredTopLocal (colored_one_local E₁)).inv ≫
        (colored (Over.mk (colorLocal E₁ 1))).ι = 𝟙 E₁
      rw [← coloredTopLocal_hom (colored_one_local E₁), Iso.inv_hom_id]
      rfl }

theorem relCorrPullbackOneIso_hom_p₁ (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) (hΦ : Φ ≫ p₀ = p₁) :
    (relCorrPullbackOneIso p₀ Φ hΦ).hom ≫ p₁ =
      pullback.snd (relCorrProj p₀ Φ) (SSet.ι₁ : S ⟶ S ⊗ Δ[1]) := by
  dsimp only [relCorrPullbackOneIso]
  rw [← hΦ, ← Category.assoc, oneLabelLocal_comp_Φ, probe_base_comp_p₀]
  change pullback.fst (relCorrProj p₀ Φ) SSet.ι₁ ≫ relCorrProj p₀ Φ ≫ fst S Δ[1] = _
  rw [← Category.assoc, pullback.condition, Category.assoc, SSet.ι₁_fst, Category.comp_id]

/-- Strict vertex fiber isomorphism for `relCorrProj p₀ Φ` at `0 ∈ Δ[1]`. -/
def relCorrVertexFiberZeroIso (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    pullback (relCorrProj p₀ Φ) (s ≫ SSet.ι₀) ≅ pullback p₀ s :=
  pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₀ s ≪≫
    pullbackIsoOfIsoOver (relCorrPullbackZeroIso p₀ Φ) (relCorrPullbackZeroIso_hom_p₀ p₀ Φ) s

/-- Strict vertex fiber isomorphism for `relCorrProj p₀ Φ` at `1 ∈ Δ[1]`. -/
def relCorrVertexFiberOneIso (p₀ : E₀ ⟶ S) (Φ : E₁ ⟶ E₀) (hΦ : Φ ≫ p₀ = p₁)
    (s : (Δ[0] : SSet.{v}) ⟶ S) :
    pullback (relCorrProj p₀ Φ) (s ≫ SSet.ι₁) ≅ pullback p₁ s :=
  pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₁ s ≪≫
    pullbackIsoOfIsoOver (relCorrPullbackOneIso p₀ Φ hΦ) (relCorrPullbackOneIso_hom_p₁ p₀ Φ hΦ) s

private theorem point_factor_ι₀_or_ι₁ (t : (Δ[0] : SSet.{v}) ⟶ S ⊗ (Δ[1] : SSet.{v})) :
    t = (t ≫ fst S Δ[1]) ≫ SSet.ι₀ ∨ t = (t ≫ fst S Δ[1]) ≫ SSet.ι₁ := by
  have hi : t ≫ snd S Δ[1] = colorLocal Δ[0] (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (t ≫ snd S Δ[1]))) := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.symm_apply_apply stdSimplex.obj₀Equiv _).symm
  rcases fin_two_cases (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (t ≫ snd S Δ[1]))) with
    h0 | h1
  · left
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const]; exact hi.trans (congrArg (colorLocal Δ[0]) h0)
  · right
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
    · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const]; exact hi.trans (congrArg (colorLocal Δ[0]) h1)

set_option backward.isDefEq.respectTransparency false in
/-- Every edge of `S ⊗ Δ[1]` with `snd = id` has Cartesian pullback functor equivalent to
`(fiberMap Φ) ≫ g₀`, where `g₀` is a Cartesian pullback functor of `p₀` along `e ≫ fst`. -/
private theorem relCorrProj_associatedRight_mixed (hΦ : Φ ≫ p₀ = p₁)
    (hp₀ : IsCartesianFibration p₀)
    (e : (Δ[1] : SSet.{v}) ⟶ S ⊗ (Δ[1] : SSet.{v}))
    (heI : e ≫ snd S Δ[1] = 𝟙 (Δ[1] : SSet.{v}))
    {g₀ : pullback p₀ (edgeEndpointPoint (e ≫ fst S Δ[1]) 1) ⟶
      pullback p₀ (edgeEndpointPoint (e ≫ fst S Δ[1]) 0)}
    (hg₀ : (IntervalCorrespondence.ofEdge p₀ (e ≫ fst S Δ[1])).IsAssociatedRight g₀) :
    let eS := e ≫ fst S Δ[1]
    have h1eq : edgeEndpointPoint e 1 = edgeEndpointPoint eS 1 ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
        exact edgeEndpointPoint_map_comp e (fst S Δ[1]) 1 |>.symm
      · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const, edgeEndpointPoint_one, Category.assoc,
          heI, Category.comp_id, stdSimplex.δ_zero_eq_const]
    have h0eq : edgeEndpointPoint e 0 = edgeEndpointPoint eS 0 ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
        exact edgeEndpointPoint_map_comp e (fst S Δ[1]) 0 |>.symm
      · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const, edgeEndpointPoint_zero, Category.assoc,
          heI, Category.comp_id, stdSimplex.δ_one_eq_const]
    let φ₁ : pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 1) ≅
        pullback p₁ (edgeEndpointPoint eS 1) :=
      eqToIso (congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ S ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h1eq) ≪≫
        relCorrVertexFiberOneIso p₀ Φ hΦ (edgeEndpointPoint eS 1)
    let φ₀ : pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 0) ≅
        pullback p₀ (edgeEndpointPoint eS 0) :=
      eqToIso (congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ S ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h0eq) ≪≫
        relCorrVertexFiberZeroIso p₀ Φ (edgeEndpointPoint eS 0)
    let Φ₁ : pullback p₁ (edgeEndpointPoint eS 1) ⟶ pullback p₀ (edgeEndpointPoint eS 1) :=
      pullback.lift (pullback.fst p₁ _ ≫ Φ) (pullback.snd p₁ _)
        (by rw [Category.assoc, hΦ, pullback.condition])
    (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).IsAssociatedRight
      (φ₁.hom ≫ Φ₁ ≫ g₀ ≫ φ₀.inv) := by
  intro eS h1eq h0eq φ₁ φ₀ Φ₁
  obtain ⟨G, hG⟩ := hg₀
  let A := pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 1)
  let B := pullback p₀ (edgeEndpointPoint eS 1)
  let Ghom : B ⊗ (Δ[1] : SSet.{v}) ⟶ pullback p₀ eS := G.hom
  have hGover : Ghom ≫ pullback.snd p₀ eS = snd B (Δ[1] : SSet.{v}) := G.over
  have hGsrc : IntervalCorrespondence.intervalFace B 0 ≫ Ghom =
      g₀ ≫ (IntervalCorrespondence.ofEdge p₀ eS).sourceInclusion := G.atSource
  have hGtgt : IntervalCorrespondence.intervalFace B 1 ≫ Ghom =
      (IntervalCorrespondence.ofEdge p₀ eS).targetInclusion := G.atTarget
  have he0Snd : edgeEndpointPoint e 0 ≫ snd S Δ[1] = colorLocal Δ[0] 0 := by
    rw [edgeEndpointPoint_zero, Category.assoc, heI, Category.comp_id, stdSimplex.δ_one_eq_const]
  have he1Snd : edgeEndpointPoint e 1 ≫ snd S Δ[1] = colorLocal Δ[0] 1 := by
    rw [edgeEndpointPoint_one, Category.assoc, heI, Category.comp_id, stdSimplex.δ_zero_eq_const]
  let baseMap : A ⊗ (Δ[1] : SSet.{v}) ⟶ E₀ :=
    ((φ₁.hom ≫ Φ₁) ▷ (Δ[1] : SSet.{v})) ≫ Ghom ≫ pullback.fst p₀ eS
  have hBaseOver : baseMap ≫ p₀ = snd A (Δ[1] : SSet.{v}) ≫ eS := by
    dsimp only [baseMap]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Ghom, hGover,
      whiskerRight_snd_assoc]
  have hColA : colored (Over.mk (snd A (Δ[1] : SSet.{v}))) =
      Subcomplex.range (IntervalCorrespondence.intervalFace A 1) := by
    ext ⟨⟨n⟩⟩ ⟨a, t⟩
    constructor
    · intro ht
      have ht1 : t = (colorLocal A 1).app (op ⦋n⦌) a := by
        apply stdSimplex.ext; intro j
        have h := (stdSimplex.mem_face_iff _ _).1 ht j
        have h' : t j = 1 := Finset.mem_singleton.1 h
        rw [h']; rfl
      refine ⟨a, ?_⟩
      change (a, (colorLocal A 1).app (op ⦋n⦌) a) = (a, t)
      rw [ht1]
    · rintro ⟨a', ha'⟩
      change t ∈ final.obj (op ⦋n⦌)
      have ht1 : (colorLocal A 1).app (op ⦋n⦌) a' = t := congrArg Prod.snd ha'
      rw [← ht1]
      exact (stdSimplex.mem_face_iff _ _).2 fun _ ↦ by
        change (1 : Fin 2) ∈ ({1} : Finset (Fin 2)); simp
  let face1Iso : A ≅ (colored (Over.mk (snd A (Δ[1] : SSet.{v}))) : SSet.{v}) :=
    (asIso (Subcomplex.toRange (IntervalCorrespondence.intervalFace A 1))).trans
      (Subcomplex.eqToIso hColA.symm)
  have hface1Iso_ι : face1Iso.hom ≫ (colored (Over.mk (snd A (Δ[1] : SSet.{v})))).ι =
      IntervalCorrespondence.intervalFace A 1 := by
    dsimp only [face1Iso]; simp
  let lblMap : (colored (Over.mk (snd A (Δ[1] : SSet.{v}))) : SSet.{v}) ⟶ E₁ :=
    face1Iso.inv ≫ φ₁.hom ≫ pullback.fst p₁ (edgeEndpointPoint eS 1)
  have hcomm : (colored (Over.mk (snd A (Δ[1] : SSet.{v})))).ι ≫ baseMap = lblMap ≫ Φ := by
    apply (cancel_epi face1Iso.hom).1
    dsimp only [lblMap]
    rw [← Category.assoc, hface1Iso_ι, ← Category.assoc, ← Category.assoc face1Iso.hom,
      Iso.hom_inv_id_assoc]
    have hface : IntervalCorrespondence.intervalFace A 1 ≫ ((φ₁.hom ≫ Φ₁) ▷ (Δ[1] : SSet.{v})) =
        (φ₁.hom ≫ Φ₁) ≫ IntervalCorrespondence.intervalFace B 1 := by
      unfold IntervalCorrespondence.intervalFace
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp, Category.assoc,
          lift_fst, Category.comp_id]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
    rw [← Category.assoc, hface, Category.assoc (φ₁.hom ≫ Φ₁), hGtgt]
    have htgt : (IntervalCorrespondence.ofEdge p₀ eS).targetInclusion ≫ pullback.fst p₀ eS =
        pullback.fst p₀ (edgeEndpointPoint eS 1) := by
      change ((SimplicialCorrespondence.edgeEndpointFiberIso p₀ eS 1).inv ≫
        pullback.fst (pullback.snd p₀ eS) _) ≫ pullback.fst p₀ eS = _
      rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
    rw [Category.assoc, htgt, Category.assoc]
    dsimp only [Φ₁]; rw [pullback.lift_fst]
    exact (Category.assoc _ _ _).symm
  let T : Over.mk (snd A (Δ[1] : SSet.{v})) ⟶ totalOver Φ :=
    (probeEquiv Φ _).symm ⟨baseMap, lblMap, hcomm⟩
  have hT : probeEquiv Φ _ T = ⟨baseMap, lblMap, hcomm⟩ := Equiv.apply_symm_apply _ _
  have hTproj : T.left ≫ relCorrProj p₀ Φ = snd A (Δ[1] : SSet.{v}) ≫ e := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, relCorrProj_fst]
      exact (probe_base_comp_p₀ Φ T).symm.trans (by rw [hT, hBaseOver, Category.assoc])
    · rw [Category.assoc, relCorrProj_snd, Over.w T, Category.assoc, heI, Category.comp_id]; rfl
  let H : A ⊗ (Δ[1] : SSet.{v}) ⟶ pullback (relCorrProj p₀ Φ) e :=
    pullback.lift T.left (snd A (Δ[1] : SSet.{v})) hTproj
  refine ⟨⟨H, by dsimp only [H]; exact pullback.lift_snd _ _ _, ?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · dsimp only [H]
      rw [Category.assoc, pullback.lift_fst]
      have hsrc : (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).sourceInclusion ≫
          pullback.fst (relCorrProj p₀ Φ) e = pullback.fst (relCorrProj p₀ Φ) (edgeEndpointPoint e 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (relCorrProj p₀ Φ) e 0).inv ≫
          pullback.fst (pullback.snd (relCorrProj p₀ Φ) e) _) ≫ pullback.fst _ _ = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      rw [Category.assoc, hsrc]
      let m0 : Over.mk (colorLocal A 0) ⟶ Over.mk (snd A (Δ[1] : SSet.{v})) :=
        Over.homMk (IntervalCorrespondence.intervalFace A 0)
          (by unfold IntervalCorrespondence.intervalFace; simp; rfl)
      let lhsO : Over.mk (colorLocal A 0) ⟶ totalOver Φ := m0 ≫ T
      let rhsO : Over.mk (colorLocal A 0) ⟶ totalOver Φ :=
        Over.homMk ((φ₁.hom ≫ Φ₁ ≫ g₀ ≫ φ₀.inv) ≫ pullback.fst (relCorrProj p₀ Φ) (edgeEndpointPoint e 0)) (by
          change ((φ₁.hom ≫ Φ₁ ≫ g₀ ≫ φ₀.inv) ≫ pullback.fst _ _) ≫ (totalOver Φ).hom = colorLocal A 0
          rw [Category.assoc, ← relCorrProj_snd p₀ Φ, ← Category.assoc (pullback.fst _ _),
            pullback.condition]
          simp only [Category.assoc]
          rw [he0Snd]
          simp only [SSet.comp_const])
      suffices heq : lhsO = rhsO from congrArg Over.Hom.left heq
      refine probeEquiv_ext Φ ?_ ((colored_zero A ▸ SSet.Subcomplex.isInitialBot).hom_ext _ _)
      rw [probeEquiv_precomp_base, hT]
      have hface0 : IntervalCorrespondence.intervalFace A 0 ≫ ((φ₁.hom ≫ Φ₁) ▷ (Δ[1] : SSet.{v})) =
          (φ₁.hom ≫ Φ₁) ≫ IntervalCorrespondence.intervalFace B 0 := by
        unfold IntervalCorrespondence.intervalFace
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp, Category.assoc,
            lift_fst, Category.comp_id]
        · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
      change IntervalCorrespondence.intervalFace A 0 ≫ baseMap = _
      dsimp only [baseMap]
      rw [← Category.assoc, hface0, Category.assoc, ← Category.assoc _ Ghom, hGsrc]
      have hsrc0 : (IntervalCorrespondence.ofEdge p₀ eS).sourceInclusion ≫ pullback.fst p₀ eS =
          pullback.fst p₀ (edgeEndpointPoint eS 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p₀ eS 0).inv ≫
          pullback.fst (pullback.snd p₀ eS) _) ≫ pullback.fst p₀ eS = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      rw [Category.assoc, Category.assoc, hsrc0]
      let a₀ : Over.mk (colorLocal _ 0) ⟶ totalOver Φ :=
        Over.homMk (pullback.fst (relCorrProj p₀ Φ) (edgeEndpointPoint e 0)) (by
          change pullback.fst _ _ ≫ (totalOver Φ).hom = colorLocal _ 0
          rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, pullback.condition, Category.assoc,
            he0Snd, SSet.comp_const])
      have hφ₀_base : (probeEquiv Φ _ a₀).base = φ₀.hom ≫ pullback.fst p₀ (edgeEndpointPoint eS 0) := by
        dsimp only [φ₀, relCorrVertexFiberZeroIso]
        rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
          pullbackIsoOfIsoOver_hom_fst]
        let k : Over.mk (colorLocal _ 0) ⟶ Over.mk (colorLocal _ 0) :=
          Over.homMk ((eqToIso (congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ S ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h0eq)).hom ≫
            (pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₀ (edgeEndpointPoint eS 0)).hom ≫
            pullback.fst (pullback.snd (relCorrProj p₀ Φ) SSet.ι₀) (edgeEndpointPoint eS 0))
            (SSet.comp_const _ _)
        let b₀ : Over.mk (colorLocal _ 0) ⟶ totalOver Φ :=
          Over.homMk (pullback.fst (relCorrProj p₀ Φ) SSet.ι₀) (by
            change pullback.fst _ _ ≫ (totalOver Φ).hom = colorLocal _ 0
            rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, pullback.condition, Category.assoc,
              SSet.ι₀_snd, SSet.comp_const])
        have hkb : k ≫ b₀ = a₀ := by
          apply Over.OverMorphism.ext
          change ((eqToIso (congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ S ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h0eq)).hom ≫
            (pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₀ (edgeEndpointPoint eS 0)).hom ≫
            pullback.fst _ _) ≫ pullback.fst (relCorrProj p₀ Φ) SSet.ι₀ = _
          rw [Category.assoc, Category.assoc, pullbackCompIso_hom_fst_fst]
          exact eqToIso_pullback_hom_fst (relCorrProj p₀ Φ) h0eq
        rw [← hkb, probeEquiv_precomp_base]
        rfl
      have hpreR := probeEquiv_precomp_base Φ
        (Over.homMk (φ₁.hom ≫ Φ₁ ≫ g₀ ≫ φ₀.inv) (SSet.comp_const _ _) :
          Over.mk (colorLocal A 0) ⟶ Over.mk (colorLocal _ 0)) a₀
      have hR : Over.homMk (φ₁.hom ≫ Φ₁ ≫ g₀ ≫ φ₀.inv) (SSet.comp_const _ _) ≫ a₀ = rhsO := rfl
      rw [← hR, hpreR, hφ₀_base]
      change _ = (φ₁.hom ≫ Φ₁ ≫ g₀ ≫ φ₀.inv) ≫ φ₀.hom ≫ pullback.fst p₀ (edgeEndpointPoint eS 0)
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    · dsimp only [H]
      rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      rw [Category.assoc]
      have h0 : (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).sourceInclusion ≫
          pullback.snd (relCorrProj p₀ Φ) e = colorLocal _ 0 := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso (relCorrProj p₀ Φ) e 0).inv ≫
          pullback.fst (pullback.snd (relCorrProj p₀ Φ) e) _ ≫ pullback.snd (relCorrProj p₀ Φ) e = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      change colorLocal A 0 = _ ≫ (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).sourceInclusion ≫
        pullback.snd (relCorrProj p₀ Φ) e
      rw [h0, SSet.comp_const]
  · apply pullback.hom_ext
    · dsimp only [H]
      rw [Category.assoc, pullback.lift_fst]
      have htgt : (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).targetInclusion ≫
          pullback.fst (relCorrProj p₀ Φ) e = pullback.fst (relCorrProj p₀ Φ) (edgeEndpointPoint e 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (relCorrProj p₀ Φ) e 1).inv ≫
          pullback.fst (pullback.snd (relCorrProj p₀ Φ) e) _) ≫ pullback.fst _ _ = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      rw [htgt]
      let m1 : Over.mk (colorLocal A 1) ⟶ Over.mk (snd A (Δ[1] : SSet.{v})) :=
        Over.homMk (IntervalCorrespondence.intervalFace A 1)
          (by unfold IntervalCorrespondence.intervalFace; simp; rfl)
      let lhsO : Over.mk (colorLocal A 1) ⟶ totalOver Φ := m1 ≫ T
      let rhsO : Over.mk (colorLocal A 1) ⟶ totalOver Φ :=
        Over.homMk (pullback.fst (relCorrProj p₀ Φ) (edgeEndpointPoint e 1)) (by
          change pullback.fst _ _ ≫ (totalOver Φ).hom = colorLocal A 1
          rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, pullback.condition, Category.assoc,
            he1Snd, SSet.comp_const])
      suffices heq : lhsO = rhsO from congrArg Over.Hom.left heq
      have hlbl_eq : oneLabelLocal Φ (colored_one_local A) lhsO =
          oneLabelLocal Φ (colored_one_local A) rhsO := by
        have hL : oneLabelLocal Φ (colored_one_local A) lhsO =
            φ₁.hom ≫ pullback.fst p₁ (edgeEndpointPoint eS 1) := by
          have : IsIso (colored (Over.mk (colorLocal A 1))).ι := by
            rw [← coloredTopLocal_hom (colored_one_local A)]; infer_instance
          apply (cancel_epi (colored (Over.mk (colorLocal A 1))).ι).1
          rw [oneLabelLocal, ← coloredTopLocal_hom (colored_one_local A), Iso.hom_inv_id_assoc]
          dsimp only [lhsO]
          rw [probeEquiv_precomp_label, hT]
          dsimp only [lblMap]
          have hcol : coloredMap m1 = (coloredTopLocal (colored_one_local A)).hom ≫ face1Iso.hom := by
            apply (cancel_mono (colored (Over.mk (snd A (Δ[1] : SSet.{v})))).ι).1
            rw [coloredMap_ι, Category.assoc, hface1Iso_ι, coloredTopLocal_hom]; rfl
          rw [hcol, Category.assoc, Iso.hom_inv_id_assoc, coloredTopLocal_hom]
        rw [hL]
        dsimp only [φ₁, relCorrVertexFiberOneIso]
        rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
          pullbackIsoOfIsoOver_hom_fst]
        let k : Over.mk (colorLocal A 1) ⟶ Over.mk (colorLocal _ 1) :=
          Over.homMk ((eqToIso (congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ S ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h1eq)).hom ≫
            (pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₁ (edgeEndpointPoint eS 1)).hom ≫
            pullback.fst (pullback.snd (relCorrProj p₀ Φ) SSet.ι₁) (edgeEndpointPoint eS 1))
            (SSet.comp_const _ _)
        let b₁ : Over.mk (colorLocal _ 1) ⟶ totalOver Φ :=
          Over.homMk (pullback.fst (relCorrProj p₀ Φ) SSet.ι₁) (by
            change pullback.fst _ _ ≫ (totalOver Φ).hom = colorLocal _ 1
            rw [← relCorrProj_snd p₀ Φ, ← Category.assoc, pullback.condition, Category.assoc,
              SSet.ι₁_snd, SSet.comp_const])
        have hkb : k ≫ b₁ = rhsO := by
          apply Over.OverMorphism.ext
          change ((eqToIso (congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ S ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h1eq)).hom ≫
            (pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₁ (edgeEndpointPoint eS 1)).hom ≫
            pullback.fst _ _) ≫ pullback.fst (relCorrProj p₀ Φ) SSet.ι₁ = _
          rw [Category.assoc, Category.assoc, pullbackCompIso_hom_fst_fst]
          exact eqToIso_pullback_hom_fst (relCorrProj p₀ Φ) h1eq
        rw [← hkb, oneLabelLocal_precomp Φ k (colored_one_local A) (colored_one_local _) b₁]
        rfl
      refine probeEquiv_ext Φ ?_ ?_
      · rw [← oneLabelLocal_comp_Φ Φ (colored_one_local A) lhsO,
          ← oneLabelLocal_comp_Φ Φ (colored_one_local A) rhsO, hlbl_eq]
      · have hL : (probeEquiv Φ _ lhsO).label =
            (coloredTopLocal (colored_one_local A)).hom ≫ oneLabelLocal Φ (colored_one_local A) lhsO := by
          rw [oneLabelLocal, Iso.hom_inv_id_assoc]
        have hR : (probeEquiv Φ _ rhsO).label =
            (coloredTopLocal (colored_one_local A)).hom ≫ oneLabelLocal Φ (colored_one_local A) rhsO := by
          rw [oneLabelLocal, Iso.hom_inv_id_assoc]
        rw [hL, hR, hlbl_eq]
    · dsimp only [H]
      rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      have h1 : (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).targetInclusion ≫
          pullback.snd (relCorrProj p₀ Φ) e = colorLocal _ 1 := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso (relCorrProj p₀ Φ) e 1).inv ≫
          pullback.fst (pullback.snd (relCorrProj p₀ Φ) e) _ ≫ pullback.snd (relCorrProj p₀ Φ) e = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      rw [h1]
  · intro x
    let edgeIn : Over.mk (𝟙 (Δ[1] : SSet.{v})) ⟶ Over.mk (snd A (Δ[1] : SSet.{v})) :=
      Over.homMk (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v}))) (lift_snd _ _)
    let E := edgeIn ≫ T
    have hE_eq : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ H ≫ pullback.fst (relCorrProj p₀ Φ) e =
        E.left := by
      dsimp only [H, E, edgeIn]; rw [pullback.lift_fst]; rfl
    have hCartProj : IsCartesianEdge (relCorrProj p₀ Φ) E.left := by
      refine isCartesianEdge_relCorrProj Φ hΦ E ?_
        (fun hn ↦ (colored_not_top_atSource_local (Or.inr rfl) hn).elim)
      rw [probeEquiv_precomp_base, hT]
      change IsCartesianEdge p₀ (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ baseMap)
      dsimp only [baseMap]
      have hconst : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ ((φ₁.hom ≫ Φ₁) ▷ (Δ[1] : SSet.{v})) =
          lift (SSet.const ((φ₁.hom ≫ Φ₁).app (op ⦋0⦌) x)) (𝟙 (Δ[1] : SSet.{v})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
        · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
      rw [← Category.assoc, ← Category.assoc, hconst, Category.assoc]
      exact (hp₀.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p₀ eS)
        (lift (SSet.const ((φ₁.hom ≫ Φ₁).app (op ⦋0⦌) x)) (𝟙 (Δ[1] : SSet.{v})) ≫ Ghom)).1
        (hG ((φ₁.hom ≫ Φ₁).app (op ⦋0⦌) x))
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (relCorrProj p₀ Φ) e) _ ?_
    rwa [Category.assoc, hE_eq]

end RelativeCorrespondence

/-! ### Section 3: Global étale slice functors and base-change comparisons on `LTop` -/

section GlobalEtaleSliceFunctors

/-- The type of ∞-topoi in universe `u` (`SSet.{u + 1}` equipped with `IsInfinityTopos`). -/
structure ToposObj where
  /-- The underlying simplicial set of the ∞-topos. -/
  space : SSet.{u + 1}
  /-- Witness that `space` is an ∞-topos in universe `u`. -/
  isTopos : IsInfinityTopos.{u, u + 1} space

/-- The type of geometric morphisms between ∞-topoi in universe `u`, oriented in `LTop`
(`source` is `X`, `target` is `Y`, and `morphism.inverseImage : X ⟶ Y`). -/
structure GeometricMorphismObj where
  /-- Source ∞-topos `X` of `f^* : X ⟶ Y`. -/
  source : ToposObj.{u}
  /-- Target ∞-topos `Y` of `f^* : X ⟶ Y`. -/
  target : ToposObj.{u}
  /-- The geometric morphism `f : Y ⟶ X` (with inverse image `f^* : X ⟶ Y`). -/
  morphism : GeometricMorphism.{u, u + 1} target.space source.space

/-- Every ∞-topos `X` admits a classifying functor `χ : (U X)ᵒᵖ ⟶ LTop.{u}` of
`targetEval X : Fun(Δ¹, X) ⟶ X`. -/
theorem exists_etaleSliceFunctor {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ (LTop.{u} : SSet.{u + 2}),
      ClassifiesLargeCartesianFibration
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval X))
        (oppositeOfClassifier (χ ≫ LTop.{u}.ι)) := by
  refine exists_LTop_classifier_of_small (isCartesianFibration_targetEval hX) (fun s ↦ ?_)
    (fun e g hg ↦ ?_)
  · have hs : s = SSet.const (SSet.yonedaEquiv s) := by
      apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const _).symm
    rw [hs]
    exact isInfinityTopos_targetEvalFiber hX (SSet.yonedaEquiv s)
  · obtain ⟨φ, hφ, -⟩ := exists_etaleGeometricMorphism_arrowPullback hX e hg
    rw [← hφ]
    exact ⟨fun q hq ↦ φ.adjunction.isColimitDiagram_comp q hq,
      φ.leftExact.preservesFiniteLimits⟩

/-- The chosen classifying étale slice functor `U(X)ᵒᵖ ⟶ LTop.{u}` for an ∞-topos `X`
(HTT Remark 6.3.5.10 / Notation 6.3.5.19). -/
def etaleSliceFunctor {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
  (exists_etaleSliceFunctor hX).choose

/-- `etaleSliceFunctor hX` classifies `targetEval X : Fun(Δ¹, X) ⟶ X` as a Cartesian fibration. -/
theorem classifies_etaleSliceFunctor {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval X))
      (oppositeOfClassifier (etaleSliceFunctor hX ≫ LTop.{u}.ι)) :=
  (exists_etaleSliceFunctor hX).choose_spec

/-- Any functor `(U X)ᵒᵖ ⟶ LTop.{u}` classifying `targetEval X` is homotopic inside `LTop.{u}` to
`etaleSliceFunctor hX`. -/
theorem areHomotopic_etaleSliceFunctor {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hχ : ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval X))
      (oppositeOfClassifier (χ ≫ LTop.{u}.ι))) :
    AreHomotopic χ (etaleSliceFunctor hX) :=
  areHomotopic_LTop_classifiers hχ (classifies_etaleSliceFunctor hX)

/-- For a geometric morphism `f : Y ⟶ X` and any object `U` of `X`, the induced functor
`arrowSliceMap (SSet.const U) f.inverseImage : X^{/U} ⟶ Y^{/f^* U}` is an `LTop`-morphism
(preserves `u`-small colimits and finite limits). -/
theorem isLTopMorphism_arrowSliceMap {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (s : (Δ[0] : SSet.{u + 1}) ⟶ X) :
    IsLTopMorphism.{u} (SliceAdjunction.arrowSliceMap s f.inverseImage) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  let : InnerFibration (targetEval X) := (isCartesianFibration_targetEval f.targetTopos).1
  let : InnerFibration (targetEval Y) := (isCartesianFibration_targetEval f.sourceTopos).1
  let : (fixedTargetArrowFiber s).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval X) s)
  let : (fixedTargetArrowFiber (s ≫ f.inverseImage)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval Y) (s ≫ f.inverseImage))
  let : (simplicialOvercategory s).Quasicategory := quasicategory_simplicialOvercategory s
  let : (simplicialOvercategory (s ≫ f.inverseImage)).Quasicategory :=
    quasicategory_simplicialOvercategory (s ≫ f.inverseImage)
  have hCol : PresheafAmbient.PreservesSmallColimits.{u}
      (SliceAdjunction.arrowSliceMap s f.inverseImage) := by
    intro K _ q hq
    let e : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.const (SSet.yonedaEquiv s)
    have hs : s = edgeEndpointPoint e 0 := by
      rw [edgeEndpointPoint_zero]
      dsimp only [e]
      rw [SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      exact (SSet.yonedaEquiv_const _).symm
    have hMain : ∀ (s1 : (Δ[0] : SSet.{u + 1}) ⟶ X) (hs1 : s1 = edgeEndpointPoint e 0)
        (q1 : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber s1),
        IsColimitDiagram q1 →
        IsColimitDiagram (q1 ≫ SliceAdjunction.arrowSliceMap s1 f.inverseImage) := by
      rintro _ rfl q1 hq1
      let : (fixedTargetArrowFiber (edgeEndpointPoint e 0 ≫ f.inverseImage)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (targetEval Y) _)
      let : (fixedTargetArrowFiber (edgeEndpointPoint (e ≫ f.inverseImage) 0)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (targetEval Y) _)
      have hsm : SliceAdjunction.arrowSliceMap (edgeEndpointPoint e 0) f.inverseImage =
          arrowEndpointSliceMap e f.inverseImage 0 ≫
            eqToHom (congrArg fixedTargetArrowFiber (edgeEndpointPoint_map_comp e f.inverseImage 0)) := by
        apply pullback.hom_ext
        · have htr : ∀ {a b : (Δ[0] : SSet.{u + 1}) ⟶ Y} (h : a = b),
              eqToHom (congrArg fixedTargetArrowFiber h) ≫ pullback.fst (arrowEndpoint Y 1) b =
                pullback.fst (arrowEndpoint Y 1) a := by
            rintro a _ rfl; simp
          rw [Category.assoc, htr (edgeEndpointPoint_map_comp e f.inverseImage 0),
            arrowEndpointSliceMap_fst]
          exact SliceAdjunction.arrowSliceMap_fst _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hq' := isColimitDiagram_comp_arrowEndpointSliceMap e f.inverseImage 0
        (fun d ↦ by
          obtain ⟨c, hc, hcol⟩ := f.targetTopos.admitsSmallColimits d
          exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
            by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩)
        (fun q' hq' ↦ f.adjunction.isColimitDiagram_comp q' hq') hq1
      have hq'' := (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso
          (eqToHom (congrArg fixedTargetArrowFiber (edgeEndpointPoint_map_comp e f.inverseImage 0)))) _).2 hq'
      exact Eq.mp (congrArg (fun m ↦ IsColimitDiagram m)
        ((Category.assoc _ _ _).trans (congrArg (q1 ≫ ·) hsm.symm))) hq''
    exact hMain s hs q hq
  have hFin : PreservesFiniteLimits (SliceAdjunction.arrowSliceMap s f.inverseImage) := by
    have hPostFin : PreservesFiniteLimits (simplicialOvercategoryPostcomp s f.inverseImage) := by
      intro K hK q hq
      have hfin : (simplicialJoin K (Δ[0] : SSet.{u + 1})).Finite :=
        ⟨Finite.of_injective _
          (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding K Δ[0]).injective⟩
      have hEq : simplicialOvercategoryPostcomp s f.inverseImage =
          simplicialOvercategoryChange s (𝟙 (Δ[0] : SSet.{u + 1})) f.inverseImage (Category.id_comp _) :=
        rfl
      rw [hEq]
      refine isLimitDiagram_comp_simplicialOvercategoryChange s f.inverseImage (Category.id_comp _) hq ?_
      intro hr
      exact f.leftExact.isLimitDiagram_postcomp hfin hr
    have hNat := SliceAdjunction.toArrowSlice_natural s f.inverseImage
    have hLeft : PreservesFiniteLimits
        (SliceAdjunction.toArrowSlice s ≫ SliceAdjunction.arrowSliceMap s f.inverseImage) := by
      rw [← hNat]
      intro K hK q hq
      have hstep : IsLimitDiagram
          ((q ≫ simplicialOvercategoryPostcomp s f.inverseImage) ≫
            SliceAdjunction.toArrowSlice (s ≫ f.inverseImage)) :=
        (isLimitDiagram_comp_iff_of_categoricalEquivalences
          (SliceAdjunction.categoricalEquivalences_toArrowSlice (s ≫ f.inverseImage)) _).2
            (hPostFin K q hq)
      exact Eq.mp (congrArg (fun m ↦ IsLimitDiagram m) (Category.assoc _ _ _)) hstep
    obtain ⟨v, hv₁, hv₂⟩ := (categoricalEquivalences_iff_exists_inverse
      (SliceAdjunction.toArrowSlice s)).1 (SliceAdjunction.categoricalEquivalences_toArrowSlice s)
    have hvCat : categoricalEquivalences v :=
      (categoricalEquivalences_iff_exists_inverse v).2 ⟨_, hv₂, hv₁⟩
    have hvHom : AreHomotopic (v ≫ SliceAdjunction.toArrowSlice s ≫
        SliceAdjunction.arrowSliceMap s f.inverseImage)
        (SliceAdjunction.arrowSliceMap s f.inverseImage) := by
      have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₂).comp_right
        (SliceAdjunction.arrowSliceMap s f.inverseImage)
      simpa only [Category.assoc, Category.id_comp] using h
    intro K hK q hq
    refine (isLimitDiagram_iff_of_areHomotopic (hvHom.comp_left q)).1 ?_
    have hstep := hLeft K _ ((isLimitDiagram_comp_iff_of_categoricalEquivalences hvCat q).2 hq)
    exact Eq.mp (congrArg (fun m ↦ IsLimitDiagram m) (Category.assoc _ _ _)) hstep
  exact ⟨hCol, hFin⟩

/-- The canonical opposite-flip isomorphism
`(U X)ᵒᵖ ⊗ Δ[1] ≅ (U (X ⊗ Δ[1]))ᵒᵖ`, sending `0 ∈ Δ[1]` to `(U ι₁)ᵒᵖ` and `1 ∈ Δ[1]` to
`(U ι₀)ᵒᵖ`. -/
@[expose] def flipTensorOpIso (X : SSet.{u + 1}) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⊗ (Δ[1] : SSet.{u + 2}) ≅
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (X ⊗ (Δ[1] : SSet.{u + 1}))).op where
  hom :=
    { app := fun d ↦ ↾fun ⟨x, t⟩ ↦
        opObjEquiv.symm (ULift.up ⟨(opObjEquiv x).down,
          stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            ⟨fun i ↦ ((stdSimplex.objEquiv t).toOrderHom i.rev).rev, fun i j hij ↦
              Fin.rev_le_rev.2 ((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.rev_le_rev.2 hij))⟩)⟩)
      naturality := fun d d' f ↦ by
        ext ⟨x, t⟩
        apply opObjEquiv.injective
        apply ULift.ext
        apply Prod.ext
        · rfl
        · apply stdSimplex.objEquiv.injective
          ext i
          change (((stdSimplex.objEquiv t).toOrderHom (f.unop.toOrderHom i.rev)).rev : ℕ) =
            (((stdSimplex.objEquiv t).toOrderHom ((f.unop.toOrderHom i.rev).rev.rev)).rev : ℕ)
          rw [Fin.rev_rev] }
  inv :=
    { app := fun d ↦ ↾fun z ↦
        let p := (opObjEquiv z).down
        (opObjEquiv.symm (ULift.up p.1),
          stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            ⟨fun i ↦ ((stdSimplex.objEquiv p.2).toOrderHom i.rev).rev, fun i j hij ↦
              Fin.rev_le_rev.2
                ((stdSimplex.objEquiv p.2).toOrderHom.monotone (Fin.rev_le_rev.2 hij))⟩))
      naturality := fun d d' f ↦ by
        ext z
        apply Prod.ext
        · rfl
        · apply stdSimplex.objEquiv.injective
          ext i
          change (((stdSimplex.objEquiv (opObjEquiv z).down.2).toOrderHom
              ((f.unop.toOrderHom i.rev.rev).rev)).rev : ℕ) =
            (((stdSimplex.objEquiv (opObjEquiv z).down.2).toOrderHom
              ((f.unop.toOrderHom i).rev)).rev : ℕ)
          rw [Fin.rev_rev] }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, t⟩
    apply Prod.ext
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext i
      change ((((stdSimplex.objEquiv t).toOrderHom i.rev.rev).rev).rev : ℕ) =
        ((stdSimplex.objEquiv t).toOrderHom i : ℕ)
      rw [Fin.rev_rev, Fin.rev_rev]
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    apply opObjEquiv.injective; apply ULift.ext; apply Prod.ext
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext i
      change ((((stdSimplex.objEquiv (opObjEquiv z).down.2).toOrderHom i.rev.rev).rev).rev : ℕ) =
        ((stdSimplex.objEquiv (opObjEquiv z).down.2).toOrderHom i : ℕ)
      rw [Fin.rev_rev, Fin.rev_rev]

@[reassoc (attr := simp)]
theorem ι₀_comp_flipTensorOpIso_hom (X : SSet.{u + 1}) :
    SSet.ι₀ ≫ (flipTensorOpIso X).hom =
      opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.ι₁ : X ⟶ X ⊗ Δ[1])) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply opObjEquiv.injective; apply ULift.ext; apply Prod.ext
  · rfl
  · apply stdSimplex.objEquiv.injective; ext i; rfl

@[reassoc (attr := simp)]
theorem ι₁_comp_flipTensorOpIso_hom (X : SSet.{u + 1}) :
    SSet.ι₁ ≫ (flipTensorOpIso X).hom =
      opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.ι₀ : X ⟶ X ⊗ Δ[1])) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply opObjEquiv.injective; apply ULift.ext; apply Prod.ext
  · rfl
  · apply stdSimplex.objEquiv.injective; ext i; rfl

/-- Pulling back a large Cartesian fibration along `u : T ⟶ S` is classified by
`opFunctor.map u ≫ χ`. -/
private theorem classifiesLargeCartesian_pullback {E S T : SSet.{v + 1}} {p : E ⟶ S}
    {χ : S.op ⟶ catInfinity.{v}}
    (hχ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ)) (u : T ⟶ S) :
    ClassifiesLargeCartesianFibration (pullback.snd p u)
      (oppositeOfClassifier (opFunctor.map u ≫ χ)) := by
  have hnat : u ≫ oppositeOfClassifier χ = oppositeOfClassifier (opFunctor.map u ≫ χ) := by
    unfold oppositeOfClassifier
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    have h := (opFunctorCompOpFunctorIso.inv.naturality u).symm
    change u ≫ opFunctorCompOpFunctorIso.inv.app S =
      opFunctorCompOpFunctorIso.inv.app T ≫ opFunctor.map (opFunctor.map u) at h
    rw [h]; simp only [Category.assoc]
  rw [← hnat]
  have hqAmb := isCartesianFibration_ambientUniversalProjection.{v}
  have hqPb := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{v}.hom (oppositeOfClassifier χ)) hqAmb
  refine ⟨isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p u) hχ.1, ?_⟩
  refine (hχ.2.pullback_snd hχ.1 hqPb u).trans ?_
  let iso : pullback (pullback.snd ambientUniversalProjection.{v}.hom (oppositeOfClassifier χ)) u ≅
      pullback ambientUniversalProjection.{v}.hom (u ≫ oppositeOfClassifier χ) :=
    (pullbackCompIso ambientUniversalProjection.{v}.hom (oppositeOfClassifier χ) u).symm
  exact CartesianFibrationsEquivalent.of_iso iso (pullbackCompIso_inv_snd _ _ _)

private theorem isIso_homEdge_of_isIso_homMk {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (H : SSet.Homotopy f g)
    (hIso : IsIso (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H)))
    (x : A _⦋0⦌) : IsIso (SSet.HomotopyCategory.homMk (homEdge H x)) := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  let e := (functorSimplicialSetEdgeEquiv f g).symm H
  have hMap : IsIso (SSet.HomotopyCategory.homMk (e.map (evalAtVertex x B))) := by
    let F := SSet.mapHomotopyCategory (evalAtVertex x B)
    rcases hIso with ⟨⟨inv_e, hl, hr⟩⟩
    exact ⟨⟨F.map inv_e,
      (F.map_comp (SSet.HomotopyCategory.homMk e) inv_e).symm.trans
        ((congrArg F.map hl).trans (F.map_id _)),
      (F.map_comp inv_e (SSet.HomotopyCategory.homMk e)).symm.trans
        ((congrArg F.map hr).trans (F.map_id _))⟩⟩
  have he : (e.map (evalAtVertex x B)).edge = (homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine Eq.trans ?_ (homEdge_yoneda H x).symm
    refine (SSet.yonedaEquiv_symm_comp (X := (ihom A).obj B) e.edge (evalAtVertex x B)).symm.trans
      ((comp_evalAtVertex x _).trans (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) ?_))
    exact Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv A B ⦋1⦌) H.h
  have key {a b a' b' : B _⦋0⦌} (e₁ : SSet.Edge a b) (e₂ : SSet.Edge a' b')
      (h : e₁.edge = e₂.edge) (he₁ : IsIso (SSet.HomotopyCategory.homMk e₁)) :
      IsIso (SSet.HomotopyCategory.homMk e₂) := by
    obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg (B.δ 1) h).trans e₂.src_eq)
    obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans e₂.tgt_eq)
    rwa [← SSet.Edge.ext h]
  exact key _ _ he hMap

private theorem homEdge_comp_of_compStruct {A B : SSet.{v}} [B.Quasicategory]
    {f g h : A ⟶ B} {H₁ : SSet.Homotopy f g} {H₂ : SSet.Homotopy g h} {H₃ : SSet.Homotopy f h}
    (t : SSet.Edge.CompStruct ((functorSimplicialSetEdgeEquiv f g).symm H₁)
      ((functorSimplicialSetEdgeEquiv g h).symm H₂) ((functorSimplicialSetEdgeEquiv f h).symm H₃))
    (x : A _⦋0⦌) :
    SSet.HomotopyCategory.homMk (homEdge H₁ x) ≫ SSet.HomotopyCategory.homMk (homEdge H₂ x) =
      SSet.HomotopyCategory.homMk (homEdge H₃ x) := by
  let T := functorSimplicialSetSimplexEquiv A B ⦋2⦌ t.simplex
  have hT (i : Fin 3) (s : (functorSimplicialSet A B) _⦋1⦌) (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B)
      (h : (functorSimplicialSet A B).δ i t.simplex = s)
      (hs : s = (functorSimplicialSetSimplexEquiv A B ⦋1⦌).symm H) :
      (A ◁ stdSimplex.δ i) ≫ T = H := by
    have := functorSimplicialSetSimplexEquiv_naturality A B (SimplexCategory.δ i) t.simplex
    refine this.symm.trans ?_
    change functorSimplicialSetSimplexEquiv A B ⦋1⦌ ((functorSimplicialSet A B).δ i t.simplex) = H
    rw [h, hs, Equiv.apply_symm_apply]
  exact SSet.HomotopyCategory.homMk_comp_homMk (simplicialHomotopy_components_compStruct x T H₁ H₂ H₃
    (hT 2 _ _ t.d₂ rfl) (hT 0 _ _ t.d₀ rfl) (hT 1 _ _ t.d₁ rfl))

private def sqLeft : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := ↾fun ⟨a, b⟩ ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ if (stdSimplex.objEquiv a).toOrderHom i = 0 then
          (if (stdSimplex.objEquiv b).toOrderHom i = 0 then 0 else 1)
        else 2,
       fun i j hij ↦ by
        have ha : (stdSimplex.objEquiv a).toOrderHom i ≤ (stdSimplex.objEquiv a).toOrderHom j :=
          (stdSimplex.objEquiv a).toOrderHom.monotone hij
        have hb : (stdSimplex.objEquiv b).toOrderHom i ≤ (stdSimplex.objEquiv b).toOrderHom j :=
          (stdSimplex.objEquiv b).toOrderHom.monotone hij
        by_cases haj : (stdSimplex.objEquiv a).toOrderHom j = 0
        · have hai : (stdSimplex.objEquiv a).toOrderHom i = 0 :=
            le_antisymm (ha.trans haj.le) (Fin.zero_le _)
          simp only [hai, haj, ↓reduceIte]
          by_cases hbj : (stdSimplex.objEquiv b).toOrderHom j = 0
          · have hbi : (stdSimplex.objEquiv b).toOrderHom i = 0 :=
              le_antisymm (hb.trans hbj.le) (Fin.zero_le _)
            simp [hbi, hbj]
          · simp only [hbj, ↓reduceIte]
            split_ifs <;> decide
        · simp only [haj, ↓reduceIte]
          exact Fin.le_last _⟩)
  naturality _ _ _ := by
    ext ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

private def sqRight : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := ↾fun ⟨a, b⟩ ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ if (stdSimplex.objEquiv a).toOrderHom i = 0 then 0
        else (if (stdSimplex.objEquiv b).toOrderHom i = 0 then 1 else 2),
       fun i j hij ↦ by
        have ha : (stdSimplex.objEquiv a).toOrderHom i ≤ (stdSimplex.objEquiv a).toOrderHom j :=
          (stdSimplex.objEquiv a).toOrderHom.monotone hij
        have hb : (stdSimplex.objEquiv b).toOrderHom i ≤ (stdSimplex.objEquiv b).toOrderHom j :=
          (stdSimplex.objEquiv b).toOrderHom.monotone hij
        by_cases hai : (stdSimplex.objEquiv a).toOrderHom i = 0
        · simp only [hai, ↓reduceIte]
          exact Fin.zero_le _
        · have haj : (stdSimplex.objEquiv a).toOrderHom j ≠ 0 := by
            intro h; exact hai (le_antisymm (ha.trans h.le) (Fin.zero_le _))
          simp only [hai, haj, ↓reduceIte]
          by_cases hbj : (stdSimplex.objEquiv b).toOrderHom j = 0
          · have hbi : (stdSimplex.objEquiv b).toOrderHom i = 0 :=
              le_antisymm (hb.trans hbj.le) (Fin.zero_le _)
            simp [hbi, hbj]
          · simp only [hbj, ↓reduceIte]
            split_ifs <;> decide⟩)
  naturality _ _ _ := by
    ext ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

private theorem isIso_homMk_of_edge_const {B : SSet.{v}} [B.Quasicategory]
    {a b : B _⦋0⦌} (e : SSet.Edge a b) (y : B _⦋0⦌)
    (he : SSet.yonedaEquiv.symm e.edge = SSet.const y) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have he' : e.edge = (SSet.Edge.id y).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [he]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ B.map φ.op y)
      (by apply SimplexCategory.Hom.ext; ext1; funext i; exact Subsingleton.elim (α := Fin 1) _ _)
  have ha : a = y := e.src_eq.symm.trans ((congrArg (B.δ 1) he').trans (SSet.Edge.id y).src_eq)
  have hb : b = y := e.tgt_eq.symm.trans ((congrArg (B.δ 0) he').trans (SSet.Edge.id y).tgt_eq)
  subst ha; subst hb
  rw [SSet.Edge.ext he', SSet.HomotopyCategory.homMk_id]
  infer_instance

private theorem areHomotopic_of_comp_isIso_left {A B : SSet.{v}} [B.Quasicategory]
    {f g h : A ⟶ B} {H₀ : SSet.Homotopy f g} {H₁ : SSet.Homotopy g h} {H₂ : SSet.Homotopy f h}
    (hComp : SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₀) ≫
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv g h).symm H₁) =
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f h).symm H₂))
    (hIso : IsIso (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₀))) :
    AreHomotopic H₂.h H₁.h := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    hComp
  let T := functorSimplicialSetSimplexEquiv A B ⦋2⦌ t.simplex
  have hT (i : Fin 3) (s : (functorSimplicialSet A B) _⦋1⦌) (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B)
      (h : (functorSimplicialSet A B).δ i t.simplex = s)
      (hs : s = (functorSimplicialSetSimplexEquiv A B ⦋1⦌).symm H) :
      (A ◁ stdSimplex.δ i) ≫ T = H := by
    have := functorSimplicialSetSimplexEquiv_naturality A B (SimplexCategory.δ i) t.simplex
    refine this.symm.trans ?_
    change functorSimplicialSetSimplexEquiv A B ⦋1⦌ ((functorSimplicialSet A B).δ i t.simplex) = H
    rw [h, hs, Equiv.apply_symm_apply]
  let m₀ : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := H₀.h
  let m₁ : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := H₁.h
  let m₂ : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := H₂.h
  have hT2 : (A ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = m₀ := hT 2 _ _ t.d₂ rfl
  have hT0 : (A ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = m₁ := hT 0 _ _ t.d₀ rfl
  have hT1 : (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = m₂ := hT 1 _ _ t.d₁ rfl
  have hSq0 : SSet.ι₀ ≫ sqLeft.{v} = stdSimplex.δ (1 : Fin 3) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
    have h0 : (stdSimplex.objEquiv ((SSet.ι₀.app d a).2)).toOrderHom i = 0 := rfl
    change (if (stdSimplex.objEquiv a).toOrderHom i = 0 then
        (if (stdSimplex.objEquiv ((SSet.ι₀.app d a).2)).toOrderHom i = 0 then (0 : Fin 3) else 1)
      else 2) = (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom i)
    simp only [h0, ↓reduceIte]
    rcases fin_two_cases ((stdSimplex.objEquiv a).toOrderHom i) with ha | ha <;>
      simp only [ha, ↓reduceIte] <;> decide
  have hSq1 : SSet.ι₁ ≫ sqLeft.{v} = stdSimplex.δ (0 : Fin 3) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
    have h1 : (stdSimplex.objEquiv ((SSet.ι₁.app d a).2)).toOrderHom i = 1 := rfl
    change (if (stdSimplex.objEquiv a).toOrderHom i = 0 then
        (if (stdSimplex.objEquiv ((SSet.ι₁.app d a).2)).toOrderHom i = 0 then (0 : Fin 3) else 1)
      else 2) = (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom i)
    simp only [h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rcases fin_two_cases ((stdSimplex.objEquiv a).toOrderHom i) with ha | ha <;>
      simp only [ha, ↓reduceIte] <;> decide
  let K : SSet.Homotopy m₂ m₁ :=
    { h := (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T
      h₀ := by
        change SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T = m₂
        have h : SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) =
            A ◁ (SSet.ι₀ ≫ sqLeft.{v}) := by
          rw [← Category.assoc]
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, whiskerLeft_snd]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, a⟩
            rfl
        calc SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T
            = (SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v})) ≫ T := by
              simp only [Category.assoc]
          _ = (A ◁ (SSet.ι₀ ≫ sqLeft.{v})) ≫ T := congrArg (· ≫ T) h
          _ = m₂ := by rw [hSq0, hT1]
      h₁ := by
        change SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T = m₁
        have h : SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) =
            A ◁ (SSet.ι₁ ≫ sqLeft.{v}) := by
          rw [← Category.assoc]
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, whiskerLeft_snd]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, a⟩
            rfl
        calc SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T
            = (SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v})) ≫ T := by
              simp only [Category.assoc]
          _ = (A ◁ (SSet.ι₁ ≫ sqLeft.{v})) ≫ T := congrArg (· ≫ T) h
          _ = m₁ := by rw [hSq1, hT0]
      rel := ((SSet.Subcomplex.isInitialBot (X := A ⊗ (Δ[1] : SSet.{v}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }
  refine areHomotopic_of_homotopy K fun ⟨x, k⟩ ↦ ?_
  have hk : k = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv k) :=
    (Equiv.symm_apply_apply stdSimplex.obj₀Equiv k).symm
  rcases fin_two_cases (stdSimplex.obj₀Equiv k) with hk0 | hk1
  · have hEdge : (homEdge K ⟨x, k⟩).edge = (homEdge H₀ x).edge := by
      apply SSet.yonedaEquiv.symm.injective
      refine (homEdge_yoneda K ⟨x, k⟩).trans ?_
      refine Eq.trans ?_ (homEdge_yoneda H₀ x).symm
      change lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
          (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T =
        lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ m₀
      have hMap : lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
          (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) =
          lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ (A ◁ stdSimplex.δ (2 : Fin 3)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
          exact SSet.const_comp (x, k) (fst A (Δ[1] : SSet.{v}))
        · simp only [Category.assoc, whiskerLeft_snd]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
          have hki : (stdSimplex.objEquiv
              ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 0 := by
            change (stdSimplex.objEquiv ((SSet.const k).app d b)).toOrderHom i = 0
            rw [hk, hk0]; rfl
          change (if (stdSimplex.objEquiv
              ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 0 then
              (if (stdSimplex.objEquiv b).toOrderHom i = 0 then (0 : Fin 3) else 1)
            else 2) =
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((stdSimplex.objEquiv b).toOrderHom i)
          simp only [hki, ↓reduceIte]
          rcases fin_two_cases ((stdSimplex.objEquiv b).toOrderHom i) with hb | hb <;>
            simp only [hb, ↓reduceIte] <;> decide
      calc lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
            (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) ≫ T
          = (lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
              (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v})) ≫ T := by
            simp only [Category.assoc]
        _ = (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ (A ◁ stdSimplex.δ (2 : Fin 3))) ≫ T :=
            congrArg (· ≫ T) hMap
        _ = lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ m₀ := by
            rw [Category.assoc, hT2]
    have key {a b a' b' : B _⦋0⦌} (e₁ : SSet.Edge a b) (e₂ : SSet.Edge a' b')
        (he : e₁.edge = e₂.edge) (he₂ : IsIso (SSet.HomotopyCategory.homMk e₂)) :
        IsIso (SSet.HomotopyCategory.homMk e₁) := by
      obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg (B.δ 1) he).trans e₂.src_eq)
      obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg (B.δ 0) he).trans e₂.tgt_eq)
      rwa [SSet.Edge.ext he]
    exact key _ _ hEdge (isIso_homEdge_of_isIso_homMk H₀ hIso x)
  · refine isIso_homMk_of_edge_const (homEdge K ⟨x, k⟩)
      (T.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 2)) ?_
    refine (homEdge_yoneda K ⟨x, k⟩).trans ?_
    have hMap : lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
        (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v}) =
        SSet.const (x, stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
      apply Prod.ext
      · rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
        have hki : (stdSimplex.objEquiv
            ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 1 := by
          change (stdSimplex.objEquiv ((SSet.const k).app d b)).toOrderHom i = 1
          rw [hk, hk1]; rfl
        change (if (stdSimplex.objEquiv
            ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 0 then
            (if (stdSimplex.objEquiv b).toOrderHom i = 0 then (0 : Fin 3) else 1)
          else 2) = _
        rw [hki]; rfl
    calc lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫ K.h
        = (lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
            (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqLeft.{v})) ≫ T := by
          dsimp only [K]; simp only [Category.assoc]
      _ = SSet.const (x, stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ T := congrArg (· ≫ T) hMap
      _ = SSet.const (T.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 2)) := SSet.const_comp _ _

private theorem areHomotopic_of_comp_isIso_right {A B : SSet.{v}} [B.Quasicategory]
    {f g h : A ⟶ B} {H₀ : SSet.Homotopy f g} {H₁ : SSet.Homotopy g h} {H₂ : SSet.Homotopy f h}
    (hComp : SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₀) ≫
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv g h).symm H₁) =
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f h).symm H₂))
    (hIso : IsIso (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv g h).symm H₁))) :
    AreHomotopic H₀.h H₂.h := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    hComp
  let T := functorSimplicialSetSimplexEquiv A B ⦋2⦌ t.simplex
  have hT (i : Fin 3) (s : (functorSimplicialSet A B) _⦋1⦌) (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B)
      (h : (functorSimplicialSet A B).δ i t.simplex = s)
      (hs : s = (functorSimplicialSetSimplexEquiv A B ⦋1⦌).symm H) :
      (A ◁ stdSimplex.δ i) ≫ T = H := by
    have := functorSimplicialSetSimplexEquiv_naturality A B (SimplexCategory.δ i) t.simplex
    refine this.symm.trans ?_
    change functorSimplicialSetSimplexEquiv A B ⦋1⦌ ((functorSimplicialSet A B).δ i t.simplex) = H
    rw [h, hs, Equiv.apply_symm_apply]
  let m₀ : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := H₀.h
  let m₁ : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := H₁.h
  let m₂ : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := H₂.h
  have hT2 : (A ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = m₀ := hT 2 _ _ t.d₂ rfl
  have hT0 : (A ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = m₁ := hT 0 _ _ t.d₀ rfl
  have hT1 : (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = m₂ := hT 1 _ _ t.d₁ rfl
  have hSq0 : SSet.ι₀ ≫ sqRight.{v} = stdSimplex.δ (2 : Fin 3) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
    have h0 : (stdSimplex.objEquiv ((SSet.ι₀.app d a).2)).toOrderHom i = 0 := rfl
    change (if (stdSimplex.objEquiv a).toOrderHom i = 0 then (0 : Fin 3)
      else (if (stdSimplex.objEquiv ((SSet.ι₀.app d a).2)).toOrderHom i = 0 then 1 else 2)) =
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom i)
    simp only [h0, ↓reduceIte]
    rcases fin_two_cases ((stdSimplex.objEquiv a).toOrderHom i) with ha | ha <;>
      simp only [ha, ↓reduceIte] <;> decide
  have hSq1 : SSet.ι₁ ≫ sqRight.{v} = stdSimplex.δ (1 : Fin 3) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
    have h1 : (stdSimplex.objEquiv ((SSet.ι₁.app d a).2)).toOrderHom i = 1 := rfl
    change (if (stdSimplex.objEquiv a).toOrderHom i = 0 then (0 : Fin 3)
      else (if (stdSimplex.objEquiv ((SSet.ι₁.app d a).2)).toOrderHom i = 0 then 1 else 2)) =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom i)
    simp only [h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rcases fin_two_cases ((stdSimplex.objEquiv a).toOrderHom i) with ha | ha <;>
      simp only [ha, ↓reduceIte] <;> decide
  let K : SSet.Homotopy m₀ m₂ :=
    { h := (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T
      h₀ := by
        change SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T = m₀
        have h : SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) =
            A ◁ (SSet.ι₀ ≫ sqRight.{v}) := by
          rw [← Category.assoc]
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, whiskerLeft_snd]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, a⟩
            rfl
        calc SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T
            = (SSet.ι₀ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v})) ≫ T := by
              simp only [Category.assoc]
          _ = (A ◁ (SSet.ι₀ ≫ sqRight.{v})) ≫ T := congrArg (· ≫ T) h
          _ = m₀ := by rw [hSq0, hT2]
      h₁ := by
        change SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T = m₂
        have h : SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) =
            A ◁ (SSet.ι₁ ≫ sqRight.{v}) := by
          rw [← Category.assoc]
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, whiskerLeft_snd]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, a⟩
            rfl
        calc SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T
            = (SSet.ι₁ ≫ (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v})) ≫ T := by
              simp only [Category.assoc]
          _ = (A ◁ (SSet.ι₁ ≫ sqRight.{v})) ≫ T := congrArg (· ≫ T) h
          _ = m₂ := by rw [hSq1, hT1]
      rel := ((SSet.Subcomplex.isInitialBot (X := A ⊗ (Δ[1] : SSet.{v}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }
  refine areHomotopic_of_homotopy K fun ⟨x, k⟩ ↦ ?_
  have hk : k = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv k) :=
    (Equiv.symm_apply_apply stdSimplex.obj₀Equiv k).symm
  rcases fin_two_cases (stdSimplex.obj₀Equiv k) with hk0 | hk1
  · refine isIso_homMk_of_edge_const (homEdge K ⟨x, k⟩)
      (T.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 0)) ?_
    refine (homEdge_yoneda K ⟨x, k⟩).trans ?_
    have hMap : lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
        (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) =
        SSet.const (x, stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
      apply Prod.ext
      · rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
        have hki : (stdSimplex.objEquiv
            ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 0 := by
          change (stdSimplex.objEquiv ((SSet.const k).app d b)).toOrderHom i = 0
          rw [hk, hk0]; rfl
        change (if (stdSimplex.objEquiv
            ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 0 then
            (0 : Fin 3)
          else (if (stdSimplex.objEquiv b).toOrderHom i = 0 then 1 else 2)) = _
        rw [hki]; rfl
    calc lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫ K.h
        = (lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
            (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v})) ≫ T := by
          dsimp only [K]; simp only [Category.assoc]
      _ = SSet.const (x, stdSimplex.obj₀Equiv.symm (0 : Fin 3)) ≫ T := congrArg (· ≫ T) hMap
      _ = SSet.const (T.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 0)) := SSet.const_comp _ _
  · have hEdge : (homEdge K ⟨x, k⟩).edge = (homEdge H₁ x).edge := by
      apply SSet.yonedaEquiv.symm.injective
      refine (homEdge_yoneda K ⟨x, k⟩).trans ?_
      refine Eq.trans ?_ (homEdge_yoneda H₁ x).symm
      change lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
          (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T =
        lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ m₁
      have hMap : lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
          (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) =
          lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
          exact SSet.const_comp (x, k) (fst A (Δ[1] : SSet.{v}))
        · simp only [Category.assoc, whiskerLeft_snd]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext1; funext i
          have hki : (stdSimplex.objEquiv
              ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 1 := by
            change (stdSimplex.objEquiv ((SSet.const k).app d b)).toOrderHom i = 1
            rw [hk, hk1]; rfl
          change (if (stdSimplex.objEquiv
              ((SSet.const (X := (Δ[1] : SSet.{v})) (Y := A ⊗ (Δ[1] : SSet.{v})) (x, k)).app d b).2).toOrderHom i = 0 then
              (0 : Fin 3)
            else (if (stdSimplex.objEquiv b).toOrderHom i = 0 then 1 else 2)) =
            (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv b).toOrderHom i)
          simp only [hki, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          rcases fin_two_cases ((stdSimplex.objEquiv b).toOrderHom i) with hb | hb <;>
            simp only [hb, ↓reduceIte] <;> decide
      calc lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
            (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v}) ≫ T
          = (lift (SSet.const (x, k)) (𝟙 (Δ[1] : SSet.{v})) ≫
              (α_ A (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (A ◁ sqRight.{v})) ≫ T := by
            simp only [Category.assoc]
        _ = (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ (A ◁ stdSimplex.δ (0 : Fin 3))) ≫ T :=
            congrArg (· ≫ T) hMap
        _ = lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ m₁ := by
            rw [Category.assoc, hT0]
    have key {a b a' b' : B _⦋0⦌} (e₁ : SSet.Edge a b) (e₂ : SSet.Edge a' b')
        (he : e₁.edge = e₂.edge) (he₂ : IsIso (SSet.HomotopyCategory.homMk e₂)) :
        IsIso (SSet.HomotopyCategory.homMk e₁) := by
      obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg (B.δ 1) he).trans e₂.src_eq)
      obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg (B.δ 0) he).trans e₂.tgt_eq)
      rwa [SSet.Edge.ext he]
    exact key _ _ hEdge (isIso_homEdge_of_isIso_homMk H₁ hIso x)

private theorem exists_homotopy_areHomotopic_of_endpoints {A B : SSet.{v}} [B.Quasicategory]
    {f₀ f₁ : A ⟶ B} (H_raw : A ⊗ (Δ[1] : SSet.{v}) ⟶ B)
    (hHom0 : AreHomotopic f₀ (SSet.ι₀ ≫ H_raw))
    (hHom1 : AreHomotopic (SSet.ι₁ ≫ H_raw) f₁) :
    ∃ H : SSet.Homotopy f₀ f₁, AreHomotopic H_raw H.h := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  let g₀ : A ⟶ B := SSet.ι₀ ≫ H_raw
  let g₁ : A ⟶ B := SSet.ι₁ ≫ H_raw
  let H_mid : SSet.Homotopy g₀ g₁ :=
    { h := H_raw
      h₀ := rfl
      h₁ := rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
        (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }
  rw [AreHomotopic] at hHom0 hHom1
  obtain ⟨iso0⟩ := hHom0
  obtain ⟨e₀, he₀⟩ := exists_homMk_eq iso0.hom
  let H₀ : SSet.Homotopy f₀ g₀ := functorSimplicialSetEdgeEquiv f₀ g₀ e₀
  have hIso0 : IsIso (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f₀ g₀).symm H₀)) := by
    dsimp only [H₀]; rw [Equiv.symm_apply_apply, he₀]; infer_instance
  obtain ⟨iso1⟩ := hHom1
  obtain ⟨e₁, he₁⟩ := exists_homMk_eq iso1.hom
  let H₁ : SSet.Homotopy g₁ f₁ := functorSimplicialSetEdgeEquiv g₁ f₁ e₁
  have hIso1 : IsIso (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv g₁ f₁).symm H₁)) := by
    dsimp only [H₁]; rw [Equiv.symm_apply_apply, he₁]; infer_instance
  obtain ⟨e₀₁, he₀₁⟩ := exists_homMk_eq
    (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f₀ g₀).symm H₀) ≫
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv g₀ g₁).symm H_mid))
  obtain ⟨H₀₁, hH₀₁eq⟩ := (functorSimplicialSetEdgeEquiv f₀ g₁).symm.surjective e₀₁
  rw [← hH₀₁eq] at he₀₁
  have hH01 : AreHomotopic H₀₁.h H_mid.h := areHomotopic_of_comp_isIso_left he₀₁.symm hIso0
  have hMid : H_mid.h = H_raw := rfl
  rw [hMid] at hH01
  obtain ⟨e_all, he_all⟩ := exists_homMk_eq
    (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f₀ g₁).symm H₀₁) ≫
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv g₁ f₁).symm H₁))
  obtain ⟨H_all, hHallEq⟩ := (functorSimplicialSetEdgeEquiv f₀ f₁).symm.surjective e_all
  rw [← hHallEq] at he_all
  have hHall : AreHomotopic H₀₁.h H_all.h := areHomotopic_of_comp_isIso_right he_all.symm hIso1
  exact ⟨H_all, hH01.symm.trans hHall⟩

/-- If two simplicial homotopies `H₁, H₂ : SSet.Homotopy f g` represent the same morphism in the
homotopy category of the functor quasicategory `Fun(A, B)`, then their underlying cylinder maps
`H₁.h, H₂.h : A ⊗ Δ[1] ⟶ B` are homotopic in `Fun(A ⊗ Δ[1], B)`. -/
theorem areHomotopic_of_functorCategory_homMk_eq {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} {H₁ H₂ : SSet.Homotopy f g}
    (hEq : SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₁) =
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₂)) :
    AreHomotopic H₁.h H₂.h := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  let H_id : SSet.Homotopy f f := functorSimplicialSetEdgeEquiv f f (SSet.Edge.id _)
  have hId : SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f f).symm H_id) =
      𝟙 (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv A B).symm f)) := by
    dsimp only [H_id]
    rw [Equiv.symm_apply_apply, SSet.HomotopyCategory.homMk_id]
  have hComp : SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f f).symm H_id) ≫
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₁) =
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H₂) := by
    rw [hId, Category.id_comp, hEq]
  have hIso : IsIso (SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f f).symm H_id)) := by
    rw [hId]; infer_instance
  exact (areHomotopic_of_comp_isIso_left hComp hIso).symm

/-- The canonical Cartesian-edge-preserving morphism
`Fun(Δ¹, X) ⟶ pullback (targetEval Y) f^*` induced by a geometric morphism
`f : GeometricMorphism Y X`. -/
@[expose] def relSlicePhi {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    (ihom (Δ[1] : SSet.{u + 1})).obj X ⟶ pullback (targetEval Y) f.inverseImage :=
  pullback.lift ((ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage) (targetEval X)
    (arrowEndpoint_postcomp (1 : Fin 2) f.inverseImage)

@[reassoc (attr := simp)]
theorem relSlicePhi_fst {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    relSlicePhi f ≫ pullback.fst (targetEval Y) f.inverseImage =
      (ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relSlicePhi_snd {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    relSlicePhi f ≫ pullback.snd (targetEval Y) f.inverseImage = targetEval X :=
  pullback.lift_snd _ _ _

private theorem isCartesianFibration_relSliceCorr {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    IsCartesianFibration (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  have hp₁ : IsCartesianFibration (targetEval X) := isCartesianFibration_targetEval f.targetTopos
  have hpY : IsCartesianFibration (targetEval Y) := isCartesianFibration_targetEval f.sourceTopos
  have hp₀ : IsCartesianFibration (pullback.snd (targetEval Y) f.inverseImage) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Y) f.inverseImage) hpY
  refine isCartesianFibration_relCorrProj (relSlicePhi f) (relSlicePhi_snd f) hp₀ hp₁ fun e he ↦ ?_
  refine isCartesianEdge_of_isPullback
    (IsPullback.of_hasPullback (targetEval Y) f.inverseImage) (e ≫ relSlicePhi f) ?_
  rw [Category.assoc, show relSlicePhi f ≫ pullback.fst (targetEval Y) f.inverseImage =
      (ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage from pullback.lift_fst _ _ _]
  rw [isCartesianEdge_targetEval_iff_isPullbackSquare f.targetTopos] at he
  rw [isCartesianEdge_targetEval_iff_isPullbackSquare f.sourceTopos]
  rw [uncurry_natural_right e f.inverseImage]
  exact isPullbackSquare_postcomp_of_isLeftExact f.leftExact he

private theorem isLTopMorphism_pullbackTargetEval {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (eS : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (g₀ : pullback (pullback.snd (targetEval Y) f.inverseImage) (edgeEndpointPoint eS 1) ⟶
      pullback (pullback.snd (targetEval Y) f.inverseImage) (edgeEndpointPoint eS 0))
    (hg₀ : (IntervalCorrespondence.ofEdge
      (pullback.snd (targetEval Y) f.inverseImage) eS).IsAssociatedRight g₀) :
    IsLTopMorphism.{u} g₀ := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  have hpY : IsCartesianFibration (targetEval Y) := isCartesianFibration_targetEval f.sourceTopos
  have hp₀ : IsCartesianFibration (pullback.snd (targetEval Y) f.inverseImage) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Y) f.inverseImage) hpY
  let isoE : pullback (pullback.snd (targetEval Y) f.inverseImage) eS ≅
      pullback (targetEval Y) (eS ≫ f.inverseImage) :=
    (pullbackCompIso (targetEval Y) f.inverseImage eS).symm
  have hisoE_snd : isoE.hom ≫ pullback.snd (targetEval Y) (eS ≫ f.inverseImage) =
      pullback.snd (pullback.snd (targetEval Y) f.inverseImage) eS :=
    pullbackCompIso_inv_snd (targetEval Y) f.inverseImage eS
  let : InnerFibration (pullback.snd (targetEval Y) f.inverseImage) := hp₀.1
  let : InnerFibration (targetEval Y) := hpY.1
  let : (pullback (pullback.snd (targetEval Y) f.inverseImage) (edgeEndpointPoint eS 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback (pullback.snd (targetEval Y) f.inverseImage) (edgeEndpointPoint eS 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback (targetEval Y) (edgeEndpointPoint (eS ≫ f.inverseImage) 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval Y) _)
  let : (pullback (targetEval Y) (edgeEndpointPoint (eS ≫ f.inverseImage) 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval Y) _)
  have hpYEdge : IsCartesianFibration (pullback.snd (targetEval Y) (eS ≫ f.inverseImage)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hpY
  obtain ⟨gY, hgY⟩ := (arrowPullbackCorrespondence (eS ≫ f.inverseImage)).exists_isAssociatedRight hpYEdge
  obtain ⟨φY, hφY, -⟩ := exists_etaleGeometricMorphism_arrowPullback f.sourceTopos (eS ≫ f.inverseImage) hgY
  have hgYM : IsLTopMorphism.{u} gY := by
    rw [← hφY]; exact ⟨fun q hq ↦ φY.adjunction.isColimitDiagram_comp q hq,
      φY.leftExact.preservesFiniteLimits⟩
  obtain ⟨a, b, ha, hb, hSq⟩ := areEquivalentFunctors_associatedRight_of_isoOver hpYEdge isoE hisoE_snd hg₀ hgY
  exact (isLTopMorphism_comp_iff_of_categoricalEquivalence_right g₀ hb).1
    ((isLTopMorphism_iff_of_areHomotopic hSq).2
      ((isLTopMorphism_of_categoricalEquivalence ha).comp hgYM))

private theorem exists_LTop_classifier_relSlice {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    ∃ χRel : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (X ⊗ (Δ[1] : SSet.{u + 1}))).op ⟶
        (LTop.{u} : SSet.{u + 2}),
      ClassifiesLargeCartesianFibration
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)))
        (oppositeOfClassifier (χRel ≫ LTop.{u}.ι)) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  let p₁ := targetEval X
  let p₀ := pullback.snd (targetEval Y) f.inverseImage
  let Φ := relSlicePhi f
  have hΦ : Φ ≫ p₀ = p₁ := relSlicePhi_snd f
  have hp₁ : IsCartesianFibration p₁ := isCartesianFibration_targetEval f.targetTopos
  have hpY : IsCartesianFibration (targetEval Y) := isCartesianFibration_targetEval f.sourceTopos
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Y) f.inverseImage) hpY
  have hRelCart : IsCartesianFibration (relCorrProj p₀ Φ) := isCartesianFibration_relSliceCorr f
  have hFib₀ (s : (Δ[0] : SSet.{u + 1}) ⟶ X) : IsInfinityTopos.{u, u + 1} (pullback p₀ s) := by
    let iso : pullback p₀ s ≅ fixedTargetArrowFiber (s ≫ f.inverseImage) :=
      (pullbackCompIso (targetEval Y) f.inverseImage s).symm
    have hs : s ≫ f.inverseImage = SSet.const (SSet.yonedaEquiv (s ≫ f.inverseImage)) := by
      apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const _).symm
    let : InnerFibration p₀ := hp₀.1
    let : (pullback p₀ s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p₀ s)
    let : InnerFibration (targetEval Y) := hpY.1
    let : (fixedTargetArrowFiber (s ≫ f.inverseImage)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (targetEval Y) _)
    exact isInfinityTopos_of_categoricalEquivalence (categoricalEquivalences.of_isIso iso.inv)
      (hs ▸ isInfinityTopos_targetEvalFiber f.sourceTopos _)
  have hFib₁ (s : (Δ[0] : SSet.{u + 1}) ⟶ X) : IsInfinityTopos.{u, u + 1} (pullback p₁ s) := by
    have hs : s = SSet.const (SSet.yonedaEquiv s) := by
      apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const _).symm
    rw [hs]; exact isInfinityTopos_targetEvalFiber f.targetTopos _
  have hPull₁ (eS : (Δ[1] : SSet.{u + 1}) ⟶ X)
      (g₁ : pullback p₁ (edgeEndpointPoint eS 1) ⟶ pullback p₁ (edgeEndpointPoint eS 0))
      (hg₁ : (IntervalCorrespondence.ofEdge p₁ eS).IsAssociatedRight g₁) :
      IsLTopMorphism.{u} g₁ := by
    obtain ⟨φX, hφX, -⟩ := exists_etaleGeometricMorphism_arrowPullback f.targetTopos eS hg₁
    rw [← hφX]
    exact ⟨fun q hq ↦ φX.adjunction.isColimitDiagram_comp q hq,
      φX.leftExact.preservesFiniteLimits⟩
  refine exists_LTop_classifier_of_small hRelCart (fun t ↦ ?_) (fun e g hg ↦ ?_)
  · let : InnerFibration (relCorrProj p₀ Φ) := hRelCart.1
    rcases point_factor_ι₀_or_ι₁ t with ht | ht
    · rw [ht]
      let : (pullback (relCorrProj p₀ Φ) ((t ≫ fst X Δ[1]) ≫ SSet.ι₀)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd _ _)
      let iso := relCorrVertexFiberZeroIso p₀ Φ (t ≫ fst X Δ[1])
      let : InnerFibration p₀ := hp₀.1
      let : (pullback p₀ (t ≫ fst X Δ[1])).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₀ _)
      exact isInfinityTopos_of_categoricalEquivalence (categoricalEquivalences.of_isIso iso.inv)
        (hFib₀ (t ≫ fst X Δ[1]))
    · rw [ht]
      let : (pullback (relCorrProj p₀ Φ) ((t ≫ fst X Δ[1]) ≫ SSet.ι₁)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd _ _)
      let iso := relCorrVertexFiberOneIso p₀ Φ hΦ (t ≫ fst X Δ[1])
      let : InnerFibration p₁ := hp₁.1
      let : (pullback p₁ (t ≫ fst X Δ[1])).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₁ _)
      exact isInfinityTopos_of_categoricalEquivalence (categoricalEquivalences.of_isIso iso.inv)
        (hFib₁ (t ≫ fst X Δ[1]))
  · let : InnerFibration (relCorrProj p₀ Φ) := hRelCart.1
    let : (pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    let : (pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    let eS := e ≫ fst X Δ[1]
    rcases intervalEdge_cases_local (e ≫ snd X Δ[1]) with h0 | hId | h1
    · have he : e = eS ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
        · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const]; exact h0
      let : InnerFibration p₀ := hp₀.1
      let : (pullback p₀ (edgeEndpointPoint eS 1)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₀ _)
      let : (pullback p₀ (edgeEndpointPoint eS 0)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₀ _)
      obtain ⟨g₀, hg₀⟩ := (IntervalCorrespondence.ofEdge p₀ eS).exists_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p₀ eS) hp₀)
      have h0M : IsLTopMorphism.{u} g₀ := isLTopMorphism_pullbackTargetEval f eS g₀ hg₀
      let isoP : pullback (relCorrProj p₀ Φ) e ≅ pullback p₀ eS :=
        eqToIso (congrArg (fun u : (Δ[1] : SSet.{u + 1}) ⟶ X ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) he) ≪≫
        pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₀ eS ≪≫
        pullbackIsoOfIsoOver (relCorrPullbackZeroIso p₀ Φ) (relCorrPullbackZeroIso_hom_p₀ p₀ Φ) eS
      have hisoP_snd : isoP.hom ≫ pullback.snd p₀ eS = pullback.snd (relCorrProj p₀ Φ) e := by
        dsimp only [isoP]
        simp only [Iso.trans_hom, Category.assoc]
        rw [pullbackIsoOfIsoOver_hom_snd, pullbackCompIso_hom_snd]
        exact eqToIso_pullback_hom_snd (relCorrProj p₀ Φ) he
      obtain ⟨a, b, ha, hb, hSq⟩ := areEquivalentFunctors_associatedRight_of_isoOver
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p₀ eS) hp₀)
        isoP hisoP_snd hg hg₀
      exact (isLTopMorphism_comp_iff_of_categoricalEquivalence_right g hb).1
        ((isLTopMorphism_iff_of_areHomotopic hSq).2
          ((isLTopMorphism_of_categoricalEquivalence ha).comp h0M))
    · let : InnerFibration p₀ := hp₀.1
      let : InnerFibration p₁ := hp₁.1
      let : (pullback p₀ (edgeEndpointPoint eS 1)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₀ _)
      let : (pullback p₀ (edgeEndpointPoint eS 0)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₀ _)
      let : (pullback p₁ (edgeEndpointPoint eS 1)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₁ _)
      obtain ⟨g₀, hg₀⟩ := (IntervalCorrespondence.ofEdge p₀ eS).exists_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p₀ eS) hp₀)
      have h0M : IsLTopMorphism.{u} g₀ := isLTopMorphism_pullbackTargetEval f eS g₀ hg₀
      have hgMix := relCorrProj_associatedRight_mixed Φ hΦ hp₀ e hId hg₀
      have hHom := (IntervalCorrespondence.ofEdge (relCorrProj p₀ Φ) e).areHomotopic_of_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hRelCart) hg hgMix
      let isoY : pullback p₀ (edgeEndpointPoint eS 1) ≅
          fixedTargetArrowFiber (edgeEndpointPoint eS 1 ≫ f.inverseImage) :=
        (pullbackCompIso (targetEval Y) f.inverseImage (edgeEndpointPoint eS 1)).symm
      let : InnerFibration (targetEval Y) := hpY.1
      let : (fixedTargetArrowFiber (edgeEndpointPoint eS 1 ≫ f.inverseImage)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (targetEval Y) _)
      let Φ₁ : pullback p₁ (edgeEndpointPoint eS 1) ⟶ pullback p₀ (edgeEndpointPoint eS 1) :=
        pullback.lift (pullback.fst p₁ _ ≫ Φ) (pullback.snd p₁ _)
          (by rw [Category.assoc, hΦ, pullback.condition])
      have hΦ₁_eq : Φ₁ ≫ isoY.hom = SliceAdjunction.arrowSliceMap (edgeEndpointPoint eS 1) f.inverseImage := by
        apply pullback.hom_ext
        · dsimp only [isoY, Φ₁]
          rw [Category.assoc, Iso.symm_hom,
            show (pullbackCompIso (targetEval Y) f.inverseImage (edgeEndpointPoint eS 1)).inv ≫
                pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint eS 1 ≫ f.inverseImage) =
              pullback.fst p₀ (edgeEndpointPoint eS 1) ≫ pullback.fst (targetEval Y) f.inverseImage from
              pullbackCompIso_inv_fst (targetEval Y) f.inverseImage (edgeEndpointPoint eS 1),
            pullback.lift_fst_assoc, Category.assoc,
            show Φ ≫ pullback.fst (targetEval Y) f.inverseImage =
              (ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage from pullback.lift_fst _ _ _]
          exact (SliceAdjunction.arrowSliceMap_fst _ _).symm
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hΦ₁M : IsLTopMorphism.{u} Φ₁ :=
        (isLTopMorphism_comp_iff_of_categoricalEquivalence_right Φ₁
          (categoricalEquivalences.of_isIso isoY.hom)).1
          (hΦ₁_eq ▸ isLTopMorphism_arrowSliceMap f (edgeEndpointPoint eS 1))
      have h1eq : edgeEndpointPoint e 1 = edgeEndpointPoint eS 1 ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
          exact (edgeEndpointPoint_map_comp e (fst X Δ[1]) 1).symm
        · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const, edgeEndpointPoint_one, Category.assoc,
            hId, Category.comp_id, stdSimplex.δ_zero_eq_const]
      have h0eq : edgeEndpointPoint e 0 = edgeEndpointPoint eS 0 ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
          exact (edgeEndpointPoint_map_comp e (fst X Δ[1]) 0).symm
        · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const, edgeEndpointPoint_zero, Category.assoc,
            hId, Category.comp_id, stdSimplex.δ_one_eq_const]
      let φ₁ : pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 1) ≅
          pullback p₁ (edgeEndpointPoint eS 1) :=
        eqToIso (congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h1eq) ≪≫
          relCorrVertexFiberOneIso p₀ Φ hΦ (edgeEndpointPoint eS 1)
      let φ₀ : pullback (relCorrProj p₀ Φ) (edgeEndpointPoint e 0) ≅
          pullback p₀ (edgeEndpointPoint eS 0) :=
        eqToIso (congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) h0eq) ≪≫
          relCorrVertexFiberZeroIso p₀ Φ (edgeEndpointPoint eS 0)
      exact (isLTopMorphism_iff_of_areHomotopic hHom).2
        ((isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.of_isIso φ₁.hom)).comp
          (hΦ₁M.comp (h0M.comp
            (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.of_isIso φ₀.inv)))))
    · have he : e = eS ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
        · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const]; exact h1
      let : InnerFibration p₁ := hp₁.1
      let : (pullback p₁ (edgeEndpointPoint eS 1)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₁ _)
      let : (pullback p₁ (edgeEndpointPoint eS 0)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd p₁ _)
      obtain ⟨g₁, hg₁⟩ := (IntervalCorrespondence.ofEdge p₁ eS).exists_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p₁ eS) hp₁)
      have h1M : IsLTopMorphism.{u} g₁ := hPull₁ eS g₁ hg₁
      let isoP : pullback (relCorrProj p₀ Φ) e ≅ pullback p₁ eS :=
        eqToIso (congrArg (fun u : (Δ[1] : SSet.{u + 1}) ⟶ X ⊗ Δ[1] ↦ pullback (relCorrProj p₀ Φ) u) he) ≪≫
        pullbackCompIso (relCorrProj p₀ Φ) SSet.ι₁ eS ≪≫
        pullbackIsoOfIsoOver (relCorrPullbackOneIso p₀ Φ hΦ) (relCorrPullbackOneIso_hom_p₁ p₀ Φ hΦ) eS
      have hisoP_snd : isoP.hom ≫ pullback.snd p₁ eS = pullback.snd (relCorrProj p₀ Φ) e := by
        dsimp only [isoP]
        simp only [Iso.trans_hom, Category.assoc]
        rw [pullbackIsoOfIsoOver_hom_snd, pullbackCompIso_hom_snd]
        exact eqToIso_pullback_hom_snd (relCorrProj p₀ Φ) he
      obtain ⟨a, b, ha, hb, hSq⟩ := areEquivalentFunctors_associatedRight_of_isoOver
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p₁ eS) hp₁)
        isoP hisoP_snd hg hg₁
      exact (isLTopMorphism_comp_iff_of_categoricalEquivalence_right g hb).1
        ((isLTopMorphism_iff_of_areHomotopic hSq).2
          ((isLTopMorphism_of_categoricalEquivalence ha).comp h1M))

/-- **Base-change natural transformation on `LTop`.** For every geometric morphism
`f : GeometricMorphism.{u, u + 1} Y X` (with inverse image `f^* : X ⟶ Y`), there is a natural
transformation `H : etaleSliceFunctor f.targetTopos ⟹ (U f^*)ᵒᵖ ≫ etaleSliceFunctor f.sourceTopos`
in `LTop.{u}` whose opposite-flipped map `(flipTensorOpIso X).inv ≫ H.h` classifies the relative
Cartesian correspondence `relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)`
over `X ⊗ Δ[1]`. -/
theorem exists_etaleSliceComparison {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    ∃ H : SSet.Homotopy (etaleSliceFunctor f.targetTopos)
        (opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
          etaleSliceFunctor f.sourceTopos),
      ClassifiesLargeCartesianFibration
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)))
        (oppositeOfClassifier (((flipTensorOpIso X).inv ≫ H.h) ≫ LTop.{u}.ι)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let p₁ := targetEval X
  let p₀ := pullback.snd (targetEval Y) f.inverseImage
  let Φ := relSlicePhi f
  have hΦ : Φ ≫ p₀ = p₁ := relSlicePhi_snd f
  have hp₁ : IsCartesianFibration p₁ := isCartesianFibration_targetEval f.targetTopos
  have hpY : IsCartesianFibration (targetEval Y) := isCartesianFibration_targetEval f.sourceTopos
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Y) f.inverseImage) hpY
  obtain ⟨χRel, hχRel⟩ := exists_LTop_classifier_relSlice f
  let H_raw : (U.obj X).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    (flipTensorOpIso X).hom ≫ χRel
  have hAt0 : ClassifiesLargeCartesianFibration (U.map p₁)
      (oppositeOfClassifier ((SSet.ι₀ ≫ H_raw) ≫ LTop.{u}.ι)) := by
    have hpb := classifiesLargeCartesian_pullback hχRel (U.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1]))
    have hEqC : opFunctor.map (U.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1])) ≫ χRel ≫ LTop.{u}.ι =
        (SSet.ι₀ ≫ H_raw) ≫ LTop.{u}.ι := by
      dsimp only [H_raw]
      rw [← Category.assoc, ← Category.assoc, ι₀_comp_flipTensorOpIso_hom]
    rw [hEqC] at hpb
    let iso1 : U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ≅
        pullback (U.map (relCorrProj p₀ Φ)) (U.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1])) :=
      U.mapIso (relCorrPullbackOneIso p₀ Φ hΦ).symm ≪≫
        ((IsPullback.of_hasPullback (relCorrProj p₀ Φ) (SSet.ι₁ : X ⟶ X ⊗ Δ[1])).map U).isoPullback
    have hiso1 : iso1.hom ≫ pullback.snd (U.map (relCorrProj p₀ Φ)) (U.map SSet.ι₁) = U.map p₁ := by
      dsimp only [iso1]
      rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd, Functor.mapIso_hom,
        ← U.map_comp]
      congr 1
      rw [Iso.symm_hom, Iso.inv_comp_eq, relCorrPullbackOneIso_hom_p₁]
    exact ⟨isCartesianFibration_uliftFunctor_map hp₁,
      (CartesianFibrationsEquivalent.of_iso iso1 hiso1).trans hpb.2⟩
  have hAt1 : ClassifiesLargeCartesianFibration (U.map p₀)
      (oppositeOfClassifier ((SSet.ι₁ ≫ H_raw) ≫ LTop.{u}.ι)) := by
    have hpb := classifiesLargeCartesian_pullback hχRel (U.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1]))
    have hEqC : opFunctor.map (U.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1])) ≫ χRel ≫ LTop.{u}.ι =
        (SSet.ι₁ ≫ H_raw) ≫ LTop.{u}.ι := by
      dsimp only [H_raw]
      rw [← Category.assoc, ← Category.assoc, ι₁_comp_flipTensorOpIso_hom]
    rw [hEqC] at hpb
    let iso0 : U.obj (pullback (targetEval Y) f.inverseImage) ≅
        pullback (U.map (relCorrProj p₀ Φ)) (U.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1])) :=
      U.mapIso (relCorrPullbackZeroIso p₀ Φ).symm ≪≫
        ((IsPullback.of_hasPullback (relCorrProj p₀ Φ) (SSet.ι₀ : X ⟶ X ⊗ Δ[1])).map U).isoPullback
    have hiso0 : iso0.hom ≫ pullback.snd (U.map (relCorrProj p₀ Φ)) (U.map SSet.ι₀) = U.map p₀ := by
      dsimp only [iso0]
      rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd, Functor.mapIso_hom,
        ← U.map_comp]
      congr 1
      rw [Iso.symm_hom, Iso.inv_comp_eq, relCorrPullbackZeroIso_hom_p₀]
    exact ⟨isCartesianFibration_uliftFunctor_map hp₀,
      (CartesianFibrationsEquivalent.of_iso iso0 hiso0).trans hpb.2⟩
  have hAt1Target : ClassifiesLargeCartesianFibration (U.map p₀)
      (oppositeOfClassifier ((opFunctor.map (U.map f.inverseImage) ≫
        etaleSliceFunctor f.sourceTopos) ≫ LTop.{u}.ι)) := by
    have hpb := classifiesLargeCartesian_pullback (classifies_etaleSliceFunctor f.sourceTopos)
      (U.map f.inverseImage)
    rw [Category.assoc]
    let isoPb : U.obj (pullback (targetEval Y) f.inverseImage) ≅
        pullback (U.map (targetEval Y)) (U.map f.inverseImage) :=
      ((IsPullback.of_hasPullback (targetEval Y) f.inverseImage).map U).isoPullback
    have hisoPb : isoPb.hom ≫ pullback.snd (U.map (targetEval Y)) (U.map f.inverseImage) = U.map p₀ :=
      IsPullback.isoPullback_hom_snd _
    exact ⟨isCartesianFibration_uliftFunctor_map hp₀,
      (CartesianFibrationsEquivalent.of_iso isoPb hisoPb).trans hpb.2⟩
  have hHom0 : AreHomotopic (etaleSliceFunctor f.targetTopos) (SSet.ι₀ ≫ H_raw) :=
    areHomotopic_LTop_classifiers (classifies_etaleSliceFunctor f.targetTopos) hAt0
  have hHom1 : AreHomotopic (SSet.ι₁ ≫ H_raw)
      (opFunctor.map (U.map f.inverseImage) ≫ etaleSliceFunctor f.sourceTopos) :=
    areHomotopic_LTop_classifiers hAt1 hAt1Target
  obtain ⟨H_all, hEqRaw⟩ := exists_homotopy_areHomotopic_of_endpoints H_raw hHom0 hHom1
  have hEqChi : AreHomotopic χRel ((flipTensorOpIso X).inv ≫ H_all.h) := by
    have h := hEqRaw.comp_left (flipTensorOpIso X).inv
    dsimp only [H_raw] at h
    simpa only [Iso.inv_hom_id_assoc] using h
  refine ⟨H_all, hχRel.of_areHomotopic (areHomotopic_oppositeOfClassifier_iff.2
    (hEqChi.comp_right LTop.{u}.ι))⟩

/-- The chosen base-change natural transformation
`etaleSliceFunctor f.targetTopos ⟹ (U f^*)ᵒᵖ ≫ etaleSliceFunctor f.sourceTopos` in `LTop.{u}`. -/
def etaleSliceComparison {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    SSet.Homotopy (etaleSliceFunctor f.targetTopos)
      (opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor f.sourceTopos) :=
  (exists_etaleSliceComparison f).choose

/-- **Classification certificate for `etaleSliceComparison`.** The opposite-flipped map
`(flipTensorOpIso X).inv ≫ (etaleSliceComparison f).h` classifies the relative Cartesian
correspondence `relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)` over
`X ⊗ Δ[1]` in `LTop.{u}`. -/
theorem classifies_etaleSliceComparison {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)))
      (oppositeOfClassifier
        (((flipTensorOpIso X).inv ≫ (etaleSliceComparison f).h) ≫ LTop.{u}.ι)) :=
  (exists_etaleSliceComparison f).choose_spec

/-- **Uniqueness up to homotopy of `etaleSliceComparison`.** Any natural transformation
`H : etaleSliceFunctor f.targetTopos ⟹ (U f^*)ᵒᵖ ≫ etaleSliceFunctor f.sourceTopos` whose
opposite-flipped map classifies the same relative Cartesian correspondence is homotopic to
`(etaleSliceComparison f).h`. -/
theorem areHomotopic_etaleSliceComparison {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (H : SSet.Homotopy (etaleSliceFunctor f.targetTopos)
      (opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor f.sourceTopos))
    (hH : ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (relCorrProj (pullback.snd (targetEval Y) f.inverseImage) (relSlicePhi f)))
      (oppositeOfClassifier (((flipTensorOpIso X).inv ≫ H.h) ≫ LTop.{u}.ι))) :
    AreHomotopic H.h (etaleSliceComparison f).h := by
  have h := (areHomotopic_LTop_classifiers hH (classifies_etaleSliceComparison f)).comp_left
    (flipTensorOpIso X).hom
  simpa only [Iso.hom_inv_id_assoc] using h

end GlobalEtaleSliceFunctors

/-! ### Section 4: HTT Notation 6.3.5.19, Definition 6.3.5.22, and Remark 6.3.5.23 on `LTop` -/

section LTopSheavesAndUniversalMorphisms

/-- The family of étale slice functors `etaleSliceFamily i : (U i.space)ᵒᵖ ⟶ LTop.{u}` indexed
by all ∞-topoi in universe `u`. -/
@[expose] def etaleSliceFamily (i : ToposObj.{u}) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj i.space).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
  etaleSliceFunctor i.isTopos

/-- **HTT Notation 6.3.5.19 (sheaf condition on `LTop`).** A functor
`F : LTop.{u} ⟶ spaces.{u + 1}` is a *sheaf* if for every ∞-topos `X` in universe `u`, the
restricted functor `F_X = etaleSliceFunctor hX ≫ F : (U X)ᵒᵖ ⟶ spaces.{u + 1}` preserves all
`u`-small limits. -/
@[expose] def IsLTopSheaf (F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}) : Prop :=
  IsToposPresheafSheaf.{u} etaleSliceFamily.{u} F

/-- **Canonical independence from the choice of classifier.** `IsLTopSheaf F` holds if and only if
for every ∞-topos `X` and *every* classifying functor `χ : (U X)ᵒᵖ ⟶ LTop.{u}` of `targetEval X`,
the composite `χ ≫ F` preserves `u`-small limits. -/
theorem isLTopSheaf_iff_of_classifier (F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}) :
    IsLTopSheaf.{u} F ↔
      ∀ (X : SSet.{u + 1}), IsInfinityTopos.{u, u + 1} X →
        ∀ (χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ (LTop.{u} : SSet.{u + 2})),
          ClassifiesLargeCartesianFibration
            ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval X))
            (oppositeOfClassifier (χ ≫ LTop.{u}.ι)) →
          UniversalToposSheafMorphisms.PreservesSmallLimits.{u} (χ ≫ F) := by
  constructor
  · intro hF X hX χ hχ
    have hHom : AreHomotopic (χ ≫ F) (etaleSliceFunctor hX ≫ F) :=
      (areHomotopic_etaleSliceFunctor hX hχ).comp_right F
    intro K _ q hq
    exact (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left q)).2 (hF ⟨X, hX⟩ q hq)
  · intro h i
    exact h i.space i.isTopos (etaleSliceFunctor i.isTopos) (classifies_etaleSliceFunctor i.isTopos)

/-- **HTT Notation 6.3.5.19.** The full subcategory `Shv̂(LTopᵒᵖ)` of `Fun(LTop.{u}, spaces.{u + 1})`
spanned by the sheaves (`IsLTopSheaf`). -/
@[expose] def lTopSheaves :
    ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Subcomplex :=
  sheavesOnLTop.{u} etaleSliceFamily.{u} spaces.{u + 1}

theorem mem_lTopSheaves_obj_zero (v : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌) :
    v ∈ lTopSheaves.{u}.obj (op ⦋0⦌) ↔
      IsLTopSheaf.{u} ((functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm v) :=
  mem_sheavesOnLTop_obj_zero.{u} etaleSliceFamily.{u} spaces.{u + 1} v

instance quasicategory_lTopSheaves : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_sheavesOnLTop.{u} etaleSliceFamily.{u} spaces.{u + 1}

/-- `lTopSheaves` admits finite limits, computed pointwise in `spaces.{u + 1}`. -/
theorem admitsFiniteColimits_op_lTopSheaves :
    AdmitsFiniteColimits (lTopSheaves.{u} : SSet.{u + 2}).op :=
  admitsFiniteColimits_op_sheavesOnLTop.{u} etaleSliceFamily.{u} admitsFiniteColimits_op_spaces

/-- **HTT Notation 6.3.5.19 / Lemma 6.3.5.21.** For every ∞-topos `X` in universe `u`, the
restriction functor `F ↦ F_X` from `Shv̂(LTopᵒᵖ)` to `Shv_{Ŝ}(X) = largeSheaves X`. -/
abbrev lTopSheafRestriction {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (lTopSheaves.{u} : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
  UniversalToposSheafMorphisms.sheafRestriction.{u} etaleSliceFamily.{u} spaces.{u + 1} ⟨X, hX⟩

@[reassoc]
theorem lTopSheafRestriction_ι {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι =
      lTopSheaves.{u}.ι ≫ (pre (etaleSliceFunctor hX)).app spaces.{u + 1} :=
  sheafRestriction_ι.{u} etaleSliceFamily.{u} spaces.{u + 1} ⟨X, hX⟩

/-- `lTopSheafRestriction hX` is unconditionally left exact (part of HTT Lemma 6.3.5.21). -/
theorem isLeftExact_lTopSheafRestriction {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact (lTopSheafRestriction.{u} hX) :=
  isLeftExact_sheafRestriction.{u} etaleSliceFamily.{u} admitsFiniteColimits_op_spaces ⟨X, hX⟩

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image comparison transformation `F_X ⟶ f̂_* F_Y` on `lTopSheaves`, induced by
precomposition with `etaleSliceComparison f : U(X)ᵒᵖ ⊗ Δ[1] ⟶ LTop.{u}`. -/
def lTopDirectImageComparison {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    SSet.Homotopy (lTopSheafRestriction.{u} f.targetTopos)
      (lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let L : SSet.{u + 2} := LTop.{u}
  let Sh : SSet.{u + 2} := lTopSheaves.{u}
  let ShX : ((ihom ((U.obj X).op)).obj spaces.{u + 1}).Subcomplex :=
    limitPreservingFunctors.{u} (U.obj X) spaces.{u + 1}
  let ηH : (U.obj X).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶ L := (etaleSliceComparison f).h
  have hη0 : SSet.ι₀ ≫ ηH = etaleSliceFunctor f.targetTopos := (etaleSliceComparison f).h₀
  have hη1 : SSet.ι₁ ≫ ηH =
      opFunctor.map (U.map f.inverseImage) ≫ etaleSliceFunctor f.sourceTopos :=
    (etaleSliceComparison f).h₁
  let evalMap : (U.obj X).op ⊗ (Sh ⊗ (Δ[1] : SSet.{u + 2})) ⟶ spaces.{u + 1} :=
    lift
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ ηH)
      (snd _ _ ≫ fst _ _ ≫ lTopSheaves.{u}.ι) ≫
    (ihom.ev L).app spaces.{u + 1}
  let αAmb : Sh ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (ihom ((U.obj X).op)).obj spaces.{u + 1} := curry evalMap
  have hAmb0 : SSet.ι₀ ≫ αAmb =
      lTopSheafRestriction.{u} f.targetTopos ≫ ShX.ι := by
    apply uncurry_injective
    dsimp only [αAmb]
    rw [uncurry_natural_left, uncurry_curry,
      show lTopSheafRestriction.{u} f.targetTopos ≫ ShX.ι =
        lTopSheaves.{u}.ι ≫ (pre (etaleSliceFunctor f.targetTopos)).app spaces.{u + 1} from
        lTopSheafRestriction_ι f.targetTopos]
    dsimp only [evalMap]
    rw [← Category.id_comp ((pre _).app _), uncurry_natural_left, uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc ((U.obj X).op ◁ SSet.ι₀),
      ← Category.assoc ((U.obj X).op ◁ lTopSheaves.{u}.ι)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc ((U.obj X).op ◁ SSet.ι₀),
        show (U.obj X).op ◁ SSet.ι₀ ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst (U.obj X).op Sh ≫ SSet.ι₀ by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀_fst]
        · simp [SSet.ι₀_snd, SSet.comp_const], Category.assoc, hη0,
        whiskerRight_fst, whiskerLeft_fst_assoc]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₀_fst_assoc]
      rw [whiskerRight_snd, whiskerLeft_snd]
  have hAmb1 : SSet.ι₁ ≫ αAmb =
      (lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f) ≫ ShX.ι := by
    let : X.Quasicategory := f.targetTopos.quasicategory
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    let ShY : ((ihom ((U.obj Y).op)).obj spaces.{u + 1}).Subcomplex :=
      limitPreservingFunctors.{u} (U.obj Y) spaces.{u + 1}
    have hDI : largeDirectImage.{u} f ≫ ShX.ι =
        ShY.ι ≫ (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1} :=
      largeSheavesPrecomp_ι f.inverseImage (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq)
    have hResY : lTopSheafRestriction.{u} f.sourceTopos ≫ ShY.ι =
        lTopSheaves.{u}.ι ≫ (pre (etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1} :=
      lTopSheafRestriction_ι f.sourceTopos
    have hpreComp : (pre (etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1} ≫
        (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1} =
        (pre (opFunctor.map (U.map f.inverseImage) ≫ etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1} := by
      apply uncurry_injective
      rw [uncurry_pre_app, ← Category.id_comp ((pre (etaleSliceFunctor f.sourceTopos)).app _),
        uncurry_pre_app, ← Category.id_comp ((pre (_ ≫ _)).app _), uncurry_pre_app,
        ← Category.assoc, MonoidalCategory.comp_whiskerRight]
    have hRHS : (lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f) ≫ ShX.ι =
        lTopSheaves.{u}.ι ≫
          (pre (opFunctor.map (U.map f.inverseImage) ≫ etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1} := by
      calc (lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f) ≫ ShX.ι
          = lTopSheafRestriction.{u} f.sourceTopos ≫ (largeDirectImage.{u} f ≫ ShX.ι) :=
              Category.assoc _ _ _
        _ = lTopSheafRestriction.{u} f.sourceTopos ≫
              (ShY.ι ≫ (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1}) :=
              congrArg (lTopSheafRestriction.{u} f.sourceTopos ≫ ·) hDI
        _ = (lTopSheafRestriction.{u} f.sourceTopos ≫ ShY.ι) ≫
              (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1} :=
              (Category.assoc _ _ _).symm
        _ = (lTopSheaves.{u}.ι ≫ (pre (etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1}) ≫
              (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1} :=
              congrArg (· ≫ (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1}) hResY
        _ = lTopSheaves.{u}.ι ≫
              ((pre (etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1} ≫
                (pre (opFunctor.map (U.map f.inverseImage))).app spaces.{u + 1}) :=
              Category.assoc _ _ _
        _ = lTopSheaves.{u}.ι ≫
              (pre (opFunctor.map (U.map f.inverseImage) ≫ etaleSliceFunctor f.sourceTopos)).app spaces.{u + 1} :=
              congrArg (lTopSheaves.{u}.ι ≫ ·) hpreComp
    rw [hRHS]
    apply uncurry_injective
    dsimp only [αAmb, evalMap]
    rw [uncurry_natural_left, uncurry_curry,
      ← Category.id_comp ((pre _).app _), uncurry_natural_left, uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc ((U.obj X).op ◁ SSet.ι₁),
      ← Category.assoc ((U.obj X).op ◁ lTopSheaves.{u}.ι)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc ((U.obj X).op ◁ SSet.ι₁),
        show (U.obj X).op ◁ SSet.ι₁ ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst (U.obj X).op Sh ≫ SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁_fst]
        · simp [SSet.ι₁_snd, SSet.comp_const], Category.assoc, hη1,
        whiskerRight_fst, whiskerLeft_fst_assoc]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₁_fst_assoc]
      rw [whiskerRight_snd, whiskerLeft_snd]
  have hRange : Subcomplex.range αAmb ≤ ShX := by
    change Subcomplex.range αAmb ≤ fullSubcategory _ _
    apply range_le_fullSubcategory_of_vertices
    intro v
    rcases v with ⟨F, t⟩
    have ht : t = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv t) :=
      (Equiv.symm_apply_apply stdSimplex.obj₀Equiv t).symm
    rcases fin_two_cases (stdSimplex.obj₀Equiv t) with hi0 | hi1
    · have hv : (F, t) = SSet.ι₀.app (op ⦋0⦌) F := by
        change (F, t) = (F, stdSimplex.obj₀Equiv.symm 0)
        exact Prod.ext rfl (ht.trans (congrArg stdSimplex.obj₀Equiv.symm hi0))
      have hev := ConcreteCategory.congr_hom (NatTrans.congr_app hAmb0 (op ⦋0⦌)) F
      change αAmb.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) F) =
        (ShX.ι.app (op ⦋0⦌)) ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) F) at hev
      rw [hv, hev]
      exact (mem_limitPreservingFunctors_obj_zero.{u} (U.obj X) spaces.{u + 1} _).1
        ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) F).property
    · have hv : (F, t) = SSet.ι₁.app (op ⦋0⦌) F := by
        change (F, t) = (F, stdSimplex.obj₀Equiv.symm 1)
        exact Prod.ext rfl (ht.trans (congrArg stdSimplex.obj₀Equiv.symm hi1))
      have hev := ConcreteCategory.congr_hom (NatTrans.congr_app hAmb1 (op ⦋0⦌)) F
      change αAmb.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) F) =
        (ShX.ι.app (op ⦋0⦌))
          (((lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f)).app (op ⦋0⦌) F) at hev
      rw [hv, hev]
      exact (mem_limitPreservingFunctors_obj_zero.{u} (U.obj X) spaces.{u + 1} _).1
        (((lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f)).app (op ⦋0⦌) F).property
  exact
    { h := Subcomplex.lift αAmb hRange
      h₀ := by
        change SSet.ι₀ ≫ Subcomplex.lift αAmb hRange = lTopSheafRestriction.{u} f.targetTopos
        exact (cancel_mono ShX.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι, hAmb0])
      h₁ := by
        change SSet.ι₁ ≫ Subcomplex.lift αAmb hRange =
          lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f
        exact (cancel_mono ShX.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι, hAmb1])
      rel := ((SSet.Subcomplex.isInitialBot (X := Sh)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- **Public characterizing equation for `lTopDirectImageComparison`.** Postcomposing
`(lTopDirectImageComparison f).h` with the subcomplex inclusion `largeSheaves X ↪ printedPresheaves X`
equals the curried evaluation of `lTopSheaves` along `(etaleSliceComparison f).h`. -/
@[reassoc]
theorem lTopDirectImageComparison_h_ι {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    (lTopDirectImageComparison.{u} f).h ≫ (largeSheaves.{u} X).ι =
      curry
        (lift
          (lift (fst (((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op)
              ((lTopSheaves.{u} : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2})))
            (snd _ _ ≫ snd _ _) ≫ (etaleSliceComparison.{u} f).h)
          (snd _ _ ≫ fst _ _ ≫ lTopSheaves.{u}.ι) ≫
        (ihom.ev (LTop.{u} : SSet.{u + 2})).app spaces.{u + 1}) := by
  dsimp only [lTopDirectImageComparison]
  exact Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Uncurried characterizing equation for `lTopDirectImageComparison`.** Uncurrying
`(lTopDirectImageComparison f).h ≫ (largeSheaves X).ι` yields the evaluation of `lTopSheaves`
along `(etaleSliceComparison f).h`, usable from downstream `module`s via plain public imports. -/
theorem uncurry_lTopDirectImageComparison_h_ι {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    uncurry ((lTopDirectImageComparison.{u} f).h ≫ (largeSheaves.{u} X).ι) =
      lift
        (lift (fst (((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op)
            ((lTopSheaves.{u} : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2})))
          (snd _ _ ≫ snd _ _) ≫ (etaleSliceComparison.{u} f).h)
        (snd _ _ ≫ fst _ _ ≫ lTopSheaves.{u}.ι) ≫
      (ihom.ev (LTop.{u} : SSet.{u + 2})).app spaces.{u + 1} := by
  rw [lTopDirectImageComparison_h_ι, uncurry_curry]

/-- Postcomposition of `lTopDirectImageComparison f` with `(largeGeometricMorphism f).inverseImage`,
as a natural transformation
`lTopSheafRestriction f.targetTopos ≫ f̂^* ⟹ lTopSheafRestriction f.sourceTopos ≫ (f̂_* ≫ f̂^*)`. -/
@[expose] def lTopDirectImagePostcomp {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    SSet.Homotopy
      (lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (lTopSheafRestriction.{u} f.sourceTopos ≫
        largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage) where
  h := (homotopyPostcomp (largeGeometricMorphism.{u} f).inverseImage
    (lTopDirectImageComparison.{u} f)).h
  h₀ := (homotopyPostcomp (largeGeometricMorphism.{u} f).inverseImage
    (lTopDirectImageComparison.{u} f)).h₀
  h₁ := ((homotopyPostcomp (largeGeometricMorphism.{u} f).inverseImage
    (lTopDirectImageComparison.{u} f)).h₁).trans (Category.assoc _ _ _)
  rel := ((SSet.Subcomplex.isInitialBot (X := (lTopSheaves.{u} : SSet.{u + 2}))).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _

/-- Precomposition of a counit `ε : f̂_* ≫ f̂^* ⟹ 𝟙 (largeSheaves Y)` with
`lTopSheafRestriction f.sourceTopos`, as a natural transformation
`lTopSheafRestriction f.sourceTopos ≫ (f̂_* ≫ f̂^*) ⟹ lTopSheafRestriction f.sourceTopos`. -/
@[expose] def lTopCounitPrecomp {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (ε : SSet.Homotopy
      (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (𝟙 (largeSheaves.{u} Y : SSet.{u + 2}))) :
    SSet.Homotopy
      (lTopSheafRestriction.{u} f.sourceTopos ≫
        largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (lTopSheafRestriction.{u} f.sourceTopos) where
  h := (homotopyPrecomp (lTopSheafRestriction.{u} f.sourceTopos) ε).h
  h₀ := (homotopyPrecomp (lTopSheafRestriction.{u} f.sourceTopos) ε).h₀
  h₁ := ((homotopyPrecomp (lTopSheafRestriction.{u} f.sourceTopos) ε).h₁).trans
    (Category.comp_id _)
  rel := ((SSet.Subcomplex.isInitialBot (X := (lTopSheaves.{u} : SSet.{u + 2}))).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _

/-- **Adjunct base-change comparison transformation (HTT Definition 6.3.5.22).**
For every geometric morphism `f : GeometricMorphism.{u, u + 1} Y X`, composing
`lTopDirectImagePostcomp f : f̂^* F_X ⟶ f̂^* f̂_* F_Y` with `lTopCounitPrecomp f ε : f̂^* f̂_* F_Y ⟶ F_Y`
for a counit `ε` of `f̂^* ⊣ f̂_*` (HTT Remark 6.3.5.18) in the functor quasicategory
`Fun(lTopSheaves, largeSheaves Y)` yields a natural transformation
`θ : lTopSheaves ⊗ Δ[1] ⟶ largeSheaves Y` certified both at the functor-quasicategory level
(fixing the 2-cell of `inducedLTopSquare f α` up to homotopy) and objectwise at every sheaf `F`. -/
theorem exists_lTopBaseChangeComparison {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    ∃ θ : SSet.Homotopy
        (lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage)
        (lTopSheafRestriction.{u} f.sourceTopos),
      ∃ ε : SSet.Homotopy
          (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
          (𝟙 (largeSheaves.{u} Y : SSet.{u + 2})),
        (SSet.HomotopyCategory.homMk
            ((functorSimplicialSetEdgeEquiv _ _).symm (lTopDirectImagePostcomp.{u} f)) ≫
          SSet.HomotopyCategory.homMk
            ((functorSimplicialSetEdgeEquiv _ _).symm (lTopCounitPrecomp.{u} f ε)) =
          SSet.HomotopyCategory.homMk
            ((functorSimplicialSetEdgeEquiv _ _).symm θ)) ∧
        (∀ (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌),
          SSet.HomotopyCategory.homMk
            ((homEdge (lTopDirectImageComparison.{u} f) F).map (largeGeometricMorphism.{u} f).inverseImage) ≫
          SSet.HomotopyCategory.homMk
            (homEdge ε ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) F)) =
          SSet.HomotopyCategory.homMk (homEdge θ F)) ∧
        (∀ (a : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌)
           (b : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌),
          Function.Bijective
            fun g : SSet.HomotopyCategory.mk a ⟶
                SSet.HomotopyCategory.mk ((largeDirectImage.{u} f).app (op ⦋0⦌) b) ↦
              ((SSet.mapHomotopyCategory (largeGeometricMorphism.{u} f).inverseImage).map g ≫
                SSet.HomotopyCategory.homMk (homEdge ε b) :
                SSet.HomotopyCategory.mk
                  (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) a) ⟶
                  SSet.HomotopyCategory.mk b)) := by
  have hAdj : IsQuasicategoryLeftAdjoint
      (largeGeometricMorphism.{u} f).inverseImage (largeDirectImage.{u} f) :=
    (largeGeometricMorphism.{u} f).adjunction
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨ε, -, hBij⟩ := exists_counit η hη
  let : (functorSimplicialSet (lTopSheaves.{u} : SSet.{u + 2})
      (largeSheaves.{u} Y : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory (lTopSheaves.{u} : SSet.{u + 2})
      (largeSheaves.{u} Y : SSet.{u + 2})
  obtain ⟨e, he⟩ := exists_homMk_eq
    (SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopDirectImagePostcomp.{u} f)) ≫
      SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopCounitPrecomp.{u} f ε)))
  obtain ⟨θ, rfl⟩ := (functorSimplicialSetEdgeEquiv _ _).symm.surjective e
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    he.symm
  refine ⟨θ, ε, he.symm, fun F ↦ ?_, hBij⟩
  have h1 : homEdge (lTopDirectImagePostcomp.{u} f) F =
      (homEdge (lTopDirectImageComparison.{u} f) F).map (largeGeometricMorphism.{u} f).inverseImage := by
    apply SSet.Edge.ext; apply SSet.yonedaEquiv.symm.injective
    refine (homEdge_yoneda (lTopDirectImagePostcomp.{u} f) F).trans ?_
    exact (homEdge_yoneda (homotopyPostcomp _ (lTopDirectImageComparison.{u} f)) F).symm.trans
      (congrArg (SSet.yonedaEquiv.symm ∘ SSet.Edge.edge)
        (homEdge_homotopyPostcomp (largeGeometricMorphism.{u} f).inverseImage
          (lTopDirectImageComparison.{u} f) F))
  have h2 : homEdge (lTopCounitPrecomp.{u} f ε) F =
      homEdge ε ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) F) := by
    apply SSet.Edge.ext; apply SSet.yonedaEquiv.symm.injective
    refine (homEdge_yoneda (lTopCounitPrecomp.{u} f ε) F).trans ?_
    exact (homEdge_yoneda (homotopyPrecomp (lTopSheafRestriction.{u} f.sourceTopos) ε) F).symm.trans
      (congrArg (SSet.yonedaEquiv.symm ∘ SSet.Edge.edge)
        (homEdge_homotopyPrecomp (lTopSheafRestriction.{u} f.sourceTopos) ε F))
  rw [← h1, ← h2]
  exact homEdge_comp_of_compStruct t F

/-- The chosen base-change comparison homotopy
`lTopSheafRestriction f.targetTopos ≫ f̂^* ⟹ lTopSheafRestriction f.sourceTopos`
of HTT Definition 6.3.5.22. -/
def lTopBaseChangeComparisonHomotopy {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    SSet.Homotopy
      (lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (lTopSheafRestriction.{u} f.sourceTopos) :=
  (exists_lTopBaseChangeComparison f).choose

/-- The chosen base-change comparison transformation
`lTopBaseChangeComparison f : lTopSheaves ⊗ Δ[1] ⟶ largeSheaves Y` of HTT Definition 6.3.5.22. -/
@[expose] def lTopBaseChangeComparison {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    (lTopSheaves.{u} : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (largeSheaves.{u} Y : SSet.{u + 2}) :=
  (lTopBaseChangeComparisonHomotopy f).h

@[reassoc (attr := simp)]
theorem lTopBaseChangeComparison_zero {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    SSet.ι₀ ≫ lTopBaseChangeComparison.{u} f =
      lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage :=
  (lTopBaseChangeComparisonHomotopy f).h₀

@[reassoc (attr := simp)]
theorem lTopBaseChangeComparison_one {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    SSet.ι₁ ≫ lTopBaseChangeComparison.{u} f =
      lTopSheafRestriction.{u} f.sourceTopos :=
  (lTopBaseChangeComparisonHomotopy f).h₁

/-- **Functor-quasicategory and objectwise adjunctness of `lTopBaseChangeComparison f`.**
The chosen base-change comparison `lTopBaseChangeComparisonHomotopy f` realizes the composite
`lTopDirectImagePostcomp f ≫ lTopCounitPrecomp f ε` in the homotopy category of the functor
quasicategory `Fun(lTopSheaves, largeSheaves Y)` (and hence also objectwise at every sheaf `F`)
for a counit `ε` of `(largeGeometricMorphism f).inverseImage ⊣ largeDirectImage f`. -/
theorem lTopBaseChangeComparison_adjunct {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    ∃ ε : SSet.Homotopy
        (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
        (𝟙 (largeSheaves.{u} Y : SSet.{u + 2})),
      (SSet.HomotopyCategory.homMk
          ((functorSimplicialSetEdgeEquiv _ _).symm (lTopDirectImagePostcomp.{u} f)) ≫
        SSet.HomotopyCategory.homMk
          ((functorSimplicialSetEdgeEquiv _ _).symm (lTopCounitPrecomp.{u} f ε)) =
        SSet.HomotopyCategory.homMk
          ((functorSimplicialSetEdgeEquiv _ _).symm (lTopBaseChangeComparisonHomotopy.{u} f))) ∧
      (∀ (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌),
        SSet.HomotopyCategory.homMk
          ((homEdge (lTopDirectImageComparison.{u} f) F).map (largeGeometricMorphism.{u} f).inverseImage) ≫
        SSet.HomotopyCategory.homMk
          (homEdge ε ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) F)) =
        SSet.HomotopyCategory.homMk (homEdge (lTopBaseChangeComparisonHomotopy.{u} f) F)) ∧
      (∀ (a : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌)
         (b : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌),
        Function.Bijective
          fun g : SSet.HomotopyCategory.mk a ⟶
              SSet.HomotopyCategory.mk ((largeDirectImage.{u} f).app (op ⦋0⦌) b) ↦
            ((SSet.mapHomotopyCategory (largeGeometricMorphism.{u} f).inverseImage).map g ≫
              SSet.HomotopyCategory.homMk (homEdge ε b) :
              SSet.HomotopyCategory.mk
                (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) a) ⟶
                SSet.HomotopyCategory.mk b)) :=
  (exists_lTopBaseChangeComparison f).choose_spec

/-- Any two base-change homotopies realizing the functor-quasicategory composite
`lTopDirectImagePostcomp f ≫ lTopCounitPrecomp f ε` for the same counit `ε` have homotopic
underlying cylinder maps `lTopSheaves ⊗ Δ[1] ⟶ largeSheaves Y`. -/
theorem areHomotopic_lTopBaseChangeComparison_of_functorCategory_eq {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (ε : SSet.Homotopy
      (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (𝟙 (largeSheaves.{u} Y : SSet.{u + 2})))
    {θ₁ θ₂ : SSet.Homotopy
      (lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (lTopSheafRestriction.{u} f.sourceTopos)}
    (h₁ : SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopDirectImagePostcomp.{u} f)) ≫
      SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopCounitPrecomp.{u} f ε)) =
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv _ _).symm θ₁))
    (h₂ : SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopDirectImagePostcomp.{u} f)) ≫
      SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopCounitPrecomp.{u} f ε)) =
      SSet.HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv _ _).symm θ₂)) :
    AreHomotopic θ₁.h θ₂.h :=
  areHomotopic_of_functorCategory_homMk_eq (h₁.symm.trans h₂)

/-- Homotopic base-change comparison transformations `θ₁, θ₂ : lTopSheaves ⊗ Δ[1] ⟶ largeSheaves Y`
induce pullback squares on the exact same morphisms `α : Δ[1] ⟶ lTopSheaves`. -/
theorem isPullbackSquare_inducedLTopSquare_iff_of_areHomotopic {Y : SSet.{u + 1}}
    {θ₁ θ₂ : (lTopSheaves.{u} : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (largeSheaves.{u} Y : SSet.{u + 2})}
    (hθ : AreHomotopic θ₁ θ₂)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    IsPullbackSquare ((α ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ θ₁) ↔
      IsPullbackSquare ((α ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ θ₂) :=
  isLimitDiagram_iff_of_areHomotopic
    ((hθ.comp_left (α ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2}))).comp_left horn22LeftConeIsoSquare.hom)

/-- **HTT Definition 6.3.5.22 (concrete `UniversalMorphismSystem` on mounted `LTop`).**
Wires mounted `LTop.{u}` (Definition 6.3.1.5), `lTopSheaves.{u}` (Notation 6.3.5.19),
`largeSheaves` (Remark 6.3.5.17), and `largeGeometricMorphism` (Remark 6.3.5.18) into
`UniversalMorphismSystem.ofSheavesOnLTop`. -/
@[expose] def lTopUniversalMorphismSystem : UniversalMorphismSystem.{u + 2, u + 2} :=
  UniversalMorphismSystem.ofSheavesOnLTop.{u}
    (ι := ToposObj.{u})
    (X := fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj i.space)
    (LTop := (LTop.{u} : SSet.{u + 2}))
    (Shat := spaces.{u + 1})
    etaleSliceFamily.{u}
    admitsFiniteColimits_op_spaces
    (J := GeometricMorphismObj.{u})
    (dom := fun j ↦ j.source)
    (cod := fun j ↦ j.target)
    (pullbackFunctor := fun j ↦ (largeGeometricMorphism.{u} j.morphism).inverseImage)
    (pullbackFunctor_leftExact := fun j ↦ (largeGeometricMorphism.{u} j.morphism).leftExact)
    (comparison := fun j ↦ lTopBaseChangeComparison.{u} j.morphism)
    (comparison_zero := fun j ↦ lTopBaseChangeComparison_zero.{u} j.morphism)
    (comparison_one := fun j ↦ lTopBaseChangeComparison_one.{u} j.morphism)

@[simp]
theorem lTopUniversalMorphismSystem_sheaves :
    lTopUniversalMorphismSystem.{u}.sheaves = (lTopSheaves.{u} : SSet.{u + 2}) :=
  rfl

/-- For a morphism `α : Δ[1] ⟶ lTopSheaves.{u}` and a geometric morphism `f : Y ⟶ X`, the induced
commutative square
```
  f̂^* F_X ──f̂^*(α_X)──▶ f̂^* G_X
     │                      │
  θ_f(F)                 θ_f(G)
     ▼                      ▼
    F_Y   ────α_Y─────▶    G_Y
```
in `largeSheaves Y` (HTT Definition 6.3.5.22). -/
@[expose] def inducedLTopSquare {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} Y : SSet.{u + 2}) :=
  lTopUniversalMorphismSystem.{u}.inducedSquare ⟨⟨X, f.targetTopos⟩, ⟨Y, f.sourceTopos⟩, f⟩ α

@[simp]
theorem inducedLTopSquare_top {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    SSet.ι₀ ≫ inducedLTopSquare.{u} f α =
      α ≫ lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage :=
  lTopUniversalMorphismSystem.{u}.inducedSquare_top ⟨⟨X, f.targetTopos⟩, ⟨Y, f.sourceTopos⟩, f⟩ α

@[simp]
theorem inducedLTopSquare_bottom {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    SSet.ι₁ ≫ inducedLTopSquare.{u} f α = α ≫ lTopSheafRestriction.{u} f.sourceTopos :=
  lTopUniversalMorphismSystem.{u}.inducedSquare_bottom ⟨⟨X, f.targetTopos⟩, ⟨Y, f.sourceTopos⟩, f⟩ α

/-- **HTT Definition 6.3.5.22.** A morphism `α : Δ[1] ⟶ lTopSheaves.{u}` in `Shv̂(LTopᵒᵖ)` is
*universal* if for every geometric morphism `f : Y ⟶ X` of ∞-topoi in universe `u`, the induced
square `inducedLTopSquare f α` is a pullback square in `Shv_{Ŝ}(Y) = largeSheaves Y`. -/
@[expose] def IsUniversalLTopSheafMorphism
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) : Prop :=
  IsUniversalMorphism lTopUniversalMorphismSystem.{u} α

theorem isUniversalLTopSheafMorphism_iff
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    IsUniversalLTopSheafMorphism.{u} α ↔
      ∀ (X Y : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Y X),
        IsPullbackSquare (inducedLTopSquare.{u} f α) :=
  ⟨fun h X Y f ↦ h ⟨⟨X, f.targetTopos⟩, ⟨Y, f.sourceTopos⟩, f⟩,
   fun h ⟨⟨X, _⟩, ⟨Y, _⟩, f⟩ ↦ h X Y f⟩

/-! #### HTT Remark 6.3.5.23: Unconditional closure properties on `Shv̂(LTopᵒᵖ)` -/

/-- **HTT Remark 6.3.5.23 (equivalences).** Every equivalence in `Shv̂(LTopᵒᵖ)` is universal. -/
theorem isUniversalLTopSheafMorphism_of_isEquivalence
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsEquivalenceEdge α) :
    IsUniversalLTopSheafMorphism.{u} α :=
  isUniversalMorphism_of_isEquivalence lTopUniversalMorphismSystem.{u} hα

/-- Every identity edge in `Shv̂(LTopᵒᵖ)` is universal. -/
theorem isUniversalLTopSheafMorphism_const (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (SSet.const F) :=
  isUniversalMorphism_const lTopUniversalMorphismSystem.{u} F

/-- **HTT Remark 6.3.5.23 (composition & left cancellation).** For any 2-simplex
`σ : Δ[2] ⟶ Shv̂(LTopᵒᵖ)` whose second edge `δ₀ σ` is universal, the first edge `δ₂ σ` is
universal if and only if the composite `δ₁ σ` is universal. -/
theorem isUniversalLTopSheafMorphism_left_iff_outer_of_right
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hright : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
  isUniversalMorphism_left_iff_outer_of_right lTopUniversalMorphismSystem.{u} σ hright

/-- **HTT Remark 6.3.5.23 (composition).** Universal morphisms in `Shv̂(LTopᵒᵖ)` are closed under
composition. -/
theorem isUniversalLTopSheafMorphism_comp
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hfirst : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hsecond : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
  isUniversalMorphism_comp lTopUniversalMorphismSystem.{u} σ hfirst hsecond

/-- **Left cancellation for universal morphisms in `Shv̂(LTopᵒᵖ)`.** -/
theorem isUniversalLTopSheafMorphism_of_comp_right
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hsecond : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (hcomp : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (1 : Fin 3) ≫ σ)) :
    IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (2 : Fin 3) ≫ σ) :=
  isUniversalMorphism_of_comp_right lTopUniversalMorphismSystem.{u} σ hsecond hcomp

/-- **HTT Remark 6.3.5.23 (pullback stability, horizontal orientation).** In any pullback square
`sq : Δ[1] ⊗ Δ[1] ⟶ Shv̂(LTopᵒᵖ)`, if the bottom edge is universal then the top edge is universal. -/
theorem isUniversalLTopSheafMorphism_of_pullback
    {sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hsq : IsPullbackSquare sq)
    (hbottom : IsUniversalLTopSheafMorphism.{u} (SSet.ι₁ ≫ sq)) :
    IsUniversalLTopSheafMorphism.{u} (SSet.ι₀ ≫ sq) :=
  isUniversalMorphism_of_pullback lTopUniversalMorphismSystem.{u} hsq hbottom

/-- **HTT Remark 6.3.5.23 (pullback stability, vertical orientation).** In any pullback square
`sq : Δ[1] ⊗ Δ[1] ⟶ Shv̂(LTopᵒᵖ)`, if the right edge is universal then the left edge is universal. -/
theorem isUniversalLTopSheafMorphism_of_pullback_vertical
    {sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hsq : IsPullbackSquare sq)
    (hright : IsUniversalLTopSheafMorphism.{u} (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ sq)) :
    IsUniversalLTopSheafMorphism.{u} (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ sq) :=
  isUniversalMorphism_of_pullback_vertical lTopUniversalMorphismSystem.{u} hsq hright

/-- **HTT Remark 6.3.5.23 / Notation 6.1.3.4.** The collection of universal morphisms in
`Shv̂(LTopᵒᵖ)` is a pullback-stable arrow class. -/
theorem isPullbackStableArrowClass_universalLTopSheafMorphisms :
    IsPullbackStableArrowClass
      (show Set ((Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) from
        {α | IsUniversalLTopSheafMorphism.{u} α}) :=
  isPullbackStableArrowClass_universalMorphisms lTopUniversalMorphismSystem.{u}

end LTopSheavesAndUniversalMorphisms

end

end HigherToposTheory.LTopUniversalSheafMorphisms
