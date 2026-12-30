module

import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter4.PushoutPasting
import all LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.FiberwiseEquivalences
import all HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter1.SpacesComponents

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

/-- HTT 6.3.5.25, p. 631. Realize the two evaluated Cartesian classes in
one prism. The second edge is the given comparison, and the long bottom
edge represents the target evaluation of the specified composite. -/
private theorem terminalPrism
    {p ρ α : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (K : HomotopyCategory.mk p ⟶ HomotopyCategory.mk ρ) (b : Edge ρ α)
    (hK : IsCartesianHom (arrowEndpoint spaces.{u} 1) K)
    (hKb : IsCartesianHom (arrowEndpoint spaces.{u} 1) (K ≫ homMk b)) :
    let ev := arrowEndpoint spaces.{u}
    ∃ (P : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
      (ah : Edge ((ev 0).app (op ⦋0⦌) p) ((ev 0).app (op ⦋0⦌) ρ))
      (te : Edge ((ev 1).app (op ⦋0⦌) p) ((ev 1).app (op ⦋0⦌) ρ))
      (af : Edge ((ev 0).app (op ⦋0⦌) p) ((ev 0).app (op ⦋0⦌) α))
      (tg : Edge ((ev 1).app (op ⦋0⦌) p) ((ev 1).app (op ⦋0⦌) α)),
      IsPullbackSquare (leftSquareInclusion ≫ P) ∧
      IsPullbackSquare (outerSquareInclusion ≫ P) ∧
      IsSquareWithSides (leftSquareInclusion ≫ P) ah (arrowVertexEdge p) (arrowVertexEdge ρ) te ∧
      IsSquareWithSides (rightSquareInclusion ≫ P) (b.map (ev 0)) (arrowVertexEdge ρ)
        (arrowVertexEdge α) (b.map (ev 1)) ∧
      IsSquareWithSides (outerSquareInclusion ≫ P) af (arrowVertexEdge p) (arrowVertexEdge α) tg ∧
      homMk tg = (mapHomotopyCategory (ev 1)).map (K ≫ homMk b) := by
  intro ev
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨k, hk, hLeft⟩ := hK
  obtain ⟨w, hw, hOuter⟩ := hKb
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk k ≫ homMk b = homMk w by rw [hk, hw])
  let P := (β_ (Δ[2] : SSet.{u + 1}) Δ[1]).hom ≫ uncurry (SSet.yonedaEquiv.symm c.simplex)
  -- Uncurrying puts the arrow coordinate first. Transpose all three faces together.
  have face (i : Fin 3) :
      (stdSimplex.δ i ▷ (Δ[1] : SSet.{u + 1})) ≫ P =
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
          uncurry (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).δ i c.simplex)) := by
    unfold P
    rw [BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm]
  have left := face 2
  have right := face 0
  have outer := face 1
  rw [c.d₂] at left
  rw [c.d₀] at right
  rw [c.d₁] at outer
  refine ⟨P, k.map (ev 0), k.map (ev 1), w.map (ev 0), w.map (ev 1), ?_⟩
  rw [leftSquareInclusion, rightSquareInclusion, outerSquareInclusion, tensorHom_id,
    tensorHom_id, tensorHom_id, left, right, outer]
  exact ⟨(isPullbackSquare_swap _).2 ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hLeft),
    (isPullbackSquare_swap _).2 ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hOuter),
    (isSquareWithSides_uncurry_edge k).swap, (isSquareWithSides_uncurry_edge b).swap,
    (isSquareWithSides_uncurry_edge w).swap, congrArg (mapHomotopyCategory (ev 1)).map hw⟩

end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

open UniversalToposSheafMorphisms

noncomputable section

/-- Act on a composable pair of squares by a monotone map of its indexing poset. -/
private def terminalReindex (f : (Fin 3 × Fin 2) →o (Fin 3 × Fin 2)) :
    (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  let g : PrismPoset.{u} →o PrismPoset.{u} :=
    ⟨fun x ↦ ⟨f x.down⟩, fun x y h ↦ f.monotone (a := x.down) (b := y.down) h⟩
  prismIsoNerve.hom ≫ nerveMap g.toFunctor ≫ prismIsoNerve.inv

private theorem terminalMonotone (f : Fin 3 × Fin 2 → Fin 3 × Fin 2)
    (h : ∀ i i' : Fin 3, ∀ j j' : Fin 2, i ≤ i' → j ≤ j' → f (i,j) ≤ f (i',j')) :
    Monotone f :=
  fun x y hij ↦ h x.1 y.1 x.2 y.2 hij.1 hij.2

/-- From rows A H F / t E G, select A A t / H F G. -/
private def terminalComparison : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  terminalReindex ⟨fun p ↦
    ![![(0,0), (0,0), (0,1)], ![(1,0), (2,0), (2,1)]] p.2 p.1, by apply terminalMonotone; decide⟩

/-- From the same prism select A t t / H E G, keeping the same outer face. -/
private def terminalPasting : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  terminalReindex ⟨fun p ↦
    ![![(0,0), (0,1), (0,1)], ![(1,0), (1,1), (2,1)]] p.2 p.1, by apply terminalMonotone; decide⟩

private theorem terminalFaceExt {f g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1]}
    (h : ∀ i j : Fin 2, f.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)) :
    f = g := by
  apply (cancel_mono prismIsoNerve.hom).mp
  apply nerve_poset_hom_ext
  rintro ⟨x, y⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  exact congrArg (prismIsoNerve.hom.app (op ⦋0⦌)) (h i j)

private theorem terminalSideExt {f g : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1]}
    (h : ∀ i : Fin 2, f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) :
    f = g := by
  apply (cancel_mono prismIsoNerve.hom).mp
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  exact congrArg (prismIsoNerve.hom.app (op ⦋0⦌)) (h i)

private theorem terminalComparison_right :
    rightSquareInclusion ≫ terminalComparison.{u} =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion := by
  apply terminalFaceExt
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem terminalPasting_left :
    leftSquareInclusion ≫ terminalPasting.{u} =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ leftSquareInclusion := by
  apply terminalFaceExt
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The outer restriction depends only on columns 0 and 2 of the indexing map. -/
private theorem terminalReindex_outer (f g : (Fin 3 × Fin 2) →o (Fin 3 × Fin 2))
    (h : ∀ i j : Fin 2, f ((1 : Fin 3).succAbove i, j) = g ((1 : Fin 3).succAbove i, j)) :
    outerSquareInclusion ≫ terminalReindex.{u} f =
      outerSquareInclusion ≫ terminalReindex g := by
  apply terminalFaceExt
  intro i j
  apply Prod.ext
  · apply stdSimplex.obj₀Equiv.injective
    exact congrArg Prod.fst (h i j)
  · apply stdSimplex.obj₀Equiv.injective
    exact congrArg Prod.snd (h i j)

private theorem terminalComparison_outer :
    outerSquareInclusion ≫ terminalComparison.{u} =
      outerSquareInclusion ≫ terminalPasting := by
  unfold terminalComparison terminalPasting
  apply terminalReindex_outer
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The extra square in A t t / H E G has horizontal maps id_t and E → G. -/
private theorem terminalPasting_right {C : SSet.{u}} [C.Quasicategory]
    (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) {H F E G : C _⦋0⦌}
    {β : Edge H F} {he : Edge H E} {q : Edge F G} {eg : Edge E G}
    (sR : IsSquareWithSides (rightSquareInclusion ≫ P) β he q eg)
    (hEg : IsIso (homMk eg)) :
    IsPullbackSquare (rightSquareInclusion ≫ terminalPasting ≫ P) := by
  apply isPullbackSquare_of_isIso_horizontal
  · have h : SSet.ι₀ ≫ rightSquareInclusion ≫ terminalPasting.{u} =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
      apply terminalSideExt
      intro i
      apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> fin_cases i <;> rfl
    rw [← Category.assoc rightSquareInclusion, ← Category.assoc, h]
    exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      (UniversalToposSheafMorphisms.isEquivalenceEdge_const _) P
  · have h : SSet.ι₁ ≫ rightSquareInclusion ≫ terminalPasting.{u} =
        SSet.ι₁ ≫ rightSquareInclusion := by
      apply terminalSideExt
      intro i
      apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> fin_cases i <;> rfl
    have hs : SSet.yonedaEquiv.symm eg.edge = SSet.ι₁ ≫ rightSquareInclusion ≫ P := sR.right
    rw [← Category.assoc rightSquareInclusion, ← Category.assoc, h, Category.assoc, ← hs]
    unfold UniversalToposSheafMorphisms.IsEquivalenceEdge
    rw [Equiv.apply_symm_apply]
    exact HigherToposTheory.isIso_homMk_of_edge_eq eg _ rfl hEg

/-- Paste the transposed first pullback with the square of equivalences. -/
private theorem terminalComparison_pullback {C : SSet.{u}} [C.Quasicategory]
    (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) {H F E G : C _⦋0⦌}
    {β : Edge H F} {he : Edge H E} {q : Edge F G} {eg : Edge E G}
    (hL : IsPullbackSquare (leftSquareInclusion ≫ P))
    (sR : IsSquareWithSides (rightSquareInclusion ≫ P) β he q eg)
    (hEg : IsIso (homMk eg)) :
    IsPullbackSquare (outerSquareInclusion ≫ terminalComparison ≫ P) := by
  rw [← Category.assoc, terminalComparison_outer, Category.assoc]
  apply (isPullbackSquare_left_iff_outer_of_right _ (terminalPasting_right P sR hEg)).mp
  rw [← Category.assoc, terminalPasting_left, Category.assoc]
  exact (isPullbackSquare_swap _).mpr hL

/-- The top triangle of P gives the comparison square with its actual long edge A → F. -/
private theorem terminalComparison_sides {C : SSet.{u}}
    (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) {A H F t E G : C _⦋0⦌}
    {ah : Edge A H} {at' : Edge A t} {he : Edge H E} {te : Edge t E}
    {β : Edge H F} {q : Edge F G} {eg : Edge E G} {af : Edge A F} {tg : Edge t G}
    (sL : IsSquareWithSides (leftSquareInclusion ≫ P) ah at' he te)
    (sR : IsSquareWithSides (rightSquareInclusion ≫ P) β he q eg)
    (sO : IsSquareWithSides (outerSquareInclusion ≫ P) af at' q tg) :
    IsSquareWithSides (leftSquareInclusion ≫ terminalComparison ≫ P) (Edge.id A) ah af β := by
  constructor
  · rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      ← ah.δ_one_yonedaEquiv_symm, sL.left]
    simp only [← Category.assoc]
    apply congrArg (· ≫ P)
    apply terminalSideExt
    intro i
    fin_cases i <;> rfl
  · rw [sL.left]
    simp only [← Category.assoc]
    apply congrArg (· ≫ P)
    apply terminalSideExt
    intro i
    fin_cases i <;> rfl
  · rw [sO.left]
    simp only [← Category.assoc]
    apply congrArg (· ≫ P)
    apply terminalSideExt
    intro i
    fin_cases i <;> rfl
  · rw [sR.left]
    simp only [← Category.assoc]
    apply congrArg (· ≫ P)
    apply terminalSideExt
    intro i
    fin_cases i <;> rfl

/-- HTT 6.3.5.25, p. 631. At a terminal test, use the same evaluated prism
A → H → F over t → E → G for both fibers. In particular the point t → G
and the triangle witnessing its factorization are those of P. -/
private theorem terminalFiberWitness {H F G : spaces.{u} _⦋0⦌}
    (β : Edge H F) (q : Edge F G) (y : (spaces.vertexEquiv G).obj _⦋0⦌)
    (P : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
    {A t E : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t)
    {ah : Edge A H} {at' : Edge A t} {he : Edge H E} {te : Edge t E}
    {eg : Edge E G} {af : Edge A F} {tg : Edge t G}
    (hL : IsPullbackSquare (leftSquareInclusion ≫ P))
    (hO : IsPullbackSquare (outerSquareInclusion ≫ P))
    (sL : IsSquareWithSides (leftSquareInclusion ≫ P) ah at' he te)
    (sR : IsSquareWithSides (rightSquareInclusion ≫ P) β he q eg)
    (sO : IsSquareWithSides (outerSquareInclusion ≫ P) af at' q tg)
    (hEg : IsIso (homMk eg))
    (hy : ∀ m, mapπ₀ (spacesHom tg).hom m = π₀.mk y) :
    ∃ (fibA fibB t : spaces.{u} _⦋0⦌) (_ : IsFinal spaces.{u} t)
      (σ : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
      (fAB : Edge fibA fibB) (fBt : Edge fibB t)
      (fAa : Edge fibA H) (fBb : Edge fibB F) (tc : Edge t G),
      IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
      IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
      IsSquareWithSides (leftSquareInclusion ≫ σ) fAB fAa fBb β ∧
      IsSquareWithSides (rightSquareInclusion ≫ σ) fBt fBb tc q ∧
      IsIso (homMk fAB) ∧
      ∀ m, mapπ₀ (spacesHom tc).hom m = π₀.mk y := by
  refine ⟨A, A, t, ht, terminalComparison ≫ P, Edge.id A, at', ah, af, tg, ?_,
    terminalComparison_pullback P hL sR hEg, terminalComparison_sides P sL sR sO, ?_, ?_, hy⟩
  · rw [← Category.assoc, terminalComparison_right, Category.assoc]
    exact (isPullbackSquare_swap _).mpr hO
  · rw [← Category.assoc, terminalComparison_right, Category.assoc]
    exact sO.swap
  · rw [HomotopyCategory.homMk_id]
    infer_instance

end

end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly

/-- The terminal fiber comparison for the chosen prism. -/
private abbrev TerminalFiberWitness25 : Prop :=
  ∀ {H F G : spaces.{u} _⦋0⦌}
    (β : Edge H F) (q : Edge F G) (y : (spaces.vertexEquiv G).obj _⦋0⦌)
    (P : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
    {A t E : spaces.{u} _⦋0⦌} (_ : IsFinal spaces.{u} t)
    {ah : Edge A H} {at' : Edge A t} {he : Edge H E} {te : Edge t E}
    {eg : Edge E G} {af : Edge A F} {tg : Edge t G},
    IsPullbackSquare (leftSquareInclusion ≫ P) →
    IsPullbackSquare (outerSquareInclusion ≫ P) →
    IsSquareWithSides (leftSquareInclusion ≫ P) ah at' he te →
    IsSquareWithSides (rightSquareInclusion ≫ P) β he q eg →
    IsSquareWithSides (outerSquareInclusion ≫ P) af at' q tg →
    IsIso (homMk eg) →
    (∀ m, mapπ₀ (spacesHom tg).hom m = π₀.mk y) →
    ∃ (fibA fibB t : spaces.{u} _⦋0⦌) (_ : IsFinal spaces.{u} t)
      (σ : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
      (fAB : Edge fibA fibB) (fBt : Edge fibB t)
      (fAa : Edge fibA H) (fBb : Edge fibB F) (tc : Edge t G),
      IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
      IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
      IsSquareWithSides (leftSquareInclusion ≫ σ) fAB fAa fBb β ∧
      IsSquareWithSides (rightSquareInclusion ≫ σ) fBt fBb tc q ∧
      IsIso (homMk fAB) ∧
      ∀ m, mapπ₀ (spacesHom tc).hom m = π₀.mk y


/-- HTT 6.3.5.25, p. 631. Test the source of the given comparison on
each fiber. The prism uses b itself and the point of its specified composite. -/
private theorem terminalEndpointCriterion (witness : TerminalFiberWitness25.{u})
    {ρ α : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (b : Edge ρ α) (h1 : IsIso (homMk (b.map (arrowEndpoint _ 1))))
    (hp : let ev := arrowEndpoint spaces.{u};
      ∀ y : (spaces.vertexEquiv ((ev 1).app (op ⦋0⦌) α)).obj _⦋0⦌,
        ∃ (p : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌)
          (K : HomotopyCategory.mk p ⟶ HomotopyCategory.mk ρ),
          IsFinal spaces.{u} ((ev 1).app (op ⦋0⦌) p) ∧
          IsCartesianHom (ev 1) K ∧ IsCartesianHom (ev 1) (K ≫ homMk b) ∧
          ∀ m, spacesπ₀.map ((mapHomotopyCategory (ev 1)).map (K ≫ homMk b)) m = π₀.mk y) :
    IsIso (homMk (b.map (arrowEndpoint _ 0))) := by
  let ev := arrowEndpoint spaces.{u}
  refine isIso_homMk_of_fiber_equivalences_spaces (b.map (ev 0)) (arrowVertexEdge α) fun y ↦ ?_
  obtain ⟨p, K, ht, hK, hKb, hy⟩ := hp y
  obtain ⟨P, ah, te, af, tg, hL, hO, sL, sR, sO, htg⟩ := terminalPrism K b hK hKb
  refine witness (b.map (ev 0)) (arrowVertexEdge α) y P ht
    (ah := ah) (at' := arrowVertexEdge p) (he := arrowVertexEdge ρ) (te := te)
    (eg := b.map (ev 1)) (af := af) (tg := tg) hL hO sL sR sO h1 ?_
  intro m
  rw [← spacesπ₀_map_homMk, htg]
  exact hy m


open EtaleRepresentableUniversal (evalNatTrans eval_functorHomotopyObj)

/-- Undo the two endpoint identifications in the point test. The point
is transported along the target identification before applying the test. -/
private theorem terminalPointCast25 {a t c z : spaces.{u} _⦋0⦌}
    (ha : a = t) (hc : c = z) (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (y : (spaces.vertexEquiv c).obj _⦋0⦌) (ht : IsFinal spaces.{u} t)
    (hy : ∀ m, spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk ha).symm ≫
        φ ≫ eqToHom (congrArg HomotopyCategory.mk hc)) m =
      π₀.mk (cast (congrArg (fun x ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hc) y)) :
    IsFinal spaces.{u} a ∧ ∀ m, spacesπ₀.map φ m = π₀.mk y := by
  subst t z
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hy
  exact ⟨ht, hy⟩


/-- The terminal test in the coordinates of the evaluated sheaf arrows.
The chart p and its Cartesian class K may depend on the chosen point. -/
private theorem terminalArrowCriterion (witness : TerminalFiberWitness25.{u})
    {ρ α : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (b : Edge (functionSpaceVertexEquiv _ _ ρ) (functionSpaceVertexEquiv _ _ α))
    (h1 : IsIso (homMk (b.map (arrowEndpoint _ 1))))
    (hp : ∀ y : (spaces.vertexEquiv (edgeVertex α 1)).obj _⦋0⦌,
      ∃ (p : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
        (K : functorHomotopyObj p ⟶ functorHomotopyObj ρ),
        IsFinal spaces.{u} (edgeVertex p 1) ∧
        IsCartesianHom (arrowEndpoint spaces.{u} 1) K ∧
        IsCartesianHom (arrowEndpoint spaces.{u} 1) (K ≫ homMk b) ∧
        ∀ m, spacesπ₀.map (evalNatTrans (K ≫ homMk b) (stdSimplex.obj₀Equiv.symm 1)) m =
          π₀.mk y) :
    IsIso (homMk (b.map (arrowEndpoint _ 0))) := by
  refine terminalEndpointCriterion witness b h1 fun y ↦ ?_
  let i : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hz := eval_functorHomotopyObj α i
  obtain ⟨p, K, ht, hK, hKb, hy⟩ :=
    hp (cast (congrArg (fun x ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hz) y)
  obtain ⟨ht', hy'⟩ := terminalPointCast25 (eval_functorHomotopyObj p i) hz
    ((mapHomotopyCategory (arrowEndpoint spaces.{u} 1)).map (K ≫ homMk b)) y ht hy
  exact ⟨functionSpaceVertexEquiv _ _ p, K, ht', hK, hKb, hy'⟩


end HigherToposTheory.EtaleRepresentabilityAssembly

end
