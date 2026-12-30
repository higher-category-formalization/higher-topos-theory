module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CartUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMatePoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.MatePropagation
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.UnitLift
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SliceGraph
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter7.LeftAdjointableSquares
open CategoryTheory MonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open SliceClassification EtaleSliceFunctor EtaleTransition ProperGeometricMorphisms

/- HTT 6.3.5.13 (b″), p. 625, Akasaka's correction in Hub #4060.
Use the equality in the very square proved to be a pushout. -/
private theorem strictComm {X M Y N : SSet.{u}}
    {i : X ⟶ M} {k : M ⟶ N} {f : X ⟶ Y} {r : Y ⟶ N} (w : f ≫ r = i ≫ k) :
    mapHomotopyCategory i ⋙ mapHomotopyCategory k =
      mapHomotopyCategory f ⋙ mapHomotopyCategory r :=
  (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp i k)).symm.trans
    ((congrArg mapHomotopyCategory w.symm).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f r)))

set_option backward.isDefEq.respectTransparency false in
private theorem strictMate
    {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(sliceOver U).Quasicategory]
    [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
    (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y)
    (θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage)
    {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U}
    {k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)}
    [X.Quasicategory] [Y.Quasicategory] [M.Quasicategory]
    (hη : η.IsUnit) (hθ : θ.IsUnit) (hk : IsInverseImageFunctor k)
    (ht : trivialKanFibrations t) (hit : i ≫ t = π.inverseImage)
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    {o : M _⦋0⦌} (ho : IsFinal M o) (α : Edge o (i.app (op ⦋0⦌) U))
    (htα : t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge)
    (hkα : k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge) :
    IsLeftAdjointableSquare (p' := f.inverseImage) (q' := i) (p := k)
      (q := ρ.inverseImage) (eqToIso (strictComm w)) := by
  obtain ⟨η', hη', hu⟩ := exists_sliceUnitLift t ht i hit η hη
  obtain ⟨c, hc⟩ := exists_natTransHom_eq hθ.counit
  obtain ⟨d, hd⟩ := exists_natTransHom_eq hη.counit
  have h₀ := isIso_matePoint_homotopy f π η ρ θ hθ ht w α htα hkα η' hη' c hc
  let L := t ≫ sliceProj U ≫ f.inverseImage
  have h (x : M _⦋0⦌) : IsIso (homMk (homEdge (mateUnitHomotopy f w η') x) ≫
      homMk (homEdge (homotopyPrecomp L c) x)) := by
    refine propagateMate _ _ o ho ?_ ?_ h₀ x
    · intro a b e
      have h₁ := hk.isPullbackSquare ((cartUnit π η hη d hd).1 ht η' hη' e)
      have h₂ := (isPullbackSquare_iff_comp_rightFibration
        (isRightFibration_simplicialOvercategoryProjection
          (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : Δ[0] ⟶ Y)) _).1 h₁
      simp only [Category.assoc] at h₂
      exact h₂
    · intro a b e
      have h₁ := (cartUnit ρ θ hθ c hc).2 (e.map L)
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, comp_whiskerRight,
        Category.assoc] at h₁
      exact h₁
  refine ⟨_, _, ordinaryAdjunction θ hθ, ordinaryAdjunction η' hu, ?_⟩
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro x
  induction x using HomotopyCategory.rec with
  | mk x =>
    specialize h x
    rw [homEdge_mateUnitHomotopy, homMk_ofEq, eqToHom_refl, Category.id_comp,
      homEdge_homotopyPrecomp, Category.assoc (homMk _), counit_app θ hθ c hc] at h
    rw [pushPullTransform_app, ordinaryAdjunction_unit_app, eqToIso.hom,
      eqToHom_app, eqToHom_map]
    exact h

/-- The same witnesses give a pushout of topoi and an invertible mate. -/
private theorem exists_strictMate
    {X Y : SSet.{u + 1}} [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(sliceOver U).Quasicategory]
    [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
    (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y)
    (θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ (M : SSet.{u + 1}) (hM : IsInfinityTopos.{u, u + 1} M) (i : X ⟶ M)
      (t : M ⟶ sliceOver U)
      (k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U))
      (hi : IsInverseImageFunctor i) (hk : IsInverseImageFunctor k)
      (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) (o : M _⦋0⦌) (α : Edge o (i.app (op ⦋0⦌) U)),
      Mono i ∧ trivialKanFibrations t ∧ i ≫ t = π.inverseImage ∧ IsFinal M o ∧
        t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge ∧
        k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge ∧
        IsPushoutSquare (lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
          (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
          (.of_geometricMorphism ρ) hk w) ∧
        IsLeftAdjointableSquare (p' := f.inverseImage) (q' := i) (p := k)
          (q := ρ.inverseImage) (eqToIso (strictComm w)) := by
  obtain ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo⟩ :=
    exists_isPushoutSquare_slice f π η hη ρ θ hθ
  let : M.Quasicategory := hM.quasicategory
  let : X.Quasicategory := f.targetTopos.quasicategory
  exact ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo,
    strictMate f π η ρ θ hη hθ hk ht hit w ho α htα hkα⟩

end HigherToposTheory.ShiftSection
