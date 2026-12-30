module

import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import all HigherToposTheory.Chapter5.AdjointColimitLemmas
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.ProOpenCollapseUnit
import all HigherToposTheory.Chapter7.ProOpenNestedCollage
import all HigherToposTheory.Chapter7.ProOpenSmallerCoreComparison
public import HigherToposTheory.Chapter7.ProOpenNestedCollage

/-!
# Transport of the nested pro-open colimit cocones

The prism on the original collage compares colimits in the same homotopy category as
the prism on the actual unit. Restriction from colimit cocones to base diagrams is
fully faithful on homotopy categories. This identifies the pasted prism over the
chosen inverse-image unit and proves that its apex map is an equivalence. Lifting a
prescribed change of apex over the fixed base then gives the inverse of the chosen
unit-compatible comparison of iterated and direct inverse image.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
open SSet.HomotopyCategory (homMk)

namespace HigherToposTheory
universe u

noncomputable section

private abbrev coneBase (J : SSet.{u + 1}) : J ⟶ simplicialRightCone J :=
  simplicialRightConeDiagram.app J

set_option backward.isDefEq.respectTransparency false in
private def colimitPrismVertex {J : SSet.{u + 1}} (q : simplicialRightCone J ⟶ spaces.{u})
    (hq : IsColimitDiagram q) : (colimitCones J spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ q, (mem_fullSubcategory_obj_zero _ _).2 (by
    change IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ q))
    rwa [Equiv.symm_apply_apply])⟩

private abbrev colimitIncl (J : SSet.{u + 1}) :=
  mapHomotopyCategory (colimitCones J spaces.{u}).ι

set_option backward.isDefEq.respectTransparency false in
private def colimitPrismFF {J : SSet.{u + 1}} : (colimitIncl J).FullyFaithful :=
  (isFullyFaithful_fullSubcategory_ι (colimitConeObjects J spaces.{u})).ordinary.some

set_option backward.isDefEq.respectTransparency false in
private theorem colimitPrismHom_faithful_restriction {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q)
    (hr : IsColimitDiagram r)
    (φ ψ : functorHomotopyObj q ⟶ functorHomotopyObj r)
    (h : natTransWhiskerLeft (coneBase J) rfl rfl φ =
      natTransWhiskerLeft (coneBase J) rfl rfl ψ) : φ = ψ := by
  let i := colimitPrismFF (J := J)
  let vq := HomotopyCategory.mk (colimitPrismVertex q hq)
  let vr := HomotopyCategory.mk (colimitPrismVertex r hr)
  let φ' : vq ⟶ vr := i.preimage φ
  let ψ' : vq ⟶ vr := i.preimage ψ
  have hφ : (colimitIncl J).map φ' = φ := i.map_preimage _
  have hψ : (colimitIncl J).map ψ' = ψ := i.map_preimage _
  let p := completeColimitRestriction J spaces.{u}
  let d := (MonoidalClosed.pre (coneBase J)).app spaces.{u}
  have hp : categoricalEquivalences p := categoricalEquivalences_of_trivialKanFibrations'
    (trivial_colimitRestriction_quasicategory (fun d : J ⟶ spaces.{u} ↦ admitsSmallColimits_spaces d))
  obtain ⟨ff⟩ := (categoricalEquivalences.fullyFaithful hp).ordinary
  have hf : mapHomotopyCategory p = colimitIncl J ⋙ mapHomotopyCategory d := by
    exact congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (colimitCones J spaces.{u}).ι d)
  suffices hh : (mapHomotopyCategory d).map φ = (mapHomotopyCategory d).map ψ by
    have := ff.map_injective (f := φ') (g := ψ') (by
      rw [hf, Functor.comp_map, Functor.comp_map, hφ, hψ, hh])
    rw [← hφ, ← hψ, this]
  change _ ≫ (mapHomotopyCategory d).map φ ≫ _ = _ ≫ (mapHomotopyCategory d).map ψ ≫ _ at h
  exact (cancel_mono _).1 ((cancel_epi _).1 h)

private theorem colimitPrismHom_faithful_over {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    {D E : J ⟶ spaces.{u}} (hd : coneBase J ≫ q = D) (he : coneBase J ≫ r = E)
    (φ ψ : functorHomotopyObj q ⟶ functorHomotopyObj r)
    (h : natTransWhiskerLeft (coneBase J) hd he φ =
      natTransWhiskerLeft (coneBase J) hd he ψ) : φ = ψ := by
  subst D; subst E
  exact colimitPrismHom_faithful_restriction hq hr φ ψ h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitPrism_paste {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r s : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q)
    (hs : IsColimitDiagram s)
    {D E G : J ⟶ spaces.{u}}
    (hd : coneBase J ≫ q = D) (he : coneBase J ≫ r = E) (hg : coneBase J ≫ s = G)
    (H₁ : SSet.Homotopy q r) (H₂ : SSet.Homotopy r s)
    (β : SSet.Homotopy D E) (α : SSet.Homotopy E G) (γ : SSet.Homotopy D G)
    (hβ : β.h = (coneBase J ▷ Δ[1]) ≫ H₁.h) (hα : α.h = (coneBase J ▷ Δ[1]) ≫ H₂.h)
    (hγ : natTransHom β ≫ natTransHom α = natTransHom γ) :
    ∃ H : SSet.Homotopy q s, (coneBase J ▷ Δ[1]) ≫ H.h = γ.h ∧
      natTransHom H₁ ≫ natTransHom H₂ = natTransHom H := by
  obtain ⟨H, hH⟩ := ProOpenSheafRestriction.CompactOpenFilter.exists_colimitPrism γ hd hg hq hs
  refine ⟨H, hH, ?_⟩
  subst D; subst E; subst G
  apply colimitPrismHom_faithful_restriction hq hs
  rw [natTransWhiskerLeft_comp (coneBase J) rfl rfl rfl,
    natTransWhiskerLeft_natTransHom _ rfl rfl H₁ β hβ,
    natTransWhiskerLeft_natTransHom _ rfl rfl H₂ α hα,
    natTransWhiskerLeft_natTransHom _ rfl rfl H γ hH.symm, hγ]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_colimitPrism_of_base {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (H : SSet.Homotopy q r) {D E : J ⟶ spaces.{u}}
    (hd : coneBase J ≫ q = D) (he : coneBase J ≫ r = E)
    (α : SSet.Homotopy D E) (hα : α.h = (coneBase J ▷ Δ[1]) ≫ H.h)
    (hi : IsIso (natTransHom α)) : IsIso (natTransHom H) := by
  subst D; subst E
  let i := colimitPrismFF (J := J)
  let h : HomotopyCategory.mk (colimitPrismVertex q hq) ⟶
      HomotopyCategory.mk (colimitPrismVertex r hr) := i.preimage (natTransHom H)
  have hh : (colimitIncl J).map h = natTransHom H := i.map_preimage _
  let p := completeColimitRestriction J spaces.{u}
  let d := (MonoidalClosed.pre (coneBase J)).app spaces.{u}
  have hp : categoricalEquivalences p := categoricalEquivalences_of_trivialKanFibrations'
    (trivial_colimitRestriction_quasicategory (fun d : J ⟶ spaces.{u} ↦ admitsSmallColimits_spaces d))
  obtain ⟨ff⟩ := (categoricalEquivalences.fullyFaithful hp).ordinary
  have hf : mapHomotopyCategory p = colimitIncl J ⋙ mapHomotopyCategory d :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (colimitCones J spaces.{u}).ι d)
  have heq := natTransWhiskerLeft_natTransHom (coneBase J) rfl rfl H α hα
  have hm : IsIso ((mapHomotopyCategory d).map (natTransHom H)) := by
    let x := eqToHom (functorHomotopyObj_pre (coneBase J) q).symm
    let y := eqToHom (functorHomotopyObj_pre (coneBase J) r)
    change x ≫ (mapHomotopyCategory d).map (natTransHom H) ≫ y = natTransHom α at heq
    have : IsIso (x ≫ (mapHomotopyCategory d).map (natTransHom H) ≫ y) := heq.symm ▸ hi
    have : IsIso ((mapHomotopyCategory d).map (natTransHom H) ≫ y) :=
      IsIso.of_isIso_comp_left x _
    exact IsIso.of_isIso_comp_right _ y
  have hp' : IsIso ((mapHomotopyCategory p).map h) := by
    rw [hf, Functor.comp_map, hh]
    exact hm
  let := ff.reflectsIsomorphisms
  let := hp'
  let : IsIso h := isIso_of_reflects_iso h (mapHomotopyCategory p)
  rw [← hh]
  infer_instance

end
end HigherToposTheory

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

open SliceClassification (homEdge homEdge_yoneda homEdge_homotopyPostcomp)

universe u
noncomputable section

private def uncurryEdgeAt {J C : SSet.{u}} {f g : J ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv J C f) (functionSpaceVertexEquiv J C g)) :
    SSet.Homotopy f g :=
  (functorSimplicialSetEdgeEquiv f g)
    (e.ofEq (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)

private theorem uncurryEdgeAt_h {J C : SSet.{u}} {f g : J ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv J C f) (functionSpaceVertexEquiv J C g)) :
    (uncurryEdgeAt e).h = uncurry (SSet.yonedaEquiv.symm e.edge) := rfl

private theorem uncurryEdgeAt_class {J C : SSet.{u}} {f g : J ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv J C f) (functionSpaceVertexEquiv J C g)) :
    natTransHom (uncurryEdgeAt e) = homMk e := by
  apply congrArg homMk
  apply Edge.ext
  change SSet.yonedaEquiv (curry (uncurryEdgeAt e).h) = e.edge
  rw [uncurryEdgeAt_h, curry_uncurry, Equiv.apply_symm_apply]

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] [Small.{u} X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)
variable (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core)

private abbrev ambientSource := compactOpensInclusion X ≫ sheafDiagram F

private abbrev collageTarget :=
  𝓕.targetNerve ≫ 𝓕.extensionDiagram (ambientSource F)

private abbrev j := CategoryTheory.nerveMap (posetSubIncl
  (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U)))

private abbrev j' := CategoryTheory.nerveMap (posetSubIncl
  (fun V : CompactOpen 𝓕.core ↦ K ≤ 𝓖.trace V))

private abbrev compactDiagramsAt {Y : Type (u + 1)} [TopologicalSpace Y] [PrespectralSpace Y]
    [QuasiSeparatedSpace Y] {J : SSet.{u + 1}} (i : J ⟶ nerve (CompactOpen Y)ᵒᵖ) :=
  (compactOpenSheaves Y spaces.{u}).ι ≫ (MonoidalClosed.pre i).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
omit [Small.{u} X] in
private theorem compactDiagramsAt_source :
    (coherentSheafRestriction X spaces.{u} ≫ compactDiagramsAt (j 𝓕 𝓖 K)).app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ spaces.{u} (𝓕.ambientNeighborhoodDiagram 𝓖 F K) := by
  change ((coherentSheafRestriction X spaces.{u} ≫ (compactOpenSheaves X spaces.{u}).ι) ≫
    (MonoidalClosed.pre (j 𝓕 𝓖 K)).app _).app _ F = _
  rw [coherentSheafRestriction_ι]
  change ((MonoidalClosed.pre (j 𝓕 𝓖 K)).app spaces.{u}).app _
    (((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app _ F.val) = _
  rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]

set_option backward.isDefEq.respectTransparency false in
private theorem compactDiagramsAt_trace :
    ((coherentSheafRestriction X spaces.{u} ≫ 𝓕.compactOpenExtension) ≫
      compactDiagramsAt (j' 𝓕 𝓖 K)).app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ spaces.{u} (j' 𝓕 𝓖 K ≫ collageTarget 𝓕 F) := by
  change (coherentSheafRestriction X spaces.{u} ≫
    (𝓕.compactOpenExtension ≫ (compactOpenSheaves 𝓕.core spaces.{u}).ι) ≫
    (MonoidalClosed.pre (j' 𝓕 𝓖 K)).app _).app _ F = _
  rw [𝓕.compactOpenExtension_ι]
  simp only [← Category.assoc]
  rw [show coherentSheafRestriction X spaces.{u} ≫ (compactOpenSheaves X spaces.{u}).ι =
    (sheavesOfSpace X spaces.{u}).ι ≫ (MonoidalClosed.pre (compactOpensInclusion X)).app _ from
      coherentSheafRestriction_ι _ _]
  change ((MonoidalClosed.pre (j' 𝓕 𝓖 K)).app spaces.{u}).app _
    ((𝓕.traceExtension.app _)
      (((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app _ F.val)) = _
  rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre]
  change ((MonoidalClosed.pre (j' 𝓕 𝓖 K)).app spaces.{u}).app _
    (((MonoidalClosed.pre 𝓕.targetNerve).app spaces.{u}).app _
      (𝓕.extension.app _ (functionSpaceVertexEquiv _ spaces.{u} (ambientSource F)))) = _
  rw [show 𝓕.extension.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (ambientSource F)) =
    functionSpaceVertexEquiv _ _ (𝓕.extensionDiagram (ambientSource F)) from
      (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
  rw [Category.assoc]

private abbrev pullback := sheafPullback 𝓕.inclusion

private abbrev A := coherentSheafRestriction X spaces.{u}
private abbrev B := coherentSheafRestriction 𝓕.core spaces.{u}
private abbrev iA := compactDiagramsAt (j 𝓕 𝓖 K)
private abbrev iB := compactDiagramsAt (j' 𝓕 𝓖 K)
private abbrev t := 𝓕.neighborhoodTrace 𝓖 K
private abbrev p := (MonoidalClosed.pre (t 𝓕 𝓖 K)).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
omit [Small.{u} X] in
private theorem compactDiagramsAt_square :
    𝓕.compactOpenTrace ≫ iA 𝓕 𝓖 K = iB 𝓕 𝓖 K ≫ p 𝓕 𝓖 K := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, 𝓕.compactOpenTrace_ι, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem compactDiagramsAt_actual :
    ((pullback 𝓕 ≫ B 𝓕) ≫ iB 𝓕 𝓖 K).app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ spaces.{u}
        (𝓕.coreNeighborhoodDiagram 𝓖 ((pullback 𝓕).app (op ⦋0⦌) F) K) := by
  change (B 𝓕 ≫ iB 𝓕 𝓖 K).app _ ((pullback 𝓕).app _ F) = _
  dsimp only [iB, compactDiagramsAt, B]
  rw [← Category.assoc, coherentSheafRestriction_ι]
  let G := (pullback 𝓕).app (op ⦋0⦌) F
  change ((MonoidalClosed.pre (j' 𝓕 𝓖 K)).app spaces.{u}).app _
    (((MonoidalClosed.pre (compactOpensInclusion 𝓕.core)).app spaces.{u}).app _ G.val) = _
  rw [show G.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram G) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]

private theorem homMk_ofEq_comp {C : SSet.{u}} {a b c a' b' c' : C _⦋0⦌}
    {e : Edge a b} {f : Edge b c} {g : Edge a c} (h : homMk e ≫ homMk f = homMk g)
    (ha : a = a') (hb : b = b') (hc : c = c') :
    homMk (e.ofEq ha hb) ≫ homMk (f.ofEq hb hc) = homMk (g.ofEq ha hc) := by
  subst a'; subst b'; subst c'
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem exists_nestedUnitTriangle
    (η : AdjunctionUnitTransformation (pullback 𝓕) (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (hη : η.IsUnit) :
    let D := 𝓕.ambientNeighborhoodDiagram 𝓖 F K
    let E := j' 𝓕 𝓖 K ≫ collageTarget 𝓕 F
    let G := 𝓕.coreNeighborhoodDiagram 𝓖 ((pullback 𝓕).app (op ⦋0⦌) F) K
    ∃ (β : SSet.Homotopy D (t 𝓕 𝓖 K ≫ E))
      (α : SSet.Homotopy E G) (γ : SSet.Homotopy D (t 𝓕 𝓖 K ≫ G)),
      natTransHom β ≫ natTransHom (SliceClassification.homotopyPrecomp (t 𝓕 𝓖 K) α) = natTransHom γ ∧
      IsIso (natTransHom α) ∧
      β.h = ((j 𝓕 𝓖 K) ▷ (Δ[1] : SSet.{u + 1})) ≫
        uncurry (SSet.yonedaEquiv.symm
          (𝓕.tracePrecompositionUnit.component
            (functionSpaceVertexEquiv _ spaces.{u} (ambientSource F))).edge) ∧
      γ.h = uncurry (SSet.yonedaEquiv.symm ((η.component F).map
        ((sheavesOfSpace X spaces.{u}).ι ≫
          (MonoidalClosed.pre (j 𝓕 𝓖 K ≫ compactOpensInclusion X)).app spaces.{u})).edge) := by
  intro D E G
  obtain ⟨β, γ, α, hβ, hγ, _, htriangle, hα⟩ := 𝓕.exists_pullbackUnitComparisonHomotopy η hη
  let d := iA 𝓕 𝓖 K
  let e := iB 𝓕 𝓖 K
  let p₀ := p 𝓕 𝓖 K
  have hR : 𝓕.compactOpenTrace ≫ d = e ≫ p₀ := 𝓕.compactDiagramsAt_square 𝓖 K
  have hd : d.app (op ⦋0⦌) ((A (X := X)).app (op ⦋0⦌) F) =
      functionSpaceVertexEquiv _ spaces.{u} D := 𝓕.compactDiagramsAt_source 𝓖 F K
  have he : e.app (op ⦋0⦌) ((A (X := X) ≫ 𝓕.compactOpenExtension).app (op ⦋0⦌) F) =
      functionSpaceVertexEquiv _ spaces.{u} E := 𝓕.compactDiagramsAt_trace 𝓖 F K
  have hg : e.app (op ⦋0⦌) ((pullback 𝓕 ≫ B 𝓕).app (op ⦋0⦌) F) =
      functionSpaceVertexEquiv _ spaces.{u} G := 𝓕.compactDiagramsAt_actual 𝓖 F K
  have he' : p₀.app (op ⦋0⦌) (e.app (op ⦋0⦌) ((A (X := X) ≫
      𝓕.compactOpenExtension).app (op ⦋0⦌) F)) =
        functionSpaceVertexEquiv _ spaces.{u} (t 𝓕 𝓖 K ≫ E) :=
    (congrArg (p₀.app (op ⦋0⦌)) he).trans (functionSpaceVertexEquiv_pre _ _)
  have hg' : p₀.app (op ⦋0⦌) (e.app (op ⦋0⦌) ((pullback 𝓕 ≫ B 𝓕).app (op ⦋0⦌) F)) =
      functionSpaceVertexEquiv _ spaces.{u} (t 𝓕 𝓖 K ≫ G) :=
    (congrArg (p₀.app (op ⦋0⦌)) hg).trans (functionSpaceVertexEquiv_pre _ _)
  have heR : d.app (op ⦋0⦌) (((A (X := X) ≫ 𝓕.compactOpenExtension) ≫
      𝓕.compactOpenTrace).app (op ⦋0⦌) F) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) _).trans he'
  have hgR : d.app (op ⦋0⦌) (((pullback 𝓕 ≫ B 𝓕) ≫ 𝓕.compactOpenTrace).app (op ⦋0⦌) F) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) _).trans hg'
  let β' := uncurryEdgeAt (((homEdge β F).map d).ofEq hd heR)
  let α' := uncurryEdgeAt (((homEdge α F).map e).ofEq he hg)
  let γ' := uncurryEdgeAt (((homEdge γ F).map d).ofEq hd hgR)
  refine ⟨β', α', γ', ?_, ?_, ?_, ?_⟩
  · have h := homMk_homEdge_comp_of_natTransHom_comp htriangle F
    rw [homEdge_homotopyPostcomp] at h
    have h' := congrArg (mapHomotopyCategory d).map h
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h'
    have h'' := homMk_ofEq_comp h' hd heR hgR
    rw [uncurryEdgeAt_class, uncurryEdgeAt_class]
    have hmid : homMk (((homEdge α F).map (𝓕.compactOpenTrace ≫ d)).ofEq heR hgR) =
        natTransHom (SliceClassification.homotopyPrecomp (t 𝓕 𝓖 K) α') := by
      have hcol : (((homEdge α F).map (𝓕.compactOpenTrace ≫ d)).ofEq heR hgR).edge =
          ((((homEdge α F).map e).map p₀).ofEq he' hg').edge :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌)) _
      have hl : SliceClassification.homotopyPrecomp (t 𝓕 𝓖 K) α' =
          uncurryEdgeAt ((((homEdge α F).map e).map p₀).ofEq he' hg') := by
        apply SSet.RelativeMorphism.Homotopy.ext
        change (t 𝓕 𝓖 K ▷ Δ[1]) ≫ α'.h = _
        rw [uncurryEdgeAt_h, uncurryEdgeAt_h]
        change _ = uncurry (SSet.yonedaEquiv.symm (((homEdge α F).map e).map p₀).edge)
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        exact (uncurry_pre_app _ _).symm
      rw [hl, uncurryEdgeAt_class]
      exact congrArg homMk (Edge.ext hcol)
    change homMk (((homEdge β F).map d).ofEq hd heR) ≫
        homMk (((homEdge α F).map (𝓕.compactOpenTrace ≫ d)).ofEq heR hgR) =
      homMk (((homEdge γ F).map d).ofEq hd hgR) at h''
    rwa [hmid] at h''
  · rw [uncurryEdgeAt_class]
    exact isIso_homMk_of_edge_eq ((homEdge α F).map e) _ rfl
      (((mapHomotopyCategory_map_homMk e (homEdge α F)).symm) ▸
        (by let := hα F; infer_instance))
  · rw [uncurryEdgeAt_h]
    let i := (compactOpenSheaves X spaces.{u}).ι
    let preJ := (MonoidalClosed.pre (j 𝓕 𝓖 K)).app spaces.{u}
    change uncurry (SSet.yonedaEquiv.symm (((homEdge β F).map i).map preJ).edge) = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
    change _ ≫ uncurry (vertexEvaluation F β.h ≫ i) = _
    rw [← vertexEvaluation_postcomp, hβ, Category.assoc, vertexEvaluation_whiskerRight,
      𝓕.compactOpenUnit_h, vertexEvaluation_whiskerRight,
      AdjunctionUnitTransformation.component_yoneda]
    have hx : i.app (op ⦋0⦌) ((A (X := X)).app (op ⦋0⦌) F) =
        functionSpaceVertexEquiv _ spaces.{u} (ambientSource F) := by
      change (coherentSheafRestriction X spaces.{u} ≫
        (compactOpenSheaves X spaces.{u}).ι).app _ F = _
      rw [coherentSheafRestriction_ι]
      change ((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app _ F.val = _
      rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
        (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre]
    rw [hx]
    rfl
  · rw [uncurryEdgeAt_h]
    change uncurry (SSet.yonedaEquiv.symm ((homEdge γ F).map d).edge) = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
    change uncurry (vertexEvaluation F γ.h ≫ d) = _
    rw [hγ, vertexEvaluation_postcomp, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda, Category.assoc]
    have h : coherentSheafRestriction X spaces.{u} ≫ d =
        (sheavesOfSpace X spaces.{u}).ι ≫
          (MonoidalClosed.pre (j 𝓕 𝓖 K ≫ compactOpensInclusion X)).app spaces.{u} := by
      change _ ≫ ((compactOpenSheaves X spaces.{u}).ι ≫ _) = _
      rw [← Category.assoc, coherentSheafRestriction_ι, Category.assoc,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    rw [h]
    rfl

end
end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] [Small.{u} X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)
variable (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core)

set_option backward.isDefEq.respectTransparency false in
private theorem coneApex_vertex {J : SSet.{u}} {C : SSet.{u}} (q : simplicialRightCone J ⟶ C) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex J) = colimitConeApex q := by
  rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_prism_apex_of_id {J C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone J ⟶ C} (H : SSet.Homotopy q r)
    (h : (SliceClassification.homEdge H (simplicialRightConeVertex J)).edge =
      (Edge.id (q.app (op ⦋0⦌) (simplicialRightConeVertex J))).edge) :
    IsIso (homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) :=
  isIso_homMk_of_edge_eq _ _ h.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_prism_apex_of_class {J C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone J ⟶ C} (H : SSet.Homotopy q r) (h : IsIso (natTransHom H)) :
    IsIso (homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) := by
  let x := simplicialRightConeVertex J
  let ev := evalAtVertex x C
  have he : ((natTransEdge H).map ev).edge = (SliceClassification.homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ ev = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  refine isIso_homMk_of_edge_eq _ _ he ?_
  rw [← mapHomotopyCategory_map_homMk]
  let := h
  exact inferInstanceAs (IsIso ((mapHomotopyCategory ev).map (natTransHom H)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The specified outer unit induces an equivalence of the colimit apexes, with the
actual chosen iterated pullback value at the end of the prism. -/
theorem exists_nestedPrismEquivalence
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit) :
    let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
    let J' := nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ
    let c := simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K)
    ∃ (q : simplicialRightCone J ⟶ spaces.{u}) (r : simplicialRightCone J' ⟶ spaces.{u})
      (H : SSet.Homotopy q (c ≫ r)),
      IsColimitDiagram q ∧ IsColimitDiagram r ∧
      simplicialRightConeDiagram.app J ≫ q = 𝓕.ambientNeighborhoodDiagram 𝓖 F K ∧
      simplicialRightConeDiagram.app J' ≫ r =
        𝓕.coreNeighborhoodDiagram 𝓖 ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K ∧
      (c ≫ r).app (op ⦋0⦌) (simplicialRightConeVertex J) =
        sheafValue ((sheafPullback 𝓖.inclusion).app (op ⦋0⦌)
          ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F)) K.1 ∧
      (simplicialRightConeDiagram.app J ▷ Δ[1]) ≫ H.h =
        uncurry (SSet.yonedaEquiv.symm ((η.component F).map
          ((sheavesOfSpace X spaces.{u}).ι ≫
            (MonoidalClosed.pre (CategoryTheory.nerveMap (posetSubIncl
              (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))) ≫ compactOpensInclusion X)).app spaces.{u})).edge) ∧
      IsIso (homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) := by
  intro J J' c
  let t := 𝓕.neighborhoodTrace 𝓖 K
  let b := simplicialRightConeDiagram.app J
  let b' := simplicialRightConeDiagram.app J'
  let : J.Quasicategory := inferInstanceAs ((nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ).Quasicategory)
  let : FunctorToTypes.Small.{u} J := small_nerve_op
  have hnat : b ≫ c = t ≫ b' := (simplicialRightConeDiagram.naturality t).symm
  obtain ⟨q, r₀, hq, hr₀, hqb, hr₀b, H₁, hH₁, hi₁⟩ :=
    𝓕.exists_nestedCollageCoconeComparison 𝓖 K (ambientSource F)
  obtain ⟨r, hrb, hr, hra⟩ := 𝓕.exists_isColimitDiagram_nestedTrace_of_ambientSheaf 𝓖 F K
  obtain ⟨β, α, γ, hγ, hα, hβh, hγh⟩ := 𝓕.exists_nestedUnitTriangle 𝓖 F K η hη
  have hrc := (isColimitDiagram_restrict_iff (𝓕.isCofinal_traceNbhds 𝓖 K) r).2 hr
  have hr₀c := (isColimitDiagram_restrict_iff (𝓕.isCofinal_traceNbhds 𝓖 K) r₀).1 hr₀
  have hr₀t : b ≫ (c ≫ r₀) = t ≫ (j' 𝓕 𝓖 K ≫ collageTarget 𝓕 F) := by
    rw [← Category.assoc, hnat, Category.assoc, hr₀b]
  have hrt : b ≫ (c ≫ r) =
      t ≫ 𝓕.coreNeighborhoodDiagram 𝓖 ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K := by
    rw [← Category.assoc, hnat, Category.assoc, hrb]
  let αt := SliceClassification.homotopyPrecomp t α
  obtain ⟨H₂, hH₂⟩ := exists_colimitPrism αt hr₀t hrt hr₀c hr
  have hβ : β.h = (b ▷ Δ[1]) ≫ H₁.h := hβh.trans hH₁.symm
  obtain ⟨H, hH, happ⟩ := exists_colimitPrism_paste hq hr hqb hr₀t hrt H₁ H₂ β αt γ
    hβ hH₂.symm hγ
  have hiα : IsIso (natTransHom αt) := by
    rw [← natTransWhiskerLeft_natTransHom t rfl rfl α αt rfl]
    dsimp only [natTransWhiskerLeft]
    let := hα
    infer_instance
  have hi₂ : IsIso (natTransHom H₂) := isIso_colimitPrism_of_base (J := J) hr₀c hr H₂ hr₀t hrt αt hH₂.symm hiα
  refine ⟨q, r, H, hq, hrc, hqb, hrb, (coneApex_vertex _).trans hra, hH.trans hγh, ?_⟩
  rw [← homMk_homEdge_comp_of_natTransHom_comp happ]
  let := isIso_prism_apex_of_id H₁ hi₁
  let := isIso_prism_apex_of_class H₂ hi₂
  infer_instance

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

namespace HigherToposTheory
universe u
noncomputable section

private abbrev rhsBoundary (J : SSet.{u}) : J ⨿ Δ[0] ⟶ simplicialRightCone J :=
  coprod.desc (simplicialRightConeDiagram.app J) (simplicialRightConePoint.app J)

set_option backward.isDefEq.respectTransparency false in
private theorem rhsBoundary_mono (J : SSet.{u}) : Mono (rhsBoundary J) := by
  let a := simplicialJoinInl J Δ[0]
  let b := simplicialJoinInr J Δ[0]
  let : Mono a := mono_simplicialJoinInl _ _
  let : Mono b := stdSimplex.isTerminalObj₀.mono_from b
  change Mono (coprod.desc a b)
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 ?_
  let c := ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).mapCocone
    (Limits.colimit.cocone (pair J (Δ[0] : SSet.{u})))
  have hc : IsColimit c := isColimitOfPreserves _ (colimit.isColimit _)
  have hCover (x : (J ⨿ Δ[0]).obj d) :
      (∃ u, (coprod.inl : J ⟶ J ⨿ Δ[0]).app d u = x) ∨
      (∃ v, (coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]).app d v = x) := by
    obtain ⟨⟨k⟩, v, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    cases k with
    | left => exact Or.inl ⟨v, rfl⟩
    | right => exact Or.inr ⟨v, rfl⟩
  have hl (x : J.obj d) :
      (coprod.desc a b).app d ((coprod.inl : J ⟶ J ⨿ Δ[0]).app d x) = a.app d x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc a b) d) x
  have hr (y : (Δ[0] : SSet.{u}).obj d) :
      (coprod.desc a b).app d ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]).app d y) = b.app d y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc a b) d) y
  have hne (x : J.obj d) (y : (Δ[0] : SSet.{u}).obj d) : a.app d x ≠ b.app d y := by
    intro h
    let c := ColimitTransformation.coneCollapse J
    have h₀ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ColimitTransformation.coneCollapse_inl J) d) x
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ColimitTransformation.coneCollapse_inr J) d) y
    have he := h₀.symm.trans ((congrArg (c.app d) h).trans h₁)
    exact (by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun z : (Δ[1] : SSet.{u}).obj d ↦ stdSimplex.asOrderHom z 0) he)
  intro x y h
  rcases hCover x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hCover y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [hl, hl] at h
    exact congrArg ((coprod.inl : J ⟶ J ⨿ Δ[0]).app d)
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance d) h)
  · rw [hl, hr] at h
    exact (hne x y h).elim
  · rw [hr, hl] at h
    exact (hne y x h.symm).elim
  · rw [hr, hr] at h
    exact congrArg ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]).app d)
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance d) h)

private def rightConeBoundaryCylinder {J C : SSet.{u}} (B : J ⊗ Δ[1] ⟶ C)
    (E : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) : (J ⨿ Δ[0]) ⊗ Δ[1] ⟶ C :=
  inv (coprodComparison (tensorRight (Δ[1] : SSet.{u})) J Δ[0]) ≫ coprod.desc B E

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeBoundaryCylinder_left {J C : SSet.{u}} (B : J ⊗ Δ[1] ⟶ C)
    (E : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ((coprod.inl : J ⟶ J ⨿ Δ[0]) ▷ Δ[1]) ≫ rightConeBoundaryCylinder B E = B := by
  change (tensorRight (Δ[1] : SSet.{u})).map (coprod.inl : J ⟶ J ⨿ Δ[0]) ≫ _ = _
  rw [rightConeBoundaryCylinder, ← inl_coprodComparison, Category.assoc,
    IsIso.hom_inv_id_assoc, coprod.inl_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeBoundaryCylinder_right {J C : SSet.{u}} (B : J ⊗ Δ[1] ⟶ C)
    (E : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]) ▷ Δ[1]) ≫ rightConeBoundaryCylinder B E = E := by
  change (tensorRight (Δ[1] : SSet.{u})).map (coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]) ≫ _ = _
  rw [rightConeBoundaryCylinder, ← inr_coprodComparison, Category.assoc,
    IsIso.hom_inv_id_assoc, coprod.inr_desc]

private theorem rhsBoundaryVertex_mem {J : SSet.{u}} (x : (J ⨿ Δ[0]) _⦋0⦌) :
    (∃ j, (coprod.inl : J ⟶ J ⨿ Δ[0]).app (op ⦋0⦌) j = x) ∨
      (∃ k, (coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]).app (op ⦋0⦌) k = x) := by
  let c := ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)).mapCocone
    (Limits.colimit.cocone (pair J (Δ[0] : SSet.{u})))
  have hc : IsColimit c := isColimitOfPreserves _ (Limits.colimit.isColimit _)
  obtain ⟨⟨k⟩, v, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
  cases k with
  | left => exact Or.inl ⟨v, rfl⟩
  | right => exact Or.inr ⟨v, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_changeColimitApex {J C : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone J ⟶ C) (hq : IsColimitDiagram q)
    {y : C _⦋0⦌} (e : Edge (q.app (op ⦋0⦌) (simplicialRightConeVertex J)) y)
    (he : IsIso (homMk e)) :
    ∃ (r : simplicialRightCone J ⟶ C) (H : SSet.Homotopy q r)
      (_hy : r.app (op ⦋0⦌) (simplicialRightConeVertex J) = y),
      IsColimitDiagram r ∧
      (simplicialRightConeDiagram.app J ▷ Δ[1]) ≫ H.h =
        fst J Δ[1] ≫ simplicialRightConeDiagram.app J ≫ q ∧
      (SliceClassification.homEdge H (simplicialRightConeVertex J)).edge = e.edge := by
  let v := simplicialRightConeVertex J
  let P := simplicialRightCone J
  let i := rhsBoundary J
  let b := simplicialRightConeDiagram.app J
  let a := simplicialRightConePoint.app J
  let x : C _⦋0⦌ := q.app (op ⦋0⦌) v
  let e₀ := SSet.yonedaEquiv.symm e.edge
  let p := (MonoidalClosed.pre i).app C
  let θ := rightConeBoundaryCylinder (fst J Δ[1] ≫ b ≫ q) (snd Δ[0] Δ[1] ≫ e₀)
  have ha : a ≫ q = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hleft : SSet.ι₀ ≫ θ = i ≫ q := by
    apply coprod.hom_ext
    · rw [← SSet.ι₀_comp_assoc, rightConeBoundaryCylinder_left, coprod.inl_desc_assoc]
      exact CartesianMonoidalCategory.lift_fst_assoc _ _ _
    · rw [← SSet.ι₀_comp_assoc, rightConeBoundaryCylinder_right, coprod.inr_desc_assoc, ha]
      change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        snd _ _ ≫ e₀ = _
      rw [CartesianMonoidalCategory.lift_snd_assoc, ← SSet.stdSimplex.δ_one_eq_const]
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
  let z := coprod.desc (b ≫ q) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hright : SSet.ι₁ ≫ θ = z := by
    apply coprod.hom_ext
    · rw [← SSet.ι₁_comp_assoc, rightConeBoundaryCylinder_left, coprod.inl_desc]
      exact CartesianMonoidalCategory.lift_fst_assoc _ _ _
    · rw [← SSet.ι₁_comp_assoc, rightConeBoundaryCylinder_right, coprod.inr_desc]
      change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        snd _ _ ≫ e₀ = _
      rw [CartesianMonoidalCategory.lift_snd_assoc, ← SSet.stdSimplex.δ_zero_eq_const]
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  let α : SSet.Homotopy (i ≫ q) z := simplicialHomotopyOfCylinder θ hleft hright
  have hα : IsIso (natTransHom α) := by
    apply SliceClassification.isIso_homMk_of_homEdge α
    intro w
    rcases rhsBoundaryVertex_mem w with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · have h : (SliceClassification.homEdge α
          ((coprod.inl : J ⟶ J ⨿ Δ[0]).app _ j)).edge =
          (Edge.id ((b ≫ q).app (op ⦋0⦌) j)).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [SliceClassification.homEdge_yoneda]
        change vertexEvaluation ((coprod.inl : J ⟶ J ⨿ Δ[0]).app _ j) θ = _
        rw [← vertexEvaluation_whiskerRight]
        rw [rightConeBoundaryCylinder_left, vertexEvaluation_fst, yonedaEquiv_symm_id_edge]
        rfl
      exact isIso_homMk_of_edge_eq _ _ h.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
    · have h : (SliceClassification.homEdge α
          ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]).app _ k)).edge = e.edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [SliceClassification.homEdge_yoneda]
        change vertexEvaluation ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]).app _ k) θ = _
        rw [← vertexEvaluation_whiskerRight]
        rw [rightConeBoundaryCylinder_right, vertexEvaluation_postcomp, vertexEvaluation_snd,
          Category.id_comp]
      exact isIso_homMk_of_edge_eq e _ h.symm he
  let : Mono i := rhsBoundary_mono J
  have hp := (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1
    (quasicategoryIsofibrations_pre_of_mono i C)
  let l₀ := SSet.yonedaEquiv.symm (functionSpaceVertexEquiv P C q)
  let e₁ := curry θ
  have hl₀ : l₀ ≫ p = SSet.stdSimplex.δ (1 : Fin 2) ≫ e₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
      SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact (natTransEdge α).src_eq.symm
  have he₁ : Nonempty (Edge.mk' (SSet.yonedaEquiv e₁)).InvStruct := by
    apply (isIso_homMk_iff_nonempty_invStruct _).1
    exact isIso_homMk_of_edge_eq (natTransEdge α) _ rfl hα
  obtain ⟨l, hsrc, hl, hinv⟩ := hp.2 l₀ e₁ hl₀ he₁
  let y₁ := (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ l))
  let r := (functionSpaceVertexEquiv P C).symm y₁
  let edge : Edge (functionSpaceVertexEquiv P C q) (functionSpaceVertexEquiv P C r) :=
    (Edge.mk' (SSet.yonedaEquiv l)).ofEq (by
      change ((ihom P).obj C).δ 1 (SSet.yonedaEquiv l) = _
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply])
      (by rw [Equiv.apply_symm_apply]; exact (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm)
  let H := (functorSimplicialSetEdgeEquiv q r)
    (edge.ofEq (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)
  have hH : H.h = uncurry l := by
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv l)) = _
    rw [Equiv.symm_apply_apply]
  have hθ : (i ▷ Δ[1]) ≫ H.h = θ := by
    rw [hH, ← uncurry_pre_app, hl, uncurry_curry]
  have hbl : (coprod.inl : J ⟶ J ⨿ Δ[0]) ≫ i = b := coprod.inl_desc _ _
  have har : (coprod.inr : (Δ[0] : SSet.{u}) ⟶ J ⨿ Δ[0]) ≫ i = a := coprod.inr_desc _ _
  have hrB : (b ▷ Δ[1]) ≫ H.h = fst J Δ[1] ≫ b ≫ q := by
    rw [← hbl, comp_whiskerRight, Category.assoc, hθ]
    exact (rightConeBoundaryCylinder_left _ _).trans (congrArg (fun f ↦ fst J Δ[1] ≫ f ≫ q) hbl.symm)
  have hrA : (a ▷ Δ[1]) ≫ H.h = snd Δ[0] Δ[1] ≫ e₀ := by
    rw [← har, comp_whiskerRight, Category.assoc, hθ]
    exact rightConeBoundaryCylinder_right _ _
  have heq : (SliceClassification.homEdge H v).edge = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda]
    let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
    have hv : a.app (op ⦋0⦌) v₀ = v := by
      change _ = SSet.yonedaEquiv a
      exact (SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) a).symm.trans
        (congrArg SSet.yonedaEquiv (Category.id_comp _))
    change vertexEvaluation v H.h = _
    rw [← hv, ← vertexEvaluation_whiskerRight, hrA]
    calc
      vertexEvaluation v₀ (snd Δ[0] Δ[1] ≫ e₀) =
          vertexEvaluation v₀ (snd Δ[0] Δ[1]) ≫ e₀ := vertexEvaluation_postcomp _ _ _
      _ = _ := by rw [vertexEvaluation_snd, Category.id_comp]
  have hhy := congrArg (C.δ 0) heq
  rw [(SliceClassification.homEdge H v).tgt_eq, e.tgt_eq] at hhy
  refine ⟨r, H, hhy, ?_, hrB, heq⟩
  apply (isColimitDiagram_iff_of_areHomotopic ?_).1 hq
  let : (functorSimplicialSet P C).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply (areHomotopic_iff_exists_equivalenceEdge q r).2
  refine ⟨edge.edge, edge.src_eq.trans
    (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm,
    edge.tgt_eq.trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm, ?_⟩
  exact (isIso_homMk_iff_nonempty_invStruct _).2 hinv

end
end HigherToposTheory

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

universe u
noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] [Small.{u} X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)
variable (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core)

private theorem constantPrism_class {J C : SSet.{u}} (D : J ⟶ C)
    (H : SSet.Homotopy D D) (h : H.h = fst J Δ[1] ≫ D) :
    natTransHom H = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id]
  apply congrArg homMk
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) = _
  rw [Equiv.symm_apply_apply, yonedaEquiv_symm_id_edge, h]
  apply uncurry_injective
  rw [uncurry_curry]
  have hp : LeanFormalizations.Quasicategories.functionSpaceDiagramPoint D =
      (SSet.const (functionSpaceVertexEquiv J C D) : (Δ[0] : SSet.{u}) ⟶ _) :=
    SSet.yonedaEquiv_symm_zero _
  simpa only [hp, SSet.comp_const] using
    (LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint D (Δ[1] : SSet.{u})).symm

private theorem homotopySource_cast_h {J C : SSet.{u}} {a a' b : J ⟶ C} (h : a = a')
    (H : SSet.Homotopy a b) : (h ▸ H : SSet.Homotopy a' b).h = H.h := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The apex comparison from the actual outer unit is inverse to the specified comparison of
iterated and direct inverse image, after choosing the direct colimit cocone compatibly. -/
theorem exists_chosenNestedApexCertificate
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit)
    (α : SSet.Homotopy (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion)
      (sheafPullback (𝓕.nestedInclusion 𝓖)))
    (hα : IsIso (homMk (SliceClassification.homEdge α F))) :
    let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
    let J' := nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ
    let c := simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K)
    let M := sheafPullback (𝓕.nestedInclusion 𝓖)
    let L := sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion
    let αK := sheafValueMap (SliceClassification.homEdge α F) K.1
    ∃ (q : simplicialRightCone J ⟶ spaces.{u}) (r : simplicialRightCone J' ⟶ spaces.{u}),
      let v := simplicialRightConeVertex J
      ∃ (hqa : q.app (op ⦋0⦌) v = sheafValue (M.app (op ⦋0⦌) F) K.1)
        (hra : (c ≫ r).app (op ⦋0⦌) v = sheafValue (L.app (op ⦋0⦌) F) K.1)
        (H : SSet.Homotopy q (c ≫ r)),
        IsColimitDiagram q ∧ IsColimitDiagram r ∧
        simplicialRightConeDiagram.app J ≫ q = 𝓕.ambientNeighborhoodDiagram 𝓖 F K ∧
        simplicialRightConeDiagram.app J' ≫ r =
          𝓕.coreNeighborhoodDiagram 𝓖 ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K ∧
        (simplicialRightConeDiagram.app J ▷ Δ[1]) ≫ H.h =
          uncurry (SSet.yonedaEquiv.symm ((η.component F).map
            ((sheavesOfSpace X spaces.{u}).ι ≫
              (MonoidalClosed.pre (CategoryTheory.nerveMap (posetSubIncl
                (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))) ≫
                  compactOpensInclusion X)).app spaces.{u})).edge) ∧
        homMk ((SliceClassification.homEdge H v).ofEq hqa hra) ≫ homMk αK = 𝟙 _ := by
  intro J J' c M L αK
  let v := simplicialRightConeVertex J
  let b := simplicialRightConeDiagram.app J
  let D := 𝓕.ambientNeighborhoodDiagram 𝓖 F K
  let : J.Quasicategory := inferInstanceAs ((nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ).Quasicategory)
  let : FunctorToTypes.Small.{u} J := small_nerve_op
  obtain ⟨q, r, H, hq, hr, hqb, hrb, hra, hH, hi⟩ :=
    𝓕.exists_nestedPrismEquivalence 𝓖 F K η hη
  let R := c ≫ r
  have hRc : IsColimitDiagram R :=
    (isColimitDiagram_restrict_iff (𝓕.isCofinal_traceNbhds 𝓖 K) r).1 hr
  let U := SliceClassification.homEdge H v
  let y := sheafValue (M.app (op ⦋0⦌) F) K.1
  let f := αK.ofEq hra.symm (rfl : y = y)
  have hαK : IsIso (homMk αK) := by
    let g := sheafEvaluation spaces.{u} K.1
    apply isIso_homMk_of_edge_eq ((SliceClassification.homEdge α F).map g) αK rfl
    rw [← mapHomotopyCategory_map_homMk]
    let := hα
    infer_instance
  have hf : IsIso (homMk f) := isIso_homMk_of_edge_eq αK _ rfl hαK
  obtain ⟨e, he⟩ : ∃ e : Edge (q.app (op ⦋0⦌) v) y, homMk e = homMk U ≫ homMk f :=
    exists_edge_of_homotopyCategory_hom (homMk U ≫ homMk f)
  have hie : IsIso (homMk e) := by rw [he]; let := hi; let := hf; infer_instance
  obtain ⟨q', P, hqa, hq', hP, hPe⟩ := exists_changeColimitApex q hq e hie
  have hq'b : b ≫ q' = D := by
    have he := congrArg ((SSet.ι₁ : J ⟶ J ⊗ Δ[1]) ≫ ·) hP
    change SSet.ι₁ ≫ ((b ▷ Δ[1]) ≫ P.h) = SSet.ι₁ ≫ fst J Δ[1] ≫ b ≫ q at he
    rw [SSet.ι₁_comp_assoc, P.h₁] at he
    exact he.trans hqb
  let F₀ : SSet.Homotopy D (b ≫ R) :=
    Eq.rec (motive := fun D' _ ↦ SSet.Homotopy D' (b ≫ R))
      (SliceClassification.homotopyPrecomp b H) hqb
  have hF₀ : F₀.h = (b ▷ Δ[1]) ≫ H.h :=
    homotopySource_cast_h hqb (SliceClassification.homotopyPrecomp b H)
  obtain ⟨H', hH'⟩ := exists_colimitPrism F₀ hq'b rfl hq' hRc
  have hcomp : natTransHom P ≫ natTransHom H' = natTransHom H := by
    apply colimitPrismHom_faithful_over (J := J) hq hRc hqb rfl
    let I : SSet.Homotopy D D := simplicialHomotopyOfCylinder (fst J Δ[1] ≫ D) rfl rfl
    have hI : I.h = (b ▷ Δ[1]) ≫ P.h := by rw [hP, hqb]; rfl
    change natTransWhiskerLeft b hqb rfl (natTransHom P ≫ natTransHom H') =
      natTransWhiskerLeft b hqb rfl (natTransHom H)
    rw [natTransWhiskerLeft_comp b hqb hq'b rfl,
      natTransWhiskerLeft_natTransHom b hqb hq'b P I hI,
      natTransWhiskerLeft_natTransHom b hq'b rfl H' F₀ hH'.symm,
      natTransWhiskerLeft_natTransHom b hqb rfl H F₀ hF₀, constantPrism_class D I rfl]
    exact Category.id_comp (natTransHom F₀)
  refine ⟨q', r, hqa, hra, H', hq', hr, hq'b, hrb, hH'.trans (hF₀.trans hH), ?_⟩
  have h := homMk_homEdge_comp_of_natTransHom_comp hcomp v
  have hcast := homMk_ofEq_comp h rfl hqa rfl
  have heq : homMk ((SliceClassification.homEdge P v).ofEq rfl hqa) = homMk e :=
    congrArg homMk (Edge.ext hPe)
  let w := (SliceClassification.homEdge H' v).ofEq hqa rfl
  change homMk ((SliceClassification.homEdge P v).ofEq rfl hqa) ≫ homMk w = homMk U at hcast
  rw [heq, he, Category.assoc] at hcast
  let := hi
  let := hf
  have hinv : homMk f ≫ homMk w = 𝟙 _ :=
    (cancel_epi (homMk U)).1 (hcast.trans (Category.comp_id _).symm)
  have hw : homMk w = inv (homMk f) :=
    (cancel_epi (homMk f)).1 (hinv.trans (IsIso.hom_inv_id _).symm)
  have hright : homMk w ≫ homMk f = homMk (Edge.id y) := by
    rw [hw, IsIso.inv_hom_id, HomotopyCategory.homMk_id]
  have hfinal := homMk_ofEq_comp hright rfl hra rfl
  change homMk ((SliceClassification.homEdge H' v).ofEq hqa hra) ≫ homMk αK =
    homMk (Edge.id y) at hfinal
  simpa only [HomotopyCategory.homMk_id] using hfinal

end
end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
