module

import HigherToposTheory.Appendix.PosetHomotopyColimitReplacement
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.StrictFilteredRightCones

/-!
# Moving example for HTT Remark A.3.6.6 (poset replacement of homotopy colimits)

Uses the non-poset indexing category `WalkingParallelPair` (`left ≠ right : zero ⟶ one`) and a
nonconstant diagram into the discrete fibrant simplicial category on `Fin 3` (`zero ↦ 0, one ↦ 1`).
Verifies concretely that:
- `WalkingParallelPair` is genuinely not a poset while `cofinalPoset (nerve WalkingParallelPair)`
  is a `PartialOrder`;
- the cocone with apex `1` genuinely exhibits a homotopy colimit both on `WalkingParallelPair` and
  after reindexing to the poset `cofinalPoset (nerve WalkingParallelPair)`;
- the cocone with apex `2` fails to exhibit a homotopy colimit both before and after poset
  reindexing.
-/

open CategoryTheory CategoryTheory.Limits EnrichedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PosetHomotopyColimits HigherToposTheory.DiscreteIndex
open scoped Simplicial

namespace PosetHomotopyColimitReplacementExamples

private abbrev D :=
  ForgetEnrichment SSet.{0} (discreteSimplicialCategory (Cat.of (Fin 3)))

private theorem D_hom_kan (x y : D) : (x ⟶[SSet.{0}] y).KanComplex := by
  let hom := (show Fin 3 from x) ⟶ (show Fin 3 from y)
  let e : (x ⟶[SSet.{0}] y) ≅ (SimplicialObject.const (Type 0)).obj hom :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
      simp only [Iso.refl_hom]
      apply ConcreteCategory.hom_ext
      exact DiscreteIndex.restrict α)
  exact CartesianSectionComparison.kanComplex_of_iso e

private def toD : Fin 3 ⥤ D where
  obj x := x
  map f := DiscreteIndex.point f
  map_id _ := rfl
  map_comp _ _ := rfl

private def baseDiagram : WalkingParallelPair ⥤ Fin 3 where
  obj
    | .zero => (0 : Fin 3)
    | .one => (1 : Fin 3)
  map
    | .id .zero => 𝟙 (0 : Fin 3)
    | .id .one => 𝟙 (1 : Fin 3)
    | .left => homOfLE (by decide : (0 : Fin 3) ≤ 1)
    | .right => homOfLE (by decide : (0 : Fin 3) ≤ 1)
  map_id
    | .zero => rfl
    | .one => rfl
  map_comp _ _ := Subsingleton.elim _ _

private def baseCoconeAt (k : Fin 3) (hk : (1 : Fin 3) ≤ k) : Cocone baseDiagram where
  pt := k
  ι :=
    { app
        | .zero => homOfLE (le_trans (by decide : (0 : Fin 3) ≤ 1) hk)
        | .one => homOfLE hk
      naturality _ _ _ := Subsingleton.elim _ _ }

private def baseCoconeAtOne_isColimit : IsColimit (baseCoconeAt 1 (by decide)) where
  desc s := s.ι.app .one
  fac s j := by cases j <;> apply Subsingleton.elim
  uniq s m _ := Subsingleton.elim _ _

private theorem baseCoconeAtTwo_not_isColimit :
    ¬ Nonempty (IsColimit (baseCoconeAt 2 (by decide))) := by
  rintro ⟨hc⟩
  have hle : (2 : Fin 3) ≤ 1 := leOfHom (hc.desc (baseCoconeAt 1 (by decide)))
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) hle

private abbrev movingDiagram : WalkingParallelPair ⥤ D := baseDiagram ⋙ toD

private abbrev coconeAt (k : Fin 3) (hk : (1 : Fin 3) ≤ k) : Cocone movingDiagram :=
  toD.mapCocone (baseCoconeAt k hk)

/-- Any two simplicial maps into the nerve of a preorder that agree on `0`-simplices are equal. -/
private theorem nerve_preorder_hom_ext {X : SSet.{0}} {f g : X ⟶ nerve (Fin 3)}
    (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  refine ComposableArrows.ext (F := f.app n x) (G := g.app n x) (fun i ↦ ?_)
    (fun _ _ ↦ Subsingleton.elim _ _)
  have hi := h0 (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  have hf : (f.app n x).obj i =
      (f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)).obj 0 := by
    have := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) x
    exact congr_arg (fun a : ComposableArrows (Fin 3) 0 ↦ a.obj 0) this.symm
  have hg : (g.app n x).obj i =
      (g.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)).obj 0 := by
    have := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) x
    exact congr_arg (fun a : ComposableArrows (Fin 3) 0 ↦ a.obj 0) this.symm
  rw [hf, hg, hi]

private theorem isColimitDiagram_postcomp_iso_iff {K X Y : SSet.{0}} (e : X ≅ Y)
    (f : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ X) :
    IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  have h : ∀ {A B : SSet.{0}} (iso : A ≅ B) (g : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ A),
      IsColimitDiagram g → IsColimitDiagram (g ≫ iso.hom) := by
    intro A B iso g hg n b hb
    let chFwd := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)
      (simplicialJoinInl K Δ[0] ≫ g) (𝟙 K) iso.hom (by simp [Category.assoc])
    let chBwd := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ g)
      (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom) (𝟙 K) iso.inv (by simp [Category.assoc])
    have hcomp1 : chBwd ≫ chFwd = 𝟙 _ := by
      apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [← Category.id_comp (chBwd ≫ chFwd), ← Category.assoc (𝟙 _),
        simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
      have hid : simplicialJoinBifunctor.map (Prod.mkHom (𝟙 K)
          (𝟙 (simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id simplicialJoinBifunctor _
      rw [hid, Category.id_comp, Category.id_comp, Category.assoc, iso.inv_hom_id,
        Category.comp_id]
    have hb' : (b ≫ SSet.opFunctor.map chBwd).app (op ⦋0⦌)
        (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
        opObjEquiv.symm ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl K Δ[0] ≫ g)).symm ⟨g, rfl⟩) := by
      change (SSet.opFunctor.map chBwd).app (op ⦋0⦌) (b.app (op ⦋0⦌) _) = _
      rw [hb]
      apply opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply (simplicialUndercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      have hop : opObjEquiv ((SSet.opFunctor.map chBwd).app (op ⦋0⦌) (opObjEquiv.symm
          ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)).symm
            ⟨g ≫ iso.hom, rfl⟩))) =
          chBwd.app (op ⦋0⦌)
            ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)).symm
              ⟨g ≫ iso.hom, rfl⟩) := rfl
      rw [hop]
      have hch : SSet.yonedaEquiv.symm (chBwd.app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)).symm
            ⟨g ≫ iso.hom, rfl⟩)) =
          SSet.yonedaEquiv.symm
            ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)).symm
              ⟨g ≫ iso.hom, rfl⟩) ≫ chBwd := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [simplicialUndercategoryVertexEquiv_apply_val, hch,
        simplicialUndercategoryHomEquiv_change]
      have hid : simplicialJoinBifunctor.map (Prod.mkHom (𝟙 K) (𝟙 (Δ[0] : SSet.{0}))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id simplicialJoinBifunctor _
      rw [hid, Category.id_comp]
      have hsymm : (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom) Δ[0]
          (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv
            (simplicialJoinInl K Δ[0] ≫ g ≫ iso.hom)).symm ⟨g ≫ iso.hom, rfl⟩))).val =
          g ≫ iso.hom := by
        rw [← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
      rw [hsymm, Category.assoc, iso.hom_inv_id, Category.comp_id]
    obtain ⟨g', hg'⟩ := hg n (b ≫ SSet.opFunctor.map chBwd) hb'
    refine ⟨g' ≫ SSet.opFunctor.map chFwd, ?_⟩
    rw [← Category.assoc ∂Δ[n + 1].ι, hg', Category.assoc, ← CategoryTheory.Functor.map_comp,
      hcomp1, CategoryTheory.Functor.map_id, Category.comp_id]
  exact ⟨fun hf ↦ by simpa [Category.assoc] using h e.symm (f ≫ e.hom) hf, h e f⟩

set_option backward.isDefEq.respectTransparency false in
private theorem strictCoconeNerve_isColimit_iff (c : Cocone baseDiagram) :
    IsColimitDiagram (strictCoconeNerve (toD.mapCocone c)) ↔ Nonempty (IsColimit c) := by
  have : (SimplicialNerve D).Quasicategory := @SimplicialNerve.quasicategory D _ _ D_hom_kan
  let eD : nerve (Fin 3) ≅ SimplicialNerve D := discreteSimplicialNerveIso (Fin 3)
  let eI : nerve WalkingParallelPair ≅
      (SSet.uliftFunctor.{0, 0}).obj (nerve WalkingParallelPair) :=
    { hom := { app := fun _ ↦ ↾ULift.up, naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun _ ↦ ↾ULift.down, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have hnerve : simplicialRightConeFunctor.map eI.hom ≫
      strictCoconeNerve (toD.mapCocone c) ≫ eD.inv = nerveCoconeDiagram c := by
    apply (cancel_epi (OrdinaryRightCone.nerveIso WalkingParallelPair).hom).1
    apply nerve_preorder_hom_ext
    intro x
    obtain ⟨j, rfl⟩ : ∃ j : OrdinaryRightCone WalkingParallelPair, nerveEquiv.symm j = x :=
      ⟨nerveEquiv x, Equiv.symm_apply_apply _ _⟩
    cases j with
    | left a =>
      have hx : nerveEquiv.symm (Join.left a : OrdinaryRightCone WalkingParallelPair) =
          (nerveMap (OrdinaryRightCone.incl WalkingParallelPair)).app (op ⦋0⦌)
            (nerveEquiv.symm a) := rfl
      rw [hx]
      have hL : ((nerveMap (OrdinaryRightCone.incl WalkingParallelPair) ≫
          (OrdinaryRightCone.nerveIso WalkingParallelPair).hom ≫
          simplicialRightConeFunctor.map eI.hom ≫
          strictCoconeNerve (toD.mapCocone c) ≫ eD.inv).app (op ⦋0⦌)
            (nerveEquiv.symm a)) = (nerveMap baseDiagram).app (op ⦋0⦌) (nerveEquiv.symm a) := by
        rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_base, ← Category.assoc,
          ← simplicialRightConeDiagram.naturality eI.hom, Category.assoc,
          ← Category.assoc _ (strictCoconeNerve _), strictCoconeNerve_base]
        have hcomp : eI.hom ≫ liftedStrictDiagramNerve (baseDiagram ⋙ toD) =
            nerveMap baseDiagram ≫ eD.hom := by
          ext d s
          rw [show eD.hom = nerveToDiscreteSimplicialNerve (Fin 3) from
            discreteSimplicialNerveIso_hom (Fin 3)]
          refine EnrichedFunctor.ext SSet.{0} (fun i ↦ rfl) (fun i j ↦ ?_)
          apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro f
          exact @Subsingleton.elim ((show Fin 3 from _) ⟶ (show Fin 3 from _)) inferInstance _ _
        change ((eI.hom ≫ liftedStrictDiagramNerve (baseDiagram ⋙ toD)) ≫ eD.inv).app (op ⦋0⦌)
            (nerveEquiv.symm a) = _
        rw [hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hR : ((nerveMap (OrdinaryRightCone.incl WalkingParallelPair) ≫
          (OrdinaryRightCone.nerveIso WalkingParallelPair).hom ≫
          nerveCoconeDiagram c).app (op ⦋0⦌) (nerveEquiv.symm a)) =
            (nerveMap baseDiagram).app (op ⦋0⦌) (nerveEquiv.symm a) := by
        rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_base]
        erw [nerveCoconeDiagram_inl]
      exact hL.trans hR.symm
    | right b =>
      have hb : b = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst hb
      have hx : (nerveEquiv.symm (OrdinaryRightCone.apex WalkingParallelPair)) =
          (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex WalkingParallelPair)) :
            Δ[0] ⟶ nerve (OrdinaryRightCone WalkingParallelPair)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) := rfl
      change _ = _
      rw [show (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone WalkingParallelPair) =
        OrdinaryRightCone.apex WalkingParallelPair from rfl, hx]
      have hL : (((SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex WalkingParallelPair)) :
          Δ[0] ⟶ nerve (OrdinaryRightCone WalkingParallelPair)) ≫
          (OrdinaryRightCone.nerveIso WalkingParallelPair).hom ≫
          simplicialRightConeFunctor.map eI.hom ≫
          strictCoconeNerve (toD.mapCocone c) ≫ eD.inv).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = nerveEquiv.symm c.pt := by
        rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_apex]
        have hpt : simplicialRightConePoint.app (nerve WalkingParallelPair) ≫
            simplicialRightConeFunctor.map eI.hom =
            simplicialRightConePoint.app
              ((SSet.uliftFunctor.{0, 0}).obj (nerve WalkingParallelPair)) :=
          (simplicialRightConePoint.naturality eI.hom).symm.trans (Category.id_comp _)
        rw [← Category.assoc, hpt]
        have hEq : (simplicialRightConePoint.app _ ≫
            strictCoconeNerve (toD.mapCocone c)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            eD.hom.app (op ⦋0⦌) (nerveEquiv.symm c.pt) := by
          unfold strictCoconeNerve
          have h1 := congr_arg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (congr_arg (· ≫ liftedStrictDiagramNerve (ordinaryRightConeExtension (toD.mapCocone c)))
              (show simplicialRightConePoint.app
                  ((SSet.uliftFunctor.{0, 0}).obj (nerve WalkingParallelPair)) ≫
                  (liftedRightConeIso.{0, 0} WalkingParallelPair).inv =
                  SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex WalkingParallelPair))) by
                rw [Iso.comp_inv_eq]
                unfold liftedRightConeIso LeanFormalizations.Quasicategories.uliftJoinStdIso
                simp only [Iso.trans_hom, Functor.mapIso_hom]
                have h2 : (SSet.const (ULift.up (nerveEquiv.symm
                    (OrdinaryRightCone.apex WalkingParallelPair))) :
                    (Δ[0] : SSet.{0}) ⟶ (SSet.uliftFunctor.{0, 0}).obj
                      (nerve (OrdinaryRightCone WalkingParallelPair))) =
                    (LeanFormalizations.Quasicategories.uliftStdIso.{0, 0} ⦋0⦌).inv ≫
                      (SSet.uliftFunctor.{0, 0}).map
                        (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex WalkingParallelPair)) :
                          (Δ[0] : SSet.{0}) ⟶ nerve (OrdinaryRightCone WalkingParallelPair)) := by
                  ext d x; rfl
                rw [h2, Category.assoc, ← Category.assoc ((SSet.uliftFunctor.{0, 0}).map _),
                  ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_apex]
                symm
                change _ ≫ ((SSet.uliftFunctor.{0, 0}).map
                    (LeanFormalizations.Quasicategories.simplicialJoinInr
                      (nerve WalkingParallelPair) Δ[0]) ≫
                  (LeanFormalizations.Quasicategories.uliftJoinIso _ _).hom) ≫ _ = _
                rw [LeanFormalizations.Quasicategories.uliftJoinIso_inr]
                have h3 := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
                  (𝟙 ((SSet.uliftFunctor.{0, 0}).obj (nerve WalkingParallelPair)))
                  (LeanFormalizations.Quasicategories.uliftStdIso.{0, 0} ⦋0⦌).hom
                exact (congr_arg ((LeanFormalizations.Quasicategories.uliftStdIso.{0, 0} ⦋0⦌).inv ≫
                  ·) h3).trans (Iso.inv_hom_id_assoc _ _)))
          refine h1.trans ?_
          rw [show eD.hom = nerveToDiscreteSimplicialNerve (Fin 3) from
            discreteSimplicialNerveIso_hom (Fin 3)]
          refine EnrichedFunctor.ext SSet.{0} (fun i ↦ rfl) (fun i j ↦ ?_)
          apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro f
          exact @Subsingleton.elim ((show Fin 3 from _) ⟶ (show Fin 3 from _)) inferInstance _ _
        have := congr_arg (eD.inv.app (op ⦋0⦌)) hEq
        simpa [Category.assoc] using this
      have hR : (((SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex WalkingParallelPair)) :
          Δ[0] ⟶ nerve (OrdinaryRightCone WalkingParallelPair)) ≫
          (OrdinaryRightCone.nerveIso WalkingParallelPair).hom ≫
          nerveCoconeDiagram c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
            nerveEquiv.symm c.pt := by
        rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_apex]
        erw [nerveCoconeDiagram_inr]
        rfl
      exact hL.trans hR.symm
  have : IsIso eI.hom := eI.isIso_hom
  have h1 : IsColimitDiagram (strictCoconeNerve (toD.mapCocone c)) ↔
      IsColimitDiagram (simplicialRightConeFunctor.map eI.hom ≫
        strictCoconeNerve (toD.mapCocone c)) :=
    isColimitDiagram_restrict_iff (isCofinal_of_isIso eI.hom) _
  have h2 : IsColimitDiagram (simplicialRightConeFunctor.map eI.hom ≫
        strictCoconeNerve (toD.mapCocone c)) ↔
      IsColimitDiagram (simplicialRightConeFunctor.map eI.hom ≫
        strictCoconeNerve (toD.mapCocone c) ≫ eD.inv) := by
    rw [← Category.assoc]
    exact (isColimitDiagram_postcomp_iso_iff eD.symm _).symm
  rw [h1, h2, hnerve]
  exact isColimitDiagram_nerveCoconeDiagram_iff c

-- The indexing category is genuinely not a poset, the diagram is nonconstant, and the replacement
-- index is a partial order.
example : WalkingParallelPairHom.left ≠ WalkingParallelPairHom.right := by decide
example : baseDiagram.obj .zero ≠ baseDiagram.obj .one := by decide
example : PartialOrder (cofinalPoset (nerve WalkingParallelPair)) := inferInstance

-- Positive and negative controls on the non-poset index `WalkingParallelPair` and its poset
-- replacement `cofinalPoset (nerve WalkingParallelPair)`: apex `1` exhibits a homotopy colimit
-- on both, and apex `2` exhibits a homotopy colimit on neither.
example :
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{0}
      (ForgetEnrichment SSet.{0}
        (discreteSimplicialCategory (Cat.of (AsSmall.{0} WalkingParallelPair)))))
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{0}
      (ForgetEnrichment SSet.{0}
        (discreteSimplicialCategory (Cat.of (AsSmall.{0}
          (cofinalPoset (nerve WalkingParallelPair)))))))
    (raisedCocone (coconeAt 1 (by decide))).ExhibitsHomotopyColimit ∧
    (raisedCocone ((coconeAt 1 (by decide)).whisker (index WalkingParallelPair))).ExhibitsHomotopyColimit ∧
    ¬ (raisedCocone (coconeAt 2 (by decide))).ExhibitsHomotopyColimit ∧
    ¬ (raisedCocone ((coconeAt 2 (by decide)).whisker (index WalkingParallelPair))).ExhibitsHomotopyColimit := by
  let _ := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{0}
    (ForgetEnrichment SSet.{0}
      (discreteSimplicialCategory (Cat.of (AsSmall.{0} WalkingParallelPair)))))
  let _ := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{0}
    (ForgetEnrichment SSet.{0}
      (discreteSimplicialCategory (Cat.of (AsSmall.{0}
        (cofinalPoset (nerve WalkingParallelPair)))))))
  have h1 : (raisedCocone (coconeAt 1 (by decide))).ExhibitsHomotopyColimit :=
    (isColimitDiagram_strictCoconeNerve_iff D_hom_kan _).1
      ((strictCoconeNerve_isColimit_iff (baseCoconeAt 1 (by decide))).2
        ⟨baseCoconeAtOne_isColimit⟩)
  have h2 : ¬ (raisedCocone (coconeAt 2 (by decide))).ExhibitsHomotopyColimit := fun h ↦
    baseCoconeAtTwo_not_isColimit
      ((strictCoconeNerve_isColimit_iff (baseCoconeAt 2 (by decide))).1
        ((isColimitDiagram_strictCoconeNerve_iff D_hom_kan _).2 h))
  exact ⟨h1,
    (exhibitsHomotopyColimit_whisker_index_iff D_hom_kan (coconeAt 1 (by decide))).1 h1,
    h2,
    fun h ↦ h2 ((exhibitsHomotopyColimit_whisker_index_iff D_hom_kan (coconeAt 2 (by decide))).2 h)⟩

end PosetHomotopyColimitReplacementExamples
