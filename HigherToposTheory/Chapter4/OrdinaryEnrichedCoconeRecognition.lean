module

public import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
public import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import HigherToposTheory.Chapter4.PushoutPasting
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase

/-!
# Ordinary cocones in the strict enriched colimit criterion

We compare the two cone maps before postcomposing with the ordinary
extension. In the nerve of the free ordinary right cone, the base and
the terminal apex determine even the mixed arrows. This avoids assuming
that restrictions to the base and apex suffice in an arbitrary target.
-/

open CategoryTheory EnrichedOrdinaryCategory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories (uliftJoinStdIso uliftJoinIso uliftStdIso uliftJoinIso_inr)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.DiscreteIndex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v
set_option maxHeartbeats 600000

private def nerveEquivFunctor (I D : Type u) [SmallCategory I] [SmallCategory D] :
    (I ⥤ D) ≃ (nerve I ⟶ nerve D) :=
  (Functor.equivCatHom I D).trans nerveFunctor.fullyfaithful.homEquiv

private theorem cone_ext {J D : Type u} [SmallCategory J] [SmallCategory D]
    {t : D} (ht : IsTerminal t) (p q : simplicialRightCone (nerve J) ⟶ nerve D)
    (hb : simplicialRightConeDiagram.app _ ≫ p = simplicialRightConeDiagram.app _ ≫ q)
    (hp : simplicialRightConePoint.app _ ≫ p = SSet.const (nerveEquiv.symm t))
    (hq : simplicialRightConePoint.app _ ≫ q = SSet.const (nerveEquiv.symm t)) : p = q := by
  let e := OrdinaryRightCone.nerveIso J
  obtain ⟨P, hP⟩ := (nerveEquivFunctor _ D).surjective (e.hom ≫ p)
  obtain ⟨Q, hQ⟩ := (nerveEquivFunctor _ D).surjective (e.hom ≫ q)
  have ha (G : OrdinaryRightCone J ⥤ D) (g : simplicialRightCone (nerve J) ⟶ nerve D)
      (hG : nerveMap G = e.hom ≫ g)
      (hg : simplicialRightConePoint.app _ ≫ g = SSet.const (nerveEquiv.symm t)) :
      ∀ a, G.obj (Join.right a) = t := by
    intro a
    rw [Subsingleton.elim a (ULift.up 0)]
    have h := congrArg ((SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex J)) : Δ[0] ⟶ _) ≫ ·) hG
    rw [← Category.assoc, OrdinaryRightCone.nerveIso_hom_apex, hg] at h
    have h' := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) h
    rw [yonedaEquiv_comp, yonedaEquiv_const, yonedaEquiv_const] at h'
    exact congrArg nerveEquiv h'
  have h₁ := ha P p hP hp
  have h₂ := ha Q q hQ hq
  have hl : OrdinaryRightCone.incl J ⋙ P = OrdinaryRightCone.incl J ⋙ Q := by
    apply (nerveEquivFunctor _ D).injective
    change nerveMap (OrdinaryRightCone.incl J) ≫ nerveEquivFunctor _ D P =
      nerveMap (OrdinaryRightCone.incl J) ≫ nerveEquivFunctor _ D Q
    rw [hP, hQ, ← Category.assoc, ← Category.assoc, OrdinaryRightCone.nerveIso_hom_base, hb]
  apply (cancel_epi e.hom).1
  rw [← hP, ← hQ]
  apply congrArg
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) ?_
  · cases x with
    | left x => exact Functor.congr_obj hl x
    | right a => exact (h₁ a).trans (h₂ a).symm
  · intro x y f
    cases f using Join.homInduction with
    | left x y f => exact Functor.congr_hom hl f
    | right x y f => exact (ht.ofIso (eqToIso (h₁ y).symm)).hom_ext _ _
    | edge x y => exact (ht.ofIso (eqToIso (h₁ y).symm)).hom_ext _ _

variable (I : Type u) [SmallCategory I]


@[reassoc] private theorem liftedRightConeIso_apex :
    simplicialRightConePoint.app ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ≫ (liftedRightConeIso.{u, v} I).inv =
      SSet.const (ULift.up.{v} (nerveEquiv.symm (OrdinaryRightCone.apex I))) := by
  apply (cancel_mono (liftedRightConeIso.{u, v} I).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : (SSet.const (ULift.up.{v} (nerveEquiv.symm (OrdinaryRightCone.apex I))) :
      Δ[0] ⟶ (SSet.uliftFunctor.{v, u}).obj (nerve (OrdinaryRightCone I))) =
      (uliftStdIso ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex I))) := by
    ext d x
    rfl
  rw [h, liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    ← Category.assoc ((SSet.uliftFunctor.{v, u}).map _), ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_apex,
    uliftJoinStdIso, Iso.trans_hom, ← Category.assoc ((SSet.uliftFunctor.{v, u}).map _)]
  change _ = _ ≫ ((SSet.uliftFunctor.{v, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve I) Δ[0]) ≫
    (uliftJoinIso _ _).hom) ≫ _
  rw [uliftJoinIso_inr]
  have h' := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 ((SSet.uliftFunctor.{v, u}).obj (nerve I))) (uliftStdIso.{u, v} ⦋0⦌).hom
  exact ((congrArg ((uliftStdIso.{u, v} ⦋0⦌).inv ≫ ·) h').trans (Iso.inv_hom_id_assoc _ _)).symm

private def universal : StrictEnrichedCocone (I := ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} I))))
    (C := ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} (OrdinaryRightCone I)))))
    (discreteSimplicialMap (asSmallLift (OrdinaryRightCone.incl I)).toCatHom) where
  pt := AsSmall.up.obj (OrdinaryRightCone.apex I)
  leg x := point (AsSmall.up.map (Join.edge (AsSmall.down.obj x) (ULift.up 0)))
  compatibility x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, _⟩
    rfl

private theorem universal_nerve :
    simplicialRightConeFunctor.map
        ((nerveAsSmallIso.{u, u, v} I).hom ≫ (discreteSimplicialNerveIso (AsSmall.{v} I)).hom) ≫
      (universal.{u, v} I).nerve =
    (liftedRightConeIso.{u, v} I).inv ≫ (nerveAsSmallIso (OrdinaryRightCone I)).hom ≫
      (discreteSimplicialNerveIso (AsSmall.{v} (OrdinaryRightCone I))).hom := by
  let e := nerveAsSmallIso.{u, u, v} I
  let a := discreteSimplicialNerveIso (AsSmall.{v} (OrdinaryRightCone I))
  let t := AsSmall.up.{u,u,v}.obj (OrdinaryRightCone.apex I)
  have ht : IsTerminal t := by
    let : (AsSmall.up.{u,u,v} (C := OrdinaryRightCone I)).IsEquivalence :=
      AsSmall.equiv.isEquivalence_functor
    exact IsTerminal.isTerminalObj _ _ (OrdinaryRightCone.apexIsTerminal I)
  rw [Functor.map_comp, Category.assoc]
  apply (cancel_mono a.inv).1
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (Iso.eq_inv_comp (simplicialRightConeFunctor.mapIso e)).1
  apply cone_ext ht
  · simp only [Functor.mapIso_inv, ← simplicialRightConeDiagram.naturality_assoc,
      Functor.id_map]
    have hb := liftedRightConeIso_base.{u, v} I
    rw [← hb, Category.assoc, Iso.hom_inv_id_assoc, nerveAsSmallIso_naturality,
      Iso.inv_hom_id_assoc]
    have h := nerveToDiscreteSimplicialNerve_naturality
      (asSmallLift.{u, u, v} (OrdinaryRightCone.incl I))
    rw [← discreteSimplicialNerveIso_hom, ← discreteSimplicialNerveIso_hom] at h
    erw [(universal.{u,v} I).nerve_base_assoc, ← Category.assoc]
    exact (Iso.comp_inv_eq _).2 h.symm
  · erw [← simplicialRightConePoint.naturality_assoc, Functor.const_obj_map, Category.id_comp,
      (universal.{u,v} I).nerve_apex_assoc, Iso.comp_inv_eq]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_const]
    apply (simplicialNerveVertexEquiv _).injective
    rfl
  · erw [Functor.mapIso_inv, ← simplicialRightConePoint.naturality_assoc, Functor.const_obj_map,
      Category.id_comp, liftedRightConeIso_apex_assoc]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_const, yonedaEquiv_const]
    rfl

/-- Identify the lifted ordinary index nerve with the coherent nerve of its
constant-Hom enrichment in the target universe. -/
public def indexNerveIso : (SSet.uliftFunctor.{v,u}).obj (nerve I) ≅
    simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of (AsSmall.{v} I))) :=
  nerveAsSmallIso I ≪≫ discreteSimplicialNerveIso _

variable {I} {D : Type (max u v)} [SmallCategory D] [SimplicialCategory D]
  {F : I ⥤ D}

/-- The enriched cocone on the raised ordinary diagram. Its mixed arrows
are the original legs, not legs chosen using a colimit property. -/
@[expose] public def raisedCocone (c : Cocone F) : StrictEnrichedCocone
    (I := ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} I))))
    (ordinaryFunctorEnriched (AsSmall.down ⋙ F)) where
  pt := c.pt
  leg x := eHomEquiv SSet.{max u v} (c.ι.app (AsSmall.down.obj x))
  compatibility := enrich_cocone_compatibility (c.whisker AsSmall.down)

public theorem raisedCocone_pt (c : Cocone F) : (raisedCocone c).pt = c.pt := rfl

public theorem raisedCocone_leg (c : Cocone F) (i : I) :
    (raisedCocone c).leg (AsSmall.up.obj i) = eHomEquiv SSet.{max u v} (c.ι.app i) := rfl

/-- Comparison of the entire simplicial maps, including mixed simplices. -/
public theorem raisedCocone_nerve (c : Cocone F) :
    simplicialRightConeFunctor.map (indexNerveIso.{u,v} I).hom ≫ (raisedCocone c).nerve =
      strictCoconeNerve c := by
  have h : raisedCocone c = (universal.{u,v} I).postcompose
      (ordinaryFunctorEnriched (AsSmall.down ⋙ ordinaryRightConeExtension c)) := rfl
  rw [h]
  unfold indexNerveIso strictCoconeNerve
  rw [StrictEnrichedCocone.nerve_postcompose, Iso.trans_hom, ← Category.assoc,
    universal_nerve, Category.assoc]
  apply congrArg
  ext d x
  exact discreteNerveChain_comp_enriched
    (AsSmall.down.{u,u,v} ⋙ ordinaryRightConeExtension c)
    ((AsSmall.up.mapComposableArrows d.unop.len).obj x.down)

/-- Ordinary-index instance of the strict nerve criterion, on the actual
ordinary cocone extension. -/
public theorem isColimitDiagram_strictCoconeNerve_iff
    (hD : ∀ x y : D, (x ⟶[SSet.{max u v}] y).KanComplex) (c : Cocone F) :
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{max u v}
      (ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} I)))))
    IsColimitDiagram (strictCoconeNerve c) ↔ (raisedCocone c).ExhibitsHomotopyColimit := by
  have hh : IsColimitDiagram (raisedCocone c).nerve ↔
      IsColimitDiagram (strictCoconeNerve c) := by
    rw [← raisedCocone_nerve]
    exact isColimitDiagram_iff_of_iso (indexNerveIso.{u,v} I) (raisedCocone c).nerve
  apply hh.symm.trans
  apply (raisedCocone c).isColimitDiagram_nerve_iff_exhibitsHomotopyColimit hD
  intro x y
  let hom := (show AsSmall.{v} I from x) ⟶ (show AsSmall.{v} I from y)
  let e : (x ⟶[SSet.{max u v}] y) ≅ (SimplicialObject.const (Type (max u v))).obj hom :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      apply ConcreteCategory.hom_ext
      exact restrict α)
  exact LeanFormalizations.Quasicategories.kanComplex_of_iso e.hom

section Bifibrant

variable {A : Type v} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] {G : I ⥤ BifibrantObject A}

/-- The diagram in the actual lifted enrichment of the bifibrant objects. -/
public def bifibrantDiagram (G : I ⥤ BifibrantObject A) :
    EnrichedFunctor SSet.{max u v}
      (ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} I))))
      (ForgetEnrichment SSet.{max u v} (bifibrantSimplicialCategory.{u,v,u,0} A)) :=
  ordinaryFunctorEnriched (AsSmall.down ⋙ G ⋙ liftedBifibrantOrdinary A)

/-- Extend the original bifibrant cocone in the very enrichment used by
`modelBifibrantNerve`. -/
public def bifibrantCocone (c : Cocone G) : StrictEnrichedCocone (bifibrantDiagram G) :=
  raisedCocone ((liftedBifibrantOrdinary A).mapCocone c)

public theorem bifibrantCocone_nerve (c : Cocone G) :
    simplicialRightConeFunctor.map (indexNerveIso.{u,v} I).hom ≫ (bifibrantCocone c).nerve =
      bifibrantCoconeNerve c :=
  raisedCocone_nerve ((liftedBifibrantOrdinary A).mapCocone c)

/-- HTT 4.2.4.1 on the supplied bifibrant cocone, without changing the
index universe of the ordinary input or replacing the coherent nerve. -/
public theorem isColimitDiagram_bifibrantCoconeNerve_iff
    (hA : IsSimplicialModelCategory.{u} A) (c : Cocone G) :
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{max u v}
      (ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} I)))))
    IsColimitDiagram (bifibrantCoconeNerve c) ↔ (bifibrantCocone c).ExhibitsHomotopyColimit := by
  obtain ⟨T, hT⟩ := hA
  exact isColimitDiagram_strictCoconeNerve_iff.{u,v}
    (D := ForgetEnrichment SSet.{max u v} (bifibrantSimplicialCategory.{u,v,u,0} A))
    (bifibrant_hom_kan.{u,v,u,0} A (T.enrichedModelTensors hT))
    ((liftedBifibrantOrdinary A).mapCocone c)

end Bifibrant

end

end HigherToposTheory.DiscreteIndex
