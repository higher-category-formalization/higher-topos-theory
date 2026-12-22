module

import all HigherToposTheory.Chapter4.OriginalThinConeEvaluation
import all HigherToposTheory.Chapter4.OriginalThinYonedaCone
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeNerve
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
import all HigherToposTheory.Chapter1.StrictSimplicialDiagrams
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The original evaluated Yoneda cylinder

The shape is the universe lift of the opposite of the original coherent
nerve. All comparisons use the original enriched natural transformation.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)
  (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)

local notation "Idx" => NativeCoherentOpposite.O (EnrichedCat.of SSet I)
local notation "Coefficients" => StrictSimplicialDiagrams.coefficientSupport (EnrichedCat.of SSet C)
local notation "Diagrams" => StrictSimplicialDiagrams.literalSupport (EnrichedCat.of SSet C) Idx

private abbrev originalNativeRepresentableNerveEdge :
    (Δ[1] : SSet.{u+1}) ⟶ enrichedNerve (Diagrams).FullSubcategory :=
  let A := diagonalRepresentableObject (I := I) hK c.pt
  let B := originalRepresentableDiagramObject (F := F) hK
  let α : A.obj ⟶ B.obj := c.originalRepresentableTransformation
  (coherentNerveEdgeOfPoint (nativeTransformationPoint Idx Diagrams α)).val ≫
    (simplicialNerveEnrichmentULiftIso (ForgetEnrichment SSet.{u} (Diagrams).FullSubcategory)).hom

/-- Uncurrying the evaluated original edge acts by the original evaluation
functor, with the explicit opposite-index nerve comparison. -/
private theorem originalEvaluatedRepresentableEdge_uncurry :
    uncurry (SSet.yonedaEquiv.symm (c.originalEvaluatedRepresentableEdge hK).edge) =
      ((SSet.uliftFunctor.{u+1,u}).map (simplicialNerveOppositeIso I).hom ⊗ₘ c.originalNativeRepresentableNerveEdge hK) ≫
        nerveEvaluation Idx Diagrams Coefficients (fun G i ↦ G.property i) := by
  let A := diagonalRepresentableObject (I := I) hK c.pt
  let B := originalRepresentableDiagramObject (F := F) hK
  let α : A.obj ⟶ B.obj := c.originalRepresentableTransformation
  let f := (coherentNerveEdgeOfPoint (nativeTransformationPoint Idx Diagrams α)).val
  let ev := originalEvaluation (I := I) (C := C)
  have he : SSet.yonedaEquiv.symm (c.originalEvaluatedRepresentableEdge hK).edge = f ≫ ev := by
    change SSet.yonedaEquiv.symm (ev.app _ (SSet.yonedaEquiv f)) = f ≫ ev
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
  refine (congrArg (fun g ↦ uncurry g) he).trans ?_
  change uncurry ((c.originalNativeRepresentableNerveEdge hK) ≫
    curry ((SSet.uliftFunctor.{u+1,u}).map ((coherentRealizationAdjunction.homEquiv _ _ (originalOppositeRealizationMap I))) ▷ _ ≫
      nerveEvaluation Idx Diagrams Coefficients (fun G i ↦ G.property i))) = _
  rw [originalOppositeRealizationMap_adjunct, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, ← tensorHom_def']


section MixedEvaluation

universe a h

variable {J : Type u} [EnrichedCategory SSet.{u} J]
  {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{u} D]
  {X : D} {G : EnrichedFunctorCategory SSet.{u} J D}

local notation "A" => of (EnrichedOver.constant SSet J X)

set_option maxHeartbeats 450000 in
/-- In strict evaluation a transformation out of a constant diagram
has mixed Hom map given by its component at the target index. -/
private theorem evalHom_of_constant (f : A ⟶ G) (i j : J) :
    let H := (i ⟶[SSet.{u}] j)
    CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.toUnit H ≫ eHomEquiv SSet.{u} f ≫ (diagramHomIso A G).hom)
        (𝟙 H) ≫ evalHom (A).toEnrichedFunctor G.toEnrichedFunctor i j =
      CartesianMonoidalCategory.toUnit H ≫ eHomEquiv SSet.{u} (component f j) := by
  let p := eHomEquiv SSet.{u} f ≫ (diagramHomIso A G).hom
  have hp : p ≫ homApp (A).toEnrichedFunctor G.toEnrichedFunctor j =
      eHomEquiv SSet.{u} (component f j) := by
    dsimp only [p]
    rw [Category.assoc, diagramHomIso_hom_app, diagram_eHomEquiv_π]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro g
  let η := p.app d PUnit.unit
  have he := η.naturality (𝟙 d) g
  simp only [Functor.map_id_apply] at he
  have hm : ((A).toEnrichedFunctor.map i j).app d g = idAt d X := by
    change ((CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j)) ≫
      eHomEquiv SSet.{u} (𝟙 X)).app d g = _
    rw [eHomEquiv_id]
    rfl
  rw [hm] at he
  change compAt (idAt d X) (η.app j) =
    compAt (η.app i) ((G.toEnrichedFunctor.map i j).app d g) at he
  rw [idAt_comp] at he
  have hj : η.app j = (eHomEquiv SSet.{u} (component f j)).app d PUnit.unit :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hp d) PUnit.unit
  change compAt (η.app i) ((G.toEnrichedFunctor.map i j).app d g) = _
  exact he.symm.trans hj

end MixedEvaluation

section OppositeJoin

variable (J K : Type u) [SmallCategory J] [SmallCategory K]
  [SimplicialCategory J] [SimplicialCategory K]

private abbrev plainJoin (J K : Type u) [SmallCategory J] [SmallCategory K]
    [SimplicialCategory J] [SimplicialCategory K] :=
  ForgetEnrichment SSet.{u} (EnrichedJoin J K)

local notation "Joinₒ" => plainJoin J K

private abbrev oppositeRightInclusion : EnrichedFunctor SSet.{u} Kᵒᵖ (Joinₒ)ᵒᵖ :=
  NativeCoherentOpposite.opHom (C := EnrichedCat.of SSet.{u} K)
    (D := EnrichedCat.of SSet.{u} Joinₒ) (EnrichedJoin.inclRight SSet.{u} J K)

private abbrev oppositeLeftInclusion : EnrichedFunctor SSet.{u} Jᵒᵖ (Joinₒ)ᵒᵖ :=
  NativeCoherentOpposite.opHom (C := EnrichedCat.of SSet.{u} J)
    (D := EnrichedCat.of SSet.{u} Joinₒ) (EnrichedJoin.inclLeft SSet.{u} J K)

/-- Reversing the enriched join exchanges the two full blocks. Its
mixed forward hom is still the unit and its reverse hom is initial. -/
private def oppositeJoinPresentation :
    EnrichedJoinPresentation SSet.{u} (oppositeRightInclusion J K) (oppositeLeftInclusion J K) where
  objects := by
    let e : Kᵒᵖ ⊕ Jᵒᵖ ≃ (Joinₒ)ᵒᵖ :=
      { toFun := Sum.elim (oppositeRightInclusion J K).obj (oppositeLeftInclusion J K).obj
        invFun := fun x ↦ match x.unop with
          | .left y => .inr (op y)
          | .right y => .inl (op y)
        left_inv := by rintro (x | x) <;> rfl
        right_inv := by rintro ⟨x | x⟩ <;> rfl }
    exact e.bijective
  left x y := inferInstanceAs (IsIso (𝟙 (y.unop ⟶[SSet.{u}] x.unop)))
  right x y := inferInstanceAs (IsIso (𝟙 (y.unop ⟶[SSet.{u}] x.unop)))
  forward _ _ := CartesianMonoidalCategory.isTerminalTensorUnit
  backward _ _ := initialIsInitial

private def oppositeJoinChart : SimplicialNerve ((Joinₒ)ᵒᵖ) ≅
    LeanFormalizations.Quasicategories.simplicialJoin (SimplicialNerve Kᵒᵖ) (SimplicialNerve Jᵒᵖ) :=
  (simplicialNerveOppositeIso Joinₒ).symm ≪≫
    SSet.opFunctor.mapIso (LeanFormalizations.Quasicategories.simplicialNerveJoinIso J K) ≪≫
    simplicialJoinOpIso (SimplicialNerve J) (SimplicialNerve K) ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((simplicialNerveOppositeIso K).prod (simplicialNerveOppositeIso J))

private theorem oppositeJoinChart_inl :
    LeanFormalizations.Quasicategories.simplicialJoinInl (SimplicialNerve Kᵒᵖ) (SimplicialNerve Jᵒᵖ) ≫
        (oppositeJoinChart J K).inv = SimplicialNerve.map (oppositeRightInclusion J K) := by
  let e := simplicialJoinOpIso (SimplicialNerve J) (SimplicialNerve K)
  have h : LeanFormalizations.Quasicategories.simplicialJoinInl (SimplicialNerve K).op (SimplicialNerve J).op ≫ e.inv =
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr (SimplicialNerve J) (SimplicialNerve K)) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (simplicialJoinOpIso_inr _ _).symm
  simp only [oppositeJoinChart, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv,
    Category.assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _) (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _), h,
    ← Functor.map_comp_assoc, LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inr,
    StrictEnrichedCone.oppositeNerve_naturality, Iso.inv_hom_id_assoc]
  rfl

private theorem oppositeJoinChart_inr :
    LeanFormalizations.Quasicategories.simplicialJoinInr (SimplicialNerve Kᵒᵖ) (SimplicialNerve Jᵒᵖ) ≫
        (oppositeJoinChart J K).inv = SimplicialNerve.map (oppositeLeftInclusion J K) := by
  let e := simplicialJoinOpIso (SimplicialNerve J) (SimplicialNerve K)
  have h : LeanFormalizations.Quasicategories.simplicialJoinInr (SimplicialNerve K).op (SimplicialNerve J).op ≫ e.inv =
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (SimplicialNerve J) (SimplicialNerve K)) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (simplicialJoinOpIso_inl _ _).symm
  simp only [oppositeJoinChart, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv,
    Category.assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _) (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _), h,
    ← Functor.map_comp_assoc, LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inl,
    StrictEnrichedCone.oppositeNerve_naturality, Iso.inv_hom_id_assoc]
  rfl

private theorem oppositeJoinChart_isPresenting :
    (LeanFormalizations.Quasicategories.existsUnique_simplicialNerveJoinIso
        (oppositeJoinPresentation J K)).choose = oppositeJoinChart J K := by
  exact ((LeanFormalizations.Quasicategories.existsUnique_simplicialNerveJoinIso
    (oppositeJoinPresentation J K)).choose_spec.2 _
    ⟨oppositeJoinChart_inl J K, oppositeJoinChart_inr J K⟩).symm

end OppositeJoin

private theorem simplicialJoinOpIso_inv_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (simplicialJoinOpIso X Y).inv ≫ SSet.opFunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g)) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) ≫ (simplicialJoinOpIso X' Y').inv := by
  apply (cancel_mono (simplicialJoinOpIso X' Y').hom).1
  rw [Category.assoc, simplicialJoinOpIso_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

private abbrev oppositeApexNerve :
    (Δ[0] : SSet.{u}) ⟶ SimplicialNerve (StrictEnrichedCocone.ApexPoint.{u,u}ᵒᵖ) :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (StrictEnrichedCocone.nerveApexIso.{u,u}.hom) ≫
    (simplicialNerveOppositeIso (StrictEnrichedCocone.ApexPoint.{u,u})).hom

/-- The opposite of the supplied strict thin cone is computed by the
opposite of its original enriched extension on the exchanged join blocks. -/
private theorem originalOppositeCocone_enriched :
    oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (oppositeApexNerve.{u} ×ₘ (simplicialNerveOppositeIso I).hom) ≫
      (oppositeJoinChart I (StrictEnrichedCocone.ApexPoint.{u,u})).inv ≫
      SimplicialNerve.map (C := (plainJoin I (StrictEnrichedCocone.ApexPoint.{u,u}))ᵒᵖ)
        (D := Cᵒᵖ) (NativeCoherentOpposite.opHom
        (C := EnrichedCat.of SSet.{u} (plainJoin I (StrictEnrichedCocone.ApexPoint.{u,u})))
        (D := EnrichedCat.of SSet.{u} C) (c.extension (StrictEnrichedCocone.ApexPoint.{u,u}))) := by
  let A := StrictEnrichedCocone.ApexPoint.{u,u}
  let N := SimplicialNerve I
  let h := StrictEnrichedCocone.nerveApexIso.{u,u}.hom
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let ext : EnrichedFunctor SSet.{u} (plainJoin I A) C := c.extension A
  have hr : oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom =
      J.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 N.op) ≫
        (simplicialJoinOpIso N (Δ[0] : SSet.{u})).inv ≫
        SSet.opFunctor.map (J.map (𝟙 N ×ₘ h)) ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialNerveJoinIso I A).inv ≫
        SSet.opFunctor.map (SimplicialNerve.map ext) ≫ (simplicialNerveOppositeIso C).hom := by
    simp only [oppositeCoconeDiagram, oppositeUnderJoinSimplexIso, StrictEnrichedCocone.nerve,
      Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Functor.map_comp, Category.assoc]
    rfl
  rw [hr, reassoc_of% (simplicialJoinOpIso_inv_naturality (𝟙 N) h),
    StrictEnrichedCone.oppositeNerve_naturality ext]
  simp only [oppositeJoinChart, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.prod_inv,
    Category.assoc]
  have e₁ : J.map (oppositeApexNerve.{u} ×ₘ (simplicialNerveOppositeIso I).hom) ≫
      J.map ((simplicialNerveOppositeIso A).inv ×ₘ (simplicialNerveOppositeIso I).inv) =
      J.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 N.op) ≫ J.map (SSet.opFunctor.map h ×ₘ 𝟙 N.op) := by
    rw [← J.map_comp, ← J.map_comp, prod_comp, prod_comp]
    simp [oppositeApexNerve, h, N, Category.assoc]
  rw [reassoc_of% e₁]
  rw [SSet.opFunctor.map_id]
  rfl

section CollageCollapse

variable {J A E : Type u} [EnrichedCategory SSet.{u} J] [EnrichedCategory SSet.{u} A]
  [Category.{u} E] [EnrichedOrdinaryCategory SSet.{u} E]
  {i : EnrichedFunctor SSet.{u} A E} {j : EnrichedFunctor SSet.{u} J E}
  (p : EnrichedJoinPresentation SSet.{u} i j) (a : A)

private def collageCollapseObject (x : SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} J)) : E :=
  match x with
  | Sum.inl _ => i.obj a
  | Sum.inr y => j.obj y

/-- The enriched cylinder collapses its source copy to the specified
point and retains its target copy. The mixed hom lands in the terminal
mixed hom of the specified join presentation. -/
private def collageCollapse :
    EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} J)) E where
  obj := collageCollapseObject (J := J) (i := i) (j := j) a
  map
    | .inl x, .inl y => (LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u} J (i.obj a)).map x y
    | .inl _, .inr y => (p.forward a y).from _
    | .inr _, .inl _ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | .inr x, .inr y => j.map x y
  map_id := by
    rintro (x | x)
    · exact (LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u} J (i.obj a)).map_id x
    · exact j.map_id x
  map_comp := by
    rintro (x | x) (y | y) (z | z)
    · exact (LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u} J (i.obj a)).map_comp x y z
    · exact (p.forward a z).hom_ext _ _
    · exact (IsInitial.ofStrict (CartesianMonoidalCategory.snd _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (p.forward a z).hom_ext _ _
    · exact (IsInitial.ofStrict (CartesianMonoidalCategory.fst _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (CartesianMonoidalCategory.fst _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (CartesianMonoidalCategory.snd _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact j.map_comp x y z

end CollageCollapse

section ColoredCylinders

local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "left" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "right" => LeanFormalizations.Quasicategories.simplicialJoinInr

private theorem sameColoredJoinSimplex_ext {X Y : SSet.{u}} {n : ℕ}
    (σ τ : Δ[n] ⟶ join X Y) (h : σ ≫ simplicialJoinColor X Y = τ ≫ simplicialJoinColor X Y)
    (faces : ∀ {m : ℕ} (f : Δ[m] ⟶ Δ[n]) (k : Fin 2),
      f ≫ σ ≫ simplicialJoinColor X Y = SSet.const (stdSimplex.obj₀Equiv.symm k) → f ≫ σ = f ≫ τ) :
    σ = τ := by
  revert faces
  refine sameColor_induction (fun n σ τ ↦
    (∀ {m : ℕ} (f : Δ[m] ⟶ Δ[n]) (k : Fin 2),
      f ≫ σ ≫ simplicialJoinColor X Y = SSet.const (stdSimplex.obj₀Equiv.symm k) →
        f ≫ σ = f ≫ τ) → σ = τ) ?_ ?_ ?_ σ τ h
  · intro m x x' hf
    have hc : (𝟙 (Δ[m] : SSet.{u})) ≫ (x ≫ left X Y) ≫ simplicialJoinColor X Y =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Category.id_comp, Category.assoc, simplicialJoinInl_color, stdSimplex.δ_one_eq_const,
        SSet.comp_const, SSet.comp_const]
    simpa only [Category.id_comp] using hf (𝟙 _) 0 hc
  · intro m y y' hf
    have hc : (𝟙 (Δ[m] : SSet.{u})) ≫ (y ≫ right X Y) ≫ simplicialJoinColor X Y =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [Category.id_comp, Category.assoc, simplicialJoinInr_color, stdSimplex.δ_zero_eq_const,
        SSet.comp_const, SSet.comp_const]
    simpa only [Category.id_comp] using hf (𝟙 _) 1 hc
  · intro p q x x' y y' hf
    let inl := stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌)
    let inr := stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌)
    have hl : inl ≫ splice x y ≫ simplicialJoinColor X Y =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← Category.assoc, splice_left, Category.assoc, simplicialJoinInl_color,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
    have hr : inr ≫ splice x y ≫ simplicialJoinColor X Y =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← Category.assoc, splice_right, Category.assoc, simplicialJoinInr_color,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
    have hl' := hf inl 0 hl
    have hr' := hf inr 1 hr
    rw [splice_left, splice_left] at hl'
    rw [splice_right, splice_right] at hr'
    let : Mono (left X Y) := mono_inl X Y
    let : Mono (right X Y) := mono_inr X Y
    rw [(cancel_mono (left X Y)).1 hl', (cancel_mono (right X Y)).1 hr']

/-- A map from a simplicial cylinder to a join is determined by its two
literal endpoints when it preserves the interval coordinate. -/
private theorem coloredCylinders_ext {K X Y : SSet.{u}}
    {f g : K ⊗ (Δ[1] : SSet.{u}) ⟶ join X Y}
    (hf : f ≫ simplicialJoinColor X Y = CartesianMonoidalCategory.snd K Δ[1])
    (hg : g ≫ simplicialJoinColor X Y = CartesianMonoidalCategory.snd K Δ[1])
    (h₀ : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g) (h₁ : SSet.ι₁ ≫ f = SSet.ι₁ ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let s : Δ[n] ⟶ K ⊗ (Δ[1] : SSet.{u}) := SSet.yonedaEquiv.symm x
  have e : s ≫ f = s ≫ g := by
    apply sameColoredJoinSimplex_ext
    · rw [Category.assoc, Category.assoc, hf, hg]
    · intro m v k hv
      rw [Category.assoc s, hf, ← Category.assoc] at hv
      let t := v ≫ s
      fin_cases k
      · have he : t = (t ≫ CartesianMonoidalCategory.fst _ _) ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, SSet.ι₀_fst, Category.comp_id]
          · simp only [Category.assoc ((t ≫ CartesianMonoidalCategory.fst _ _)),
              SSet.ι₀_snd, SSet.comp_const]
            exact hv
        calc t ≫ f = ((t ≫ CartesianMonoidalCategory.fst _ _) ≫ SSet.ι₀) ≫ f :=
              congrArg (fun q ↦ q ≫ f) he
          _ = ((t ≫ CartesianMonoidalCategory.fst _ _) ≫ SSet.ι₀) ≫ g := by
            simp only [Category.assoc (t ≫ CartesianMonoidalCategory.fst _ _), h₀]
          _ = t ≫ g := (congrArg (fun q ↦ q ≫ g) he).symm
      · have he : t = (t ≫ CartesianMonoidalCategory.fst _ _) ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, SSet.ι₁_fst, Category.comp_id]
          · simp only [Category.assoc ((t ≫ CartesianMonoidalCategory.fst _ _)),
              SSet.ι₁_snd, SSet.comp_const]
            exact hv
        calc t ≫ f = ((t ≫ CartesianMonoidalCategory.fst _ _) ≫ SSet.ι₁) ≫ f :=
              congrArg (fun q ↦ q ≫ f) he
          _ = ((t ≫ CartesianMonoidalCategory.fst _ _) ≫ SSet.ι₁) ≫ g := by
            simp only [Category.assoc (t ≫ CartesianMonoidalCategory.fst _ _), h₁]
          _ = t ≫ g := (congrArg (fun q ↦ q ≫ g) he).symm
  have h := congrArg SSet.yonedaEquiv e
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h
  simpa only [s, Equiv.apply_symm_apply] using h

private theorem cylinderColor_eq_of_endpoints {K : SSet.{u}} {f g : K ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    (h₀ : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g) (h₁ : SSet.ι₁ ≫ f = SSet.ι₁ ≫ g) : f = g := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases k
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x

end ColoredCylinders

section CollageJoinComparison

open LeanFormalizations.Quasicategories.EnrichedOver (constant constant_comp)
open CartesianMonoidalCategory (fst snd lift)

variable {J A E : Type u} [SmallCategory J] [SmallCategory A] [SmallCategory E]
  [SimplicialCategory J] [SimplicialCategory A] [SimplicialCategory E]
  {i : EnrichedFunctor SSet.{u} A E} {j : EnrichedFunctor SSet.{u} J E}
  (p : EnrichedJoinPresentation SSet.{u} i j) (a : A)

local notation "NJ" => SimplicialNerve J
local notation "NA" => SimplicialNerve A
local notation "NE" => SimplicialNerve E
private abbrev bundledSimplicial (B : Type u) [SmallCategory B] [SimplicialCategory B] :
    SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} B

local notation "Jₑ" => bundledSimplicial J
local notation "Coll" => simplicialCollage (𝟙 Jₑ)
local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "left" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "right" => LeanFormalizations.Quasicategories.simplicialJoinInr

private abbrev bundledCollapse : Coll ⟶ bundledSimplicial E :=
  (show EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} J)) E from
    collageCollapse p a)

private abbrev bundledCollageSource (B : Type u) [SmallCategory B] [SimplicialCategory B] :
    bundledSimplicial B ⟶ simplicialCollage (𝟙 (bundledSimplicial B)) :=
  SimplicialEnrichedCollage.sourceInclusion (𝟙 (bundledSimplicial B))

private abbrev bundledCollageTarget (B : Type u) [SmallCategory B] [SimplicialCategory B] :
    bundledSimplicial B ⟶ simplicialCollage (𝟙 (bundledSimplicial B)) :=
  SimplicialEnrichedCollage.targetInclusion (𝟙 (bundledSimplicial B))

private def collageCollapseCylinder (e : NE ≅ join NA NJ) :
    NJ ⊗ Δ[1] ⟶ join NA NJ :=
  (coherentIdentityCollageIso Jₑ).inv ≫ (simplicialNerveFunctor.{u}).map (bundledCollapse p a) ≫ e.hom

private theorem collageCollapseCylinder_source (e : NE ≅ join NA NJ)
    (he : left NA NJ ≫ e.inv = SimplicialNerve.map i) :
    SSet.ι₀ ≫ collageCollapseCylinder p a e = SimplicialNerve.map (constant SSet.{u} J a) ≫ left NA NJ := by
  let k : Jₑ ⟶ bundledSimplicial A :=
    (show EnrichedFunctor SSet.{u} J A from constant SSet.{u} J a)
  let i' : bundledSimplicial A ⟶ bundledSimplicial E := i
  have hi : SSet.ι₀ ≫ (coherentIdentityCollageIso Jₑ).inv =
      (simplicialNerveFunctor.{u}).map (bundledCollageSource J) := by
    have h := coherentSourceInclusion_comp_product Jₑ
    change (simplicialNerveFunctor.{u}).map (bundledCollageSource J) ≫ _ = SSet.ι₀ at h
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hc : bundledCollageSource J ≫ bundledCollapse p a = k ≫ i' := by
    change (bundledCollageSource J).comp SSet.{u} (collageCollapse p a) =
      (constant SSet.{u} J a).comp SSet.{u} i
    rw [constant_comp]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id _).trans (Category.id_comp _)
  rw [collageCollapseCylinder, ← Category.assoc SSet.ι₀, hi]
  change (simplicialNerveFunctor.{u}).map (bundledCollageSource J) ≫
      (simplicialNerveFunctor.{u}).map (bundledCollapse p a) ≫ e.hom =
    (simplicialNerveFunctor.{u}).map k ≫ left NA NJ
  rw [← (simplicialNerveFunctor.{u}).map_comp_assoc, hc, (simplicialNerveFunctor.{u}).map_comp, Category.assoc]
  change SimplicialNerve.map (constant SSet.{u} J a) ≫ SimplicialNerve.map i ≫ e.hom = _
  rw [← he, Category.assoc (left NA NJ), Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem collageCollapseCylinder_target (e : NE ≅ join NA NJ)
    (he : right NA NJ ≫ e.inv = SimplicialNerve.map j) :
    SSet.ι₁ ≫ collageCollapseCylinder p a e = right NA NJ := by
  let j' : Jₑ ⟶ bundledSimplicial E := j
  have hi : SSet.ι₁ ≫ (coherentIdentityCollageIso Jₑ).inv =
      (simplicialNerveFunctor.{u}).map (bundledCollageTarget J) := by
    have h := coherentTargetInclusion_comp_product Jₑ
    change (simplicialNerveFunctor.{u}).map (bundledCollageTarget J) ≫ _ = SSet.ι₁ at h
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hc : bundledCollageTarget J ≫ bundledCollapse p a = j' := by
    change (bundledCollageTarget J).comp SSet.{u} (collageCollapse p a) = j
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id _).trans (Category.id_comp _)
  rw [collageCollapseCylinder, ← Category.assoc SSet.ι₁, hi]
  change (simplicialNerveFunctor.{u}).map (bundledCollageTarget J) ≫
      (simplicialNerveFunctor.{u}).map (bundledCollapse p a) ≫ e.hom = right NA NJ
  rw [← (simplicialNerveFunctor.{u}).map_comp_assoc, hc]
  change SimplicialNerve.map j ≫ e.hom = _
  rw [← he, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Under the presented join chart, the strict collage collapse is the
fat-cylinder comparison on the given two blocks. This fixes the complete
cylinder, including every simplex that crosses the cut. -/
private theorem collageCollapseCylinder_eq (e : NE ≅ join NA NJ)
    (he₀ : left NA NJ ≫ e.inv = SimplicialNerve.map i)
    (he₁ : right NA NJ ≫ e.inv = SimplicialNerve.map j) :
    collageCollapseCylinder p a e =
      lift (lift (fst NJ Δ[1] ≫ SimplicialNerve.map (constant SSet.{u} J a)) (fst NJ Δ[1]))
        (snd NJ Δ[1]) ≫ fatJoinCylinderComparison NA NJ := by
  let q : NJ ⟶ NA := SimplicialNerve.map (constant SSet.{u} J a)
  let b : NJ ⊗ (Δ[1] : SSet.{u}) ⟶ (NA ⊗ NJ) ⊗ Δ[1] :=
    lift (lift (fst NJ Δ[1] ≫ q) (fst NJ Δ[1])) (snd NJ Δ[1])
  have hb₀ : SSet.ι₀ ≫ b = lift q (𝟙 NJ) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [b, Category.assoc, CartesianMonoidalCategory.comp_lift]
    · simp [b, Category.assoc]
  have hb₁ : SSet.ι₁ ≫ b = lift q (𝟙 NJ) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [b, Category.assoc, CartesianMonoidalCategory.comp_lift]
    · simp [b, Category.assoc]
  have h₀ : SSet.ι₀ ≫ b ≫ fatJoinCylinderComparison NA NJ = q ≫ left NA NJ := by
    rw [← Category.assoc, hb₀, Category.assoc, ι₀_fatJoinCylinderComparison,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst]
    rfl
  have h₁ : SSet.ι₁ ≫ b ≫ fatJoinCylinderComparison NA NJ = right NA NJ := by
    rw [← Category.assoc, hb₁, Category.assoc, ι₁_fatJoinCylinderComparison,
      ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
    rfl
  change collageCollapseCylinder p a e = b ≫ fatJoinCylinderComparison NA NJ
  apply coloredCylinders_ext
  · apply cylinderColor_eq_of_endpoints
    · rw [← Category.assoc, collageCollapseCylinder_source p a e he₀, Category.assoc,
        simplicialJoinInl_color, stdSimplex.δ_one_eq_const, SSet.comp_const,
        SSet.comp_const, SSet.ι₀_snd]
    · rw [← Category.assoc, collageCollapseCylinder_target p a e he₁,
        simplicialJoinInr_color, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.ι₁_snd]
  · have hp : fatJoinCylinderComparison NA NJ ≫ simplicialJoinColor NA NJ = snd _ _ := by
      rw [simplicialJoinColor_eq]
      exact fatJoinCylinderComparison_comp_projection NA NJ
    rw [Category.assoc, hp]
    exact CartesianMonoidalCategory.lift_snd _ _
  · exact (collageCollapseCylinder_source p a e he₀).trans h₀.symm
  · exact (collageCollapseCylinder_target p a e he₁).trans h₁.symm

end CollageJoinComparison

section LiftCylinder

universe v

open CartesianMonoidalCategory (fst snd lift)

local notation "left" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "right" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
private abbrev cylinderLiftFunctor : SSet.{u} ⥤ SSet.{u+1} := SSet.uliftFunctor.{u+1,u}

local notation "L" => cylinderLiftFunctor

private abbrev pointJoinCylinder (K : SSet.{v}) :
    K ⊗ (Δ[1] : SSet.{v}) ⟶ join Δ[0] K :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst K Δ[1])) (snd K Δ[1]) ≫
    fatJoinCylinderComparison (Δ[0] : SSet.{v}) K

private theorem pointJoinCylinder_source (K : SSet.{v}) :
    SSet.ι₀ ≫ pointJoinCylinder K =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ left Δ[0] K := by
  let b : K ⊗ (Δ[1] : SSet.{v}) ⟶ ((Δ[0] : SSet.{v}) ⊗ K) ⊗ (Δ[1] : SSet.{v}) :=
    lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst K Δ[1])) (snd K Δ[1])
  have h : SSet.ι₀ ≫ b = lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, SSet.ι₀_fst,
        Category.comp_id, CartesianMonoidalCategory.comp_lift, SSet.ι₀_fst]
      exact congrArg (fun q ↦ lift q (𝟙 K)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [b]
  change SSet.ι₀ ≫ b ≫ fatJoinCylinderComparison Δ[0] K = _
  rw [← Category.assoc, h, Category.assoc, ι₀_fatJoinCylinderComparison,
    ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  rfl

private theorem pointJoinCylinder_target (K : SSet.{v}) :
    SSet.ι₁ ≫ pointJoinCylinder K = right Δ[0] K := by
  let b : K ⊗ (Δ[1] : SSet.{v}) ⟶ ((Δ[0] : SSet.{v}) ⊗ K) ⊗ (Δ[1] : SSet.{v}) :=
    lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst K Δ[1])) (snd K Δ[1])
  have h : SSet.ι₁ ≫ b = lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, SSet.ι₁_fst,
        Category.comp_id, CartesianMonoidalCategory.comp_lift, SSet.ι₁_fst]
      exact congrArg (fun q ↦ lift q (𝟙 K)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [b]
  change SSet.ι₁ ≫ b ≫ fatJoinCylinderComparison Δ[0] K = _
  rw [← Category.assoc, h, Category.assoc, ι₁_fatJoinCylinderComparison,
    ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  rfl

private theorem pointJoinCylinder_color (K : SSet.{v}) :
    pointJoinCylinder K ≫ simplicialJoinColor (Δ[0] : SSet.{v}) K = snd K Δ[1] := by
  let A : SSet.{v} := Δ[0]
  have e : fatJoinCylinderComparison A K ≫ simplicialJoinColor A K = snd _ _ := by
    rw [simplicialJoinColor_eq]
    exact fatJoinCylinderComparison_comp_projection A K
  rw [pointJoinCylinder, Category.assoc, e, CartesianMonoidalCategory.lift_snd]

private def liftCylinder (K : SSet.{u}) :
    L.obj K ⊗ (Δ[1] : SSet.{u+1}) ⟶ L.obj (K ⊗ (Δ[1] : SSet.{u})) :=
  (𝟙 _ ⊗ₘ (uliftStdIso.{u,u+1} ⦋1⦌).inv) ≫ Functor.LaxMonoidal.μ L _ _

private theorem liftCylinder_source (K : SSet.{u}) :
    SSet.ι₀ ≫ liftCylinder K = L.map (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) := by
  let e := uliftStdIso.{u,u+1} ⦋1⦌
  apply (cancel_mono (Functor.OplaxMonoidal.δ L K Δ[1])).1
  change ((SSet.ι₀ ≫ (𝟙 _ ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ L _ _) ≫ _) = _
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← Functor.map_comp]
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, SSet.ι₀_snd_assoc,
      Functor.OplaxMonoidal.δ_snd, ← Functor.map_comp, SSet.ι₀_snd]
    rfl

private theorem liftCylinder_target (K : SSet.{u}) :
    SSet.ι₁ ≫ liftCylinder K = L.map (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) := by
  let e := uliftStdIso.{u,u+1} ⦋1⦌
  apply (cancel_mono (Functor.OplaxMonoidal.δ L K Δ[1])).1
  change ((SSet.ι₁ ≫ (𝟙 _ ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ L _ _) ≫ _) = _
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← Functor.map_comp]
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, SSet.ι₁_snd_assoc,
      Functor.OplaxMonoidal.δ_snd, ← Functor.map_comp, SSet.ι₁_snd]
    rfl

/-- The universe change preserves the actual left-cone cylinder, including
the comparison on mixed simplices. -/
private theorem liftCylinder_pointJoinCylinder (K : SSet.{u}) :
    liftCylinder K ≫ L.map (pointJoinCylinder K) ≫ (uliftStdJoinIso.{u,u+1} ⦋0⦌ K).hom =
      pointJoinCylinder (L.obj K) := by
  let f := liftCylinder K ≫ L.map (pointJoinCylinder K) ≫ (uliftStdJoinIso.{u,u+1} ⦋0⦌ K).hom
  have h₀ : SSet.ι₀ ≫ f = SSet.ι₀ ≫ pointJoinCylinder (L.obj K) := by
    dsimp only [f]
    rw [← Category.assoc SSet.ι₀, liftCylinder_source, ← Functor.map_comp_assoc, pointJoinCylinder_source,
      Functor.map_comp, Category.assoc, uliftStdJoinIso_inl, ← Category.assoc, pointJoinCylinder_source]
    exact congrArg (fun k ↦ k ≫ left Δ[0] (L.obj K)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₁ : SSet.ι₁ ≫ f = SSet.ι₁ ≫ pointJoinCylinder (L.obj K) := by
    dsimp only [f]
    rw [← Category.assoc SSet.ι₁, liftCylinder_target, ← Functor.map_comp_assoc, pointJoinCylinder_target,
      uliftStdJoinIso_inr, pointJoinCylinder_target]
  change f = _
  have hg := pointJoinCylinder_color (L.obj K)
  refine coloredCylinders_ext ?_ hg h₀ h₁
  rw [← hg]
  apply cylinderColor_eq_of_endpoints
  · simpa only [Category.assoc] using
      congrArg (fun k ↦ k ≫ simplicialJoinColor Δ[0] (L.obj K)) h₀
  · simpa only [Category.assoc] using
      congrArg (fun k ↦ k ≫ simplicialJoinColor Δ[0] (L.obj K)) h₁

end LiftCylinder

/-- In every mixed hom degree the actual representable transformation
evaluates to its specified Yoneda leg at the target index. -/
private theorem originalMixedEvaluation (i j : Iᵒᵖ) :
    let A := originalRepresentableDiagonal (I := I) c.pt
    let G := originalOppositeRepresentableDiagram F
    let H := (i ⟶[SSet.{u}] j)
    let p : 𝟙_ SSet.{u} ⟶ hom A.toEnrichedFunctor G.toEnrichedFunctor :=
      StrictSimplicialDiagrams.homEquiv A G c.originalRepresentableTransformation
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit H ≫ p) (𝟙 H) ≫
      evalHom A.toEnrichedFunctor G.toEnrichedFunctor i j =
      CartesianMonoidalCategory.toUnit H ≫ c.originalRepresentableLegPoint j := by
  dsimp only
  let D := StrictEnrichedCocone.Presheaves (NativeCoherentOpposite.O (EnrichedCat.of SSet C))
  have h := evalHom_of_constant (J := Iᵒᵖ) (D := D) (X := originalRepresentable c.pt)
    c.originalRepresentableTransformation i j
  refine (Eq.trans ?_ (congrArg (fun g ↦ CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ g)
    (c.originalRepresentableTransformation_component j)))
  simp only [ordinaryHomEquiv_diagramHomIso] at h
  exact h

end

end HigherToposTheory.StrictEnrichedCocone
