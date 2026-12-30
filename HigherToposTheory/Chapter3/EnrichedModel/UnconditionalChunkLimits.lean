module

public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedChunkLimits
public import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence
public import HigherToposTheory.Chapter1.EnrichedRightKanCanonical

/-!
# HTT Corollary A.3.6.18 without cofibrancy of the index diagram

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 9,
2017, printed p. 905; [Hub #3707](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3707).
Builds additively on PR `#2161` (`LocalizedChunkLimits.lean`), which established the small
`κ`-filtered chunk-colimit conclusion under the extra hypothesis that every `C_a` is cofibrant.

This file removes the hypothesis that every `C_a` is cofibrant:

1. Given a projectively cofibrant replacement `f : C' ⟶ C` (`exists_cofibrantReplacement_indexDiagram`),
   restriction along `f.app a : C'_a ⟶ C_a` induces a natural comparison map
   `chunkRestrictionLocalization : U_f^{C_a}[W_a⁻¹] ⟶ U_f^{C'_a}[W'_a⁻¹]` for every small full
   subcategory `U ⊆ 𝒜` (`chunkLocalizationComparison`).
2. Using HTT Proposition A.3.3.8 (`RestrictionQuillenEquivalence.extensionLeft_weakEquivalenceCriterion`),
   the enriched adjunction isomorphism `(L_a X ⟶[S] Y) ≅ (X ⟶[S] R_a Y)` for left Kan extension
   and restriction (`restrictionAdjunctionHom_isIso`), and HTT Lemma A.3.6.17
   (`IsExcellentModelCategory.weakEquivalence_bifibrantChunk_toFibrantLocalization`),
   `chunkRestrictionLocalization` is a weak equivalence in `Cat_S` whenever `U` is a `C_a`-chunk,
   a `C'_a`-chunk, and closed under derived left Kan extension along `f.app a`
   (`weakEquivalence_chunkRestrictionLocalization`).
3. Closing small full subcategories simultaneously under the chunk operations for `𝒜`, `𝒜^{C_a}`,
   `𝒜^{C'_a}` and fibrant replacements of left Kan extensions along `f.app a` (`exists_small_closure`)
   yields a cofinal `κ`-filtered subposet `KanClosedChunk` of `IndexChunk 𝒜 C` exhausting `𝒜`
   (`isCardinalFiltered_kanClosedChunk`, `KanClosedChunk.exists_le`).
4. On every `U ∈ KanClosedChunk`, `chunkLocalizationDiagram hAe U.1 i C hP` is componentwise weakly
   equivalent to `chunkLocalizationDiagram hAe U.1 i C' hP'`, hence is a homotopy limit diagram by
   HTT Proposition A.3.6.16 (`isHomotopyLimit_topCone_iff`). Passing to small `κ`-filtered colimits
   gives `IsExcellentModelCategory.localizedChunkLimits_unconditional`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Cardinal

universe w u a

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

open EnrichedChunk DiagramCurrying
open scoped EnrichedChunk

/-! ### Precomposition weak equivalences and enriched restriction adjunction -/

section EnrichedAdjunction

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S]

omit [SymmetricCategory S] in
/-- In an `S`-enriched model category, precomposition with a trivial cofibration into a fibrant
object is a trivial fibration in `S`. -/
theorem trivialFibration_eHomWhiskerRight {M : Type*} [Category.{w} M]
    [EnrichedOrdinaryCategory S M] [ModelCategory M] (hM : IsEnrichedModelCategory S M)
    {X X' Y : M} [IsFibrant Y] (j : X ⟶ X') (hj : trivialCofibrations M j) :
    trivialFibrations S (eHomWhiskerRight S j Y) := by
  obtain ⟨T⟩ := hM.tensored
  obtain ⟨R⟩ := hM.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hM.tensor T)
  rw [← cofibrations_rlp]
  intro K L k hk
  refine ⟨fun {a b} sq ↦ ?_⟩
  let P := Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor j k
  have hP := hT j k P hj.1 hk
  have hPtc : trivialCofibrations M P.ι := ⟨hP.1, hP.2 (Or.inl hj.2)⟩
  let a' : T.tensor X' K ⟶ Y := (T.homEquiv X' K Y).symm a
  let b' : T.tensor X L ⟶ Y := (T.homEquiv X L Y).symm b
  have hcomm : T.coefficientMap j K ≫ a' = (T.tensorParameter X).map k ≫ b' := by
    apply (T.homEquiv X K Y).injective
    rw [T.homEquiv_coefficientMap_comp, Equiv.apply_symm_apply]
    have h₁ : T.homEquiv X K Y ((T.tensorParameter X).map k ≫ b') = k ≫ b := by
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc,
        ← T.homEquiv_apply, Equiv.apply_symm_apply]
    exact sq.w.trans h₁.symm
  let desc : P.pt ⟶ Y := P.isPushout.desc a' b' hcomm
  have hlift : HasLiftingProperty P.ι (terminal.from Y) :=
    hasLiftingProperty_of_wfs (W₁ := trivialCofibrations M) (W₂ := fibrations M)
      P.ι (terminal.from Y) hPtc ((fibration_iff _).1 inferInstance)
  let sq' : CommSq desc P.ι (terminal.from Y) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let l' : T.tensor X' L ⟶ Y := (hlift.sq_hasLift sq').exists_lift.some.l
  have hl' : P.ι ≫ l' = desc := (hlift.sq_hasLift sq').exists_lift.some.fac_left
  refine ⟨⟨{
    l := T.homEquiv X' L Y l'
    fac_left := by
      have h1 : (T.tensorParameter X').map k ≫ l' = a' := by
        erw [← P.inl_ι, Category.assoc, hl', P.isPushout.inl_desc]
      have h2 : T.homEquiv X' K Y ((T.tensorParameter X').map k ≫ l') =
          k ≫ T.homEquiv X' L Y l' := by
        rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc,
          ← T.homEquiv_apply]
      rw [← h2, h1, Equiv.apply_symm_apply]
    fac_right := by
      have h1 : T.coefficientMap j L ≫ l' = b' := by
        have hP' : P.inr ≫ P.ι = T.coefficientMap j L := P.inr_ι
        rw [← hP', Category.assoc, hl', P.isPushout.inr_desc]
      rw [← T.homEquiv_coefficientMap_comp, h1, Equiv.apply_symm_apply] }⟩⟩

omit [SymmetricCategory S] in
/-- In an `S`-enriched model category, precomposition with a weak equivalence between cofibrant
objects into a fibrant object is a weak equivalence in `S`. -/
theorem weakEquivalence_eHomWhiskerRight {M : Type*} [Category.{w} M]
    [EnrichedOrdinaryCategory S M] [ModelCategory M] (hM : IsEnrichedModelCategory S M)
    {X X' Y : M} [IsCofibrant X] [IsCofibrant X'] [IsFibrant Y]
    (f : X ⟶ X') [WeakEquivalence f] :
    WeakEquivalence (eHomWhiskerRight S f Y) := by
  let d : CofibrantBrownFactorization f := Classical.arbitrary _
  have hi : WeakEquivalence (eHomWhiskerRight S d.i Y) :=
    (weakEquivalence_iff _).2 (trivialFibration_eHomWhiskerRight hM d.i
      ⟨d.hi, (weakEquivalence_iff _).1 inferInstance⟩).2
  have hs : WeakEquivalence (eHomWhiskerRight S d.s Y) :=
    (weakEquivalence_iff _).2 (trivialFibration_eHomWhiskerRight hM d.s
      ⟨(cofibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩).2
  have hsp : eHomWhiskerRight S d.p Y ≫ eHomWhiskerRight S d.s Y = 𝟙 _ := by
    rw [← eHomWhiskerRight_comp, d.s_p, eHomWhiskerRight_id]
  have hp : WeakEquivalence (eHomWhiskerRight S d.p Y) :=
    weakEquivalence_of_postcomp_of_fac hsp
  have hfac : eHomWhiskerRight S f Y = eHomWhiskerRight S d.p Y ≫ eHomWhiskerRight S d.i Y := by
    rw [← eHomWhiskerRight_comp, d.fac]
  rw [hfac]
  infer_instance

variable [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  {B D : EnrichedCat.{w, u, w} S}

omit [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S]
  [HasLimitsOfSize.{w, w} S] [ModelCategory 𝒜] in
/-- The cotensor of a restricted diagram is the restriction of the cotensor diagram. -/
theorem restriction_pointwiseCotensor (R : EnrichedCotensors S 𝒜) (p : B ⟶ D)
    (Y : EnrichedFunctorCategory S D 𝒜) (K : S) :
    (restriction 𝒜 p).obj (pointwiseCotensor R Y K) =
      pointwiseCotensor R ((restriction 𝒜 p).obj Y) K := by
  apply congrArg EnrichedFunctorCategory.of
  refine EnrichedFunctor.ext S (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  change p.map x y ≫ cotensorHomMap R K (Y.toEnrichedFunctor.map (p.obj x) (p.obj y)) =
    cotensorHomMap R K (p.map x y ≫ Y.toEnrichedFunctor.map (p.obj x) (p.obj y))
  have hR := R.represents (Y.toEnrichedFunctor.obj (p.obj y))
    (R.cotensor (Y.toEnrichedFunctor.obj (p.obj x)) K) K (x ⟶[S] y)
  apply hR.1
  change ((p.map x y ≫ cotensorHomMap R K (Y.toEnrichedFunctor.map (p.obj x) (p.obj y))) ⊗ₘ
      R.counit _ K) ≫ eComp S _ _ _ =
    (cotensorHomMap R K (p.map x y ≫ Y.toEnrichedFunctor.map (p.obj x) (p.obj y)) ⊗ₘ
      R.counit _ K) ≫ eComp S _ _ _
  have h1 := pointwiseCotensor_map_transpose R Y K (p.obj x) (p.obj y)
  have h2 := pointwiseCotensor_map_transpose R ((restriction 𝒜 p).obj Y) K x y
  apply (cancel_epi (β_ K (x ⟶[S] y)).hom).1
  refine Eq.trans ?_ h2.symm
  change (β_ K (x ⟶[S] y)).hom ≫
      ((p.map x y ≫ (pointwiseCotensor R Y K).toEnrichedFunctor.map (p.obj x) (p.obj y)) ⊗ₘ
        R.counit _ K) ≫ eComp S _ _ _ =
    (R.counit _ K ⊗ₘ (p.map x y ≫ Y.toEnrichedFunctor.map (p.obj x) (p.obj y))) ≫ eComp S _ _ _
  have hsplit : (p.map x y ≫ (pointwiseCotensor R Y K).toEnrichedFunctor.map (p.obj x) (p.obj y)) ⊗ₘ
      R.counit (Y.toEnrichedFunctor.obj (p.obj y)) K =
      (p.map x y ▷ K) ≫
        ((pointwiseCotensor R Y K).toEnrichedFunctor.map (p.obj x) (p.obj y) ⊗ₘ
          R.counit (Y.toEnrichedFunctor.obj (p.obj y)) K) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hsplit, Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc, h1]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [IsMonoidalModelCategory S] [ModelCategory 𝒜] in
/-- The enriched functor `enrichedRestriction 𝒜 p` has underlying ordinary functor
`restriction 𝒜 p`. -/
theorem enrichedUnderlying_enrichedRestriction (p : B ⟶ D) :
    enrichedUnderlying (enrichedRestriction 𝒜 p) = restriction 𝒜 p := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun F G α ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply ordinaryComponent_ext
  intro x
  rw [restriction_map_component]
  change component ((eHomEquiv S).symm (eHomEquiv S α ≫ restrictionMap 𝒜 p F G)) x = _
  rw [component_eHomEquiv_symm, Category.assoc]
  erw [restrictionMap_projection, diagram_eHomEquiv_π, Equiv.symm_apply_apply]

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S]
  [HasLimitsOfSize.{w, w} S] [ModelCategory 𝒜] in
private theorem component_eqToIso_hom {C : Type w} [EnrichedCategory S C]
    {F G : EnrichedFunctorCategory S C 𝒜} (h : F = G) (x : C) :
    component (eqToIso h).hom x = eqToHom (congrArg (fun H ↦ H.toEnrichedFunctor.obj x) h) := by
  subst h
  exact component_id _ x

omit [IsMonoidalModelCategory S] [ModelCategory 𝒜] in
/-- Enriched left Kan extension and restriction along `p : B ⟶ D` form an enriched adjunction:
the canonical map `(L_p X ⟶[S] Y) ⟶ (X ⟶[S] R_p Y)` is an isomorphism in `S`. -/
theorem isIso_restrictionAdjunctionHom [IsLocallyPresentable.{w} 𝒜]
    (T : EnrichedTensors S 𝒜) (R : EnrichedCotensors S 𝒜) (p : B ⟶ D)
    (X : EnrichedFunctorCategory S B 𝒜) (Y : EnrichedFunctorCategory S D 𝒜) :
    IsIso ((enrichedRestriction 𝒜 p).map ((extensionLeft T R p).obj X) Y ≫
      eHomWhiskerRight S ((extensionLeftAdjunction T R p).unit.app X)
        ((enrichedRestriction 𝒜 p).obj Y)) := by
  let adj := extensionLeftAdjunction T R p
  let h : ((extensionLeft T R p).obj X ⟶[S] Y) ⟶
      (X ⟶[S] (enrichedRestriction 𝒜 p).obj Y) :=
    (enrichedRestriction 𝒜 p).map ((extensionLeft T R p).obj X) Y ≫
      eHomWhiskerRight S (adj.unit.app X) ((enrichedRestriction 𝒜 p).obj Y)
  apply isIso_of_yoneda_map_bijective
  intro K
  let eIso : (restriction 𝒜 p).obj ((diagramCotensors R).cotensor Y K) ≅
      (diagramCotensors R).cotensor ((restriction 𝒜 p).obj Y) K :=
    eqToIso (restriction_pointwiseCotensor R p Y K)
  have heIso_comp (x : B) :
      component eIso.hom x = 𝟙 (R.cotensor (Y.toEnrichedFunctor.obj (p.obj x)) K) :=
    (component_eqToIso_hom (restriction_pointwiseCotensor R p Y K) x).trans (eqToHom_refl _ _)
  let e : (K ⟶ ((extensionLeft T R p).obj X ⟶[S] Y)) ≃
      (K ⟶ (X ⟶[S] (enrichedRestriction 𝒜 p).obj Y)) :=
    ((diagramCotensors R).homEquiv Y K (op ((extensionLeft T R p).obj X))).symm.trans
      (Quiver.Hom.opEquiv.symm.trans
        ((adj.homEquiv X ((diagramCotensors R).cotensor Y K)).trans
          ((Iso.homCongr (Iso.refl X) eIso).trans
            (Quiver.Hom.opEquiv.trans
              ((diagramCotensors R).homEquiv ((enrichedRestriction 𝒜 p).obj Y) K (op X))))))
  suffices hfun : (fun g : K ⟶ ((extensionLeft T R p).obj X ⟶[S] Y) ↦ g ≫ h) = e from
    hfun ▸ e.bijective
  funext g
  apply diagramEnrichedHom_ext
  intro x
  let f : (extensionLeft T R p).obj X ⟶ (diagramCotensors R).cotensor Y K :=
    (((diagramCotensors R).homEquiv Y K (op ((extensionLeft T R p).obj X))).symm g).unop
  have hf : (diagramCotensors R).homEquiv Y K (op ((extensionLeft T R p).obj X)) f.op = g :=
    Equiv.apply_symm_apply _ g
  have hfx : g ≫ diagramEnrichedHomProjection _ Y.toEnrichedFunctor (p.obj x) =
      R.homEquiv (Y.toEnrichedFunctor.obj (p.obj x)) K
        (op (((extensionLeft T R p).obj X).toEnrichedFunctor.obj (p.obj x)))
        (component f (p.obj x)).op := by
    rw [← hf, EnrichedCotensors.homEquiv_apply, Quiver.Hom.unop_op, Category.assoc,
      diagram_whiskerRight_π, diagramCotensors_counit_π_assoc]
    exact (R.homEquiv_apply _ K (component f (p.obj x)).op).symm
  have hlhs : (g ≫ h) ≫ diagramEnrichedHomProjection X.toEnrichedFunctor
        ((enrichedRestriction 𝒜 p).obj Y).toEnrichedFunctor x =
      g ≫ diagramEnrichedHomProjection _ Y.toEnrichedFunctor (p.obj x) ≫
        eHomWhiskerRight S (component (adj.unit.app X) x) _ := by
    dsimp only [h]
    rw [Category.assoc, Category.assoc]
    erw [diagram_whiskerRight_π, enrichedRestriction_map_projection_assoc]
    rfl
  have hrhs : e g ≫ diagramEnrichedHomProjection X.toEnrichedFunctor
        ((enrichedRestriction 𝒜 p).obj Y).toEnrichedFunctor x =
      R.homEquiv (Y.toEnrichedFunctor.obj (p.obj x)) K (op (X.toEnrichedFunctor.obj x))
        (component (adj.homEquiv X _ f ≫ eIso.hom) x).op := by
    have heg : e g = (diagramCotensors R).homEquiv ((enrichedRestriction 𝒜 p).obj Y) K (op X)
        (adj.homEquiv X _ f ≫ eIso.hom).op := by
      simp only [e, f, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
      rfl
    rw [heg, EnrichedCotensors.homEquiv_apply, Quiver.Hom.unop_op, Category.assoc]
    erw [diagram_whiskerRight_π, diagramCotensors_counit_π_assoc]
    exact (R.homEquiv_apply _ K _).symm
  rw [hlhs, hrhs, ← Category.assoc, hfx]
  have hcomp_eq : component (adj.homEquiv X _ f ≫ eIso.hom) x =
      component (adj.unit.app X) x ≫ component f (p.obj x) := by
    rw [component_comp, heIso_comp]
    erw [Category.comp_id]
    rw [Adjunction.homEquiv_unit, component_comp, restriction_map_component]
  rw [hcomp_eq, R.homEquiv_apply, R.homEquiv_apply]
  simp only [Quiver.Hom.unop_op, Category.assoc, eHomWhiskerRight_comp]

end EnrichedAdjunction

/-! ### Restriction comparison on localized chunk diagrams -/

section Comparison

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  [HasPushouts (EnrichedCat.{w, u, w} S)]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  (hAe : IsEnrichedModelCategory S 𝒜)
  {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)

/-- The functor `U_f^D[W_D⁻¹] ⟶ U_f^B[W_B⁻¹]` induced by restriction along `p : B ⟶ D`. -/
def chunkRestrictionLocalization (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    {B D : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S B 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S D 𝒜)]
    (hPB : IsProjectiveModel S B 𝒜) (hPD : IsProjectiveModel S D 𝒜) (p : B ⟶ D) :
    enrichedLocalization i (chunkFamily U D) ⟶ enrichedLocalization i (chunkFamily U B) :=
  enrichedLocalizationDesc
    (chunkRestriction hAe U hPD hPB p ≫ toEnrichedLocalization i (chunkFamily U B))
    (fun x ↦ enrichedLocalizationCell i (chunkFamily U B)
      ⟨x.1 ≫ chunkRestriction hAe U hPD hPB p,
        chunkRestriction_weakEquivalence hAe U hPD hPB p x⟩)
    (fun x ↦ by rw [enrichedLocalizationCell_condition, Category.assoc])

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_chunkRestrictionLocalization (U : ObjectProperty 𝒜)
    [Small.{w} U.FullSubcategory] {B D : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S B 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S D 𝒜)]
    (hPB : IsProjectiveModel S B 𝒜) (hPD : IsProjectiveModel S D 𝒜) (p : B ⟶ D) :
    toEnrichedLocalization i (chunkFamily U D) ≫
        chunkRestrictionLocalization hAe i U hPB hPD p =
      chunkRestriction hAe U hPD hPB p ≫ toEnrichedLocalization i (chunkFamily U B) :=
  toEnrichedLocalization_desc _ _ _

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_chunkRestrictionLocalization (U : ObjectProperty 𝒜)
    [Small.{w} U.FullSubcategory] {B D : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S B 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S D 𝒜)]
    (hPB : IsProjectiveModel S B 𝒜) (hPD : IsProjectiveModel S D 𝒜) (p : B ⟶ D)
    (x : chunkWeakEquivalences S (diagramsIn S D U)) :
    enrichedLocalizationCell i (chunkFamily U D) x ≫
        chunkRestrictionLocalization hAe i U hPB hPD p =
      enrichedLocalizationCell i (chunkFamily U B)
        ⟨x.1 ≫ chunkRestriction hAe U hPD hPB p,
          chunkRestriction_weakEquivalence hAe U hPD hPB p x⟩ :=
  enrichedLocalizationCell_desc _ _ _ _

/-- A natural transformation `f : C' ⟶ C` of index diagrams induces a natural transformation of
localized chunk diagrams `a ↦ U_f^{C_a}[W_a⁻¹] ⟶ U_f^{C'_a}[W'_a⁻¹]`. -/
def chunkLocalizationComparison {A : Type w} [PartialOrder A]
    (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    {C' C : A ⥤ EnrichedCat.{w, u, w} S} (f : C' ⟶ C)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C'.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    (hP' : ∀ a, IsProjectiveModel S (C'.obj a) 𝒜) :
    chunkLocalizationDiagram hAe U i C hP ⟶ chunkLocalizationDiagram hAe U i C' hP' where
  app a := chunkRestrictionLocalization hAe i U (hP' a.unop) (hP a.unop) (f.app a.unop)
  naturality a b g := by
    refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
    · rw [toEnrichedLocalization_chunkLocalizationDiagram_map_assoc,
        toEnrichedLocalization_chunkRestrictionLocalization,
        toEnrichedLocalization_chunkRestrictionLocalization_assoc,
        toEnrichedLocalization_chunkLocalizationDiagram_map,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      change chunkRestriction hAe U (hP a.unop) (hP b.unop) (C.map g.unop) ≫
          chunkRestriction hAe U (hP b.unop) (hP' b.unop) (f.app b.unop) =
        chunkRestriction hAe U (hP a.unop) (hP' a.unop) (f.app a.unop) ≫
          chunkRestriction hAe U (hP' a.unop) (hP' b.unop) (C'.map g.unop)
      rw [chunkRestriction_comp, chunkRestriction_comp, f.naturality]
    · rw [enrichedLocalizationCell_chunkLocalizationDiagram_map_assoc,
        enrichedLocalizationCell_chunkRestrictionLocalization,
        enrichedLocalizationCell_chunkRestrictionLocalization_assoc,
        enrichedLocalizationCell_chunkLocalizationDiagram_map]
      refine congrArg (enrichedLocalizationCell i _) (Subtype.ext ?_)
      change (x.1 ≫ chunkRestriction hAe U (hP a.unop) (hP b.unop) (C.map g.unop)) ≫
          chunkRestriction hAe U (hP b.unop) (hP' b.unop) (f.app b.unop) =
        (x.1 ≫ chunkRestriction hAe U (hP a.unop) (hP' a.unop) (f.app a.unop)) ≫
          chunkRestriction hAe U (hP' a.unop) (hP' b.unop) (C'.map g.unop)
      rw [Category.assoc, Category.assoc, chunkRestriction_comp, chunkRestriction_comp,
        f.naturality]

/-- A full subcategory `U ⊆ 𝒜` is Kan-closed for `p : B ⟶ D` if every bifibrant diagram in `U^B`
is weakly equivalent in `𝒜^B` to the restriction of some bifibrant diagram in `U^D`. -/
def IsKanClosedFor {B D : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S B 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S D 𝒜)]
    (p : B ⟶ D) (U : ObjectProperty 𝒜) : Prop :=
  ∀ X : (bifibrantPart (diagramsIn S B U)).FullSubcategory,
    ∃ Y : (bifibrantPart (diagramsIn S D U)).FullSubcategory,
      Nonempty ((weakEquivalences (EnrichedFunctorCategory S B 𝒜)).Q.obj
        ((enrichedRestriction 𝒜 p).obj Y.obj) ≅
        (weakEquivalences (EnrichedFunctorCategory S B 𝒜)).Q.obj X.obj)

/-- **Key lemma for removing cofibrancy of `C_a`.** Let `p : B ⟶ D` be a weak equivalence in
`Cat_S`, and let `U ⊆ 𝒜` be a small full subcategory which is a `B`-chunk, a `D`-chunk, and
Kan-closed for `p`. Then the comparison functor `U_f^D[W_D⁻¹] ⟶ U_f^B[W_B⁻¹]` induced by
restriction along `p` is a weak equivalence in `Cat_S`. -/
theorem weakEquivalence_chunkRestrictionLocalization (hS : IsExcellentModelCategory S)
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    {B D : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S B 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S D 𝒜)]
    (hPB : IsProjectiveModel S B 𝒜) (hPD : IsProjectiveModel S D 𝒜)
    (p : B ⟶ D) (hp : enrichedWeakEquivalences S p)
    (hUB : IsDiagramChunk S B U) (hUD : IsDiagramChunk S D U)
    (hKan : IsKanClosedFor (S := S) (𝒜 := 𝒜) p U)
    (e : E ⟶ walkingIsomorphism S) (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e) :
    letI := hS.enrichedModel
    WeakEquivalence (chunkRestrictionLocalization hAe i U hPB hPD p) := by
  let := hS.enrichedModel
  have := hA.isLocallyPresentable
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hA.exists_generators
  have hCB := EvaluationMap.diagram_isCombinatorial hS B hA hAe hPB
  have hCD := EvaluationMap.diagram_isCombinatorial hS D hA hAe hPD
  -- Step 1: Lemma A.3.6.17 for `U^D` and `U^B`.
  have hwD : WeakEquivalence (bifibrantChunkInclusion S (diagramsIn S D U) ≫
      toEnrichedLocalization i (chunkFamily U D)) :=
    hS.weakEquivalence_bifibrantChunk_toFibrantLocalization
      (hCD.2.modelTensors hCD.2.tensored.some) hUD.2 i e he
  have hwB : WeakEquivalence (bifibrantChunkInclusion S (diagramsIn S B U) ≫
      toEnrichedLocalization i (chunkFamily U B)) :=
    hS.weakEquivalence_bifibrantChunk_toFibrantLocalization
      (hCB.2.modelTensors hCB.2.tensored.some) hUB.2 i e he
  -- Step 2: Cofibrant replacement `Q_B : U_f^B ⟶ (U^B)°` with counit `ε_B : Q_B ≫ I_B ⟶ 1`.
  let KB := (hUB.2.cofan 0).some
  let Q0 := chunkCofibrantReplacement KB
  let I0 := bifibrantToFibrant (S := S) (diagramsIn S B U)
  let εB := chunkCofibrantReplacementCounit KB
  let Q_B : fibrantChunk S (diagramsIn S B U) ⟶ bifibrantChunk S (diagramsIn S B U) :=
    smallMap Q0
  let I_B : bifibrantChunk S (diagramsIn S B U) ⟶ fibrantChunk S (diagramsIn S B U) :=
    bifibrantChunkInclusion S (diagramsIn S B U)
  let I_D : bifibrantChunk S (diagramsIn S D U) ⟶ fibrantChunk S (diagramsIn S D U) :=
    bifibrantChunkInclusion S (diagramsIn S D U)
  let R_p : fibrantChunk S (diagramsIn S D U) ⟶ fibrantChunk S (diagramsIn S B U) :=
    chunkRestriction hAe U hPD hPB p
  let Φ0 : EnrichedFunctor S (bifibrantPart (diagramsIn S D U)).FullSubcategory
      (bifibrantPart (diagramsIn S B U)).FullSubcategory :=
    ((bifibrantToFibrant (diagramsIn S D U)).comp S
      (restrictFull (enrichedRestriction 𝒜 p)
        (enrichedRestriction_mem_fibrantPart hAe U hPD hPB p))).comp S Q0
  let Φ : bifibrantChunk S (diagramsIn S D U) ⟶ bifibrantChunk S (diagramsIn S B U) :=
    smallMap Φ0
  have hΦeq : I_D ≫ R_p ≫ Q_B = Φ := by
    change bifibrantChunkInclusion S (diagramsIn S D U) ≫
        chunkRestriction hAe U hPD hPB p ≫ smallMap Q0 = smallMap Φ0
    rw [bifibrantChunkInclusion, chunkRestriction, ← Category.assoc, smallMap_comp, smallMap_comp]
  -- Step 3: `I_D ≫ R_p ≫ Q_B ≫ I_B ≫ ℓ_B` equals `I_D ≫ R_p ≫ ℓ_B` in `hCat_S`.
  let ℓ_B := toEnrichedLocalization i (chunkFamily U B)
  let ℓ_D := toEnrichedLocalization i (chunkFamily U D)
  let r := chunkRestrictionLocalization hAe i U hPB hPD p
  have hhom : (toHoEnrichedCat S).map (Q_B ≫ I_B ≫ ℓ_B) = (toHoEnrichedCat S).map ℓ_B := by
    have hEq := hS.toHoEnrichedCat_map_eq_of_gradedNatTrans (smallMap (Q0.comp S I0))
      (smallMap (EnrichedFunctor.id S _)) (smallNatTrans εB) ℓ_B fun c ↦ by
      let w : chunkWeakEquivalences S (diagramsIn S B U) :=
        ⟨WalkingArrow.desc (𝟙_ S) _ _ ((smallNatTrans εB).app c), by
          change weakEquivalences (EnrichedFunctorCategory S B 𝒜)
            ((eHomEquiv S (C := EnrichedFunctorCategory S B 𝒜)).symm
              ((unitApp εB (originalObject S _ c)) ≫ eqToHom _))
          exact (mem_transport_iff (weakEquivalences (EnrichedFunctorCategory S B 𝒜))
            ((equivShrink _).symm_apply_apply _).symm
            ((equivShrink _).symm_apply_apply _).symm
            (unitApp εB (originalObject S _ c))).2
            ((weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1
              (trivialFibration_chunkCofibrantReplacementCounit KB _)).2)⟩
      exact isIso_localizedClassifiedEdge_toEnrichedLocalization i (chunkFamily U B)
        hS.enrichedModel_weakEquivalences e he w
    rw [← smallMap_comp, smallMap_id, Category.id_comp, Category.assoc] at hEq
    exact hEq
  have hcomp : (toHoEnrichedCat S).map (I_D ≫ ℓ_D) ≫ (toHoEnrichedCat S).map r =
      (toHoEnrichedCat S).map Φ ≫ (toHoEnrichedCat S).map (I_B ≫ ℓ_B) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc,
      toEnrichedLocalization_chunkRestrictionLocalization, ← hΦeq]
    have hl : I_D ≫ R_p ≫ ℓ_B = (I_D ≫ R_p) ≫ ℓ_B := (Category.assoc _ _ _).symm
    have hr : (I_D ≫ R_p ≫ Q_B) ≫ I_B ≫ ℓ_B = (I_D ≫ R_p) ≫ (Q_B ≫ I_B ≫ ℓ_B) := by
      simp only [Category.assoc]
    change (toHoEnrichedCat S).map (I_D ≫ R_p ≫ ℓ_B) =
      (toHoEnrichedCat S).map ((I_D ≫ R_p ≫ Q_B) ≫ I_B ≫ ℓ_B)
    rw [hl, hr, Functor.map_comp (toHoEnrichedCat S) (I_D ≫ R_p) ℓ_B,
      Functor.map_comp (toHoEnrichedCat S) (I_D ≫ R_p) (Q_B ≫ I_B ≫ ℓ_B), hhom]
  -- Step 4: It suffices to prove `WeakEquivalence Φ`.
  suffices hΦ : WeakEquivalence Φ by
    have : IsIso ((toHoEnrichedCat S).map (I_D ≫ ℓ_D)) :=
      (weakEquivalence_iff_localization_isIso _).1 hwD
    have : IsIso ((toHoEnrichedCat S).map (I_B ≫ ℓ_B)) :=
      (weakEquivalence_iff_localization_isIso _).1 hwB
    have : IsIso ((toHoEnrichedCat S).map Φ) :=
      (weakEquivalence_iff_localization_isIso _).1 hΦ
    rw [weakEquivalence_iff_localization_isIso]
    change IsIso ((toHoEnrichedCat S).map r)
    have hr : (toHoEnrichedCat S).map r =
        inv ((toHoEnrichedCat S).map (I_D ≫ ℓ_D)) ≫
          (toHoEnrichedCat S).map Φ ≫ (toHoEnrichedCat S).map (I_B ≫ ℓ_B) := by
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    rw [hr]
    infer_instance
  -- Step 5: Verify `enrichedWeakEquivalences S Φ`.
  rw [weakEquivalence_iff, hS.enrichedModel_weakEquivalences]
  have hQE := RestrictionEquivalence.extensionLeft_weakEquivalenceCriterion T R hS hT I J hI hJ p hp
    hPB.cofibrations_eq hPD.cofibrations_eq hPB.fibrations_eq hPD.fibrations_eq
    hPB.weakEquivalences_eq hPD.weakEquivalences_eq
  let adj := extensionLeftAdjunction T R p
  let q := extensionLeft_isQuillen_projective T R p hPB.fibrations_eq hPD.fibrations_eq
    hPB.weakEquivalences_eq hPD.weakEquivalences_eq
  constructor
  · -- (5a) Homwise weak equivalences.
    intro x y
    let Fb := originalObject S _ x
    let Gb := originalObject S _ y
    let F := Fb.obj
    let G := Gb.obj
    let : IsCofibrant F := Fb.property.2.1
    let : IsFibrant F := Fb.property.2.2
    let : IsCofibrant G := Gb.property.2.1
    let : IsFibrant G := Gb.property.2.2
    let RFf : (fibrantPart (diagramsIn S B U)).FullSubcategory :=
      ⟨(enrichedRestriction 𝒜 p).obj F,
        enrichedRestriction_mem_fibrantPart hAe U hPD hPB p F ⟨Fb.property.1, Fb.property.2.2⟩⟩
    let RGf : (fibrantPart (diagramsIn S B U)).FullSubcategory :=
      ⟨(enrichedRestriction 𝒜 p).obj G,
        enrichedRestriction_mem_fibrantPart hAe U hPD hPB p G ⟨Gb.property.1, Gb.property.2.2⟩⟩
    let QRF : (bifibrantPart (diagramsIn S B U)).FullSubcategory := Q0.obj RFf
    let QRG : (bifibrantPart (diagramsIn S B U)).FullSubcategory := Q0.obj RGf
    let : IsCofibrant QRF.obj := QRF.property.2.1
    let : IsFibrant QRF.obj := QRF.property.2.2
    let : IsCofibrant QRG.obj := QRG.property.2.1
    let : IsFibrant QRG.obj := QRG.property.2.2
    let : IsFibrant RFf.obj := RFf.property.2
    let : IsFibrant RGf.obj := RGf.property.2
    -- Identify `Φ.map x y` up to `eqToHom` with `(enrichedRestriction 𝒜 p).map F G ≫ Q0.map RFf RGf`.
    have hmap : Φ.map x y = ((enrichedRestriction 𝒜 p).map F G ≫ Q0.map RFf RGf) ≫
        eqToHom (congrArg₂ (fun a b : (bifibrantPart (diagramsIn S B U)).FullSubcategory ↦
            a.obj ⟶[S] b.obj)
          ((equivShrink _).symm_apply_apply (Φ0.obj Fb)).symm
          ((equivShrink _).symm_apply_apply (Φ0.obj Gb)).symm) := by
      change ((𝟙 (F ⟶[S] G) ≫ (enrichedRestriction 𝒜 p).map F G) ≫ Q0.map RFf RGf) ≫
        eqToHom _ = _
      rw [Category.id_comp]
    rw [hmap]
    suffices hcore : WeakEquivalence ((enrichedRestriction 𝒜 p).map F G ≫ Q0.map RFf RGf) by
      infer_instance
    -- Naturality of `εB` gives `Q0.map RFf RGf ≫ (ε_G)_* = (ε_F)^*`.
    let εF : QRF.obj ⟶ RFf.obj := (eHomEquiv S).symm (unitApp εB RFf)
    let εG : QRG.obj ⟶ RGf.obj := (eHomEquiv S).symm (unitApp εB RGf)
    have hεF_tf : trivialFibrations _ εF := trivialFibration_chunkCofibrantReplacementCounit KB RFf
    have hεG_tf : trivialFibrations _ εG := trivialFibration_chunkCofibrantReplacementCounit KB RGf
    have hεF_we : WeakEquivalence εF := (weakEquivalence_iff _).2 hεF_tf.2
    have hεG_we : WeakEquivalence εG := (weakEquivalence_iff _).2 hεG_tf.2
    have hnat : Q0.map RFf RGf ≫ eHomWhiskerLeft S QRF.obj εG =
        eHomWhiskerRight S εF RGf.obj := by
      have h := unitGradedNatTrans_naturality εB RFf RGf
      change (ρ_ (RFf.obj ⟶[S] RGf.obj)).inv ≫
          ((Q0.map RFf RGf ≫ 𝟙 _) ⊗ₘ unitApp εB RGf) ≫ eComp S QRF.obj QRG.obj RGf.obj =
        (λ_ (RFf.obj ⟶[S] RGf.obj)).inv ≫
          (unitApp εB RFf ⊗ₘ 𝟙 _) ≫ eComp S QRF.obj RFf.obj RGf.obj at h
      rw [Category.comp_id] at h
      have hl : Q0.map RFf RGf ≫ eHomWhiskerLeft S QRF.obj εG =
          (ρ_ (RFf.obj ⟶[S] RGf.obj)).inv ≫
            (Q0.map RFf RGf ⊗ₘ unitApp εB RGf) ≫ eComp S QRF.obj QRG.obj RGf.obj := by
        rw [eHomWhiskerLeft, Equiv.apply_symm_apply]
        erw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
        rfl
      have hr : eHomWhiskerRight S εF RGf.obj =
          (λ_ (RFf.obj ⟶[S] RGf.obj)).inv ≫
            (unitApp εB RFf ⊗ₘ 𝟙 _) ≫ eComp S QRF.obj RFf.obj RGf.obj := by
        rw [eHomWhiskerRight, Equiv.apply_symm_apply, ← tensorHom_id]
      exact hl.trans (h.trans hr.symm)
    have hpost : WeakEquivalence (eHomWhiskerLeft S QRF.obj εG) :=
      ((hCB.2.modelTensors hCB.2.tensored.some).tensorHomQuillen QRF.obj).map_fibrant_weakEquivalence
        εG
    refine weakEquivalence_of_postcomp _ (eHomWhiskerLeft S QRF.obj εG) (hfg := ?_)
    rw [Category.assoc, hnat]
    -- Transpose `εF : QRF.obj ⟶ R_p F` across `L_p ⊣ R_p` to `c : L_p QRF.obj ⟶ F`.
    let c : (extensionLeft T R p).obj QRF.obj ⟶ F := (adj.homEquiv QRF.obj F).symm εF
    have hc_adj : adj.unit.app QRF.obj ≫ (restriction 𝒜 p).map c = εF := by
      have h := Equiv.apply_symm_apply (adj.homEquiv QRF.obj F) εF
      rwa [Adjunction.homEquiv_unit] at h
    have : IsCofibrant ((extensionLeft T R p).obj QRF.obj) := q.isCofibrant_obj QRF.obj
    have hc_we : WeakEquivalence c := (hQE QRF.obj F εF).1 hεF_we
    have hpre : WeakEquivalence (eHomWhiskerRight S c G) :=
      weakEquivalence_eHomWhiskerRight hCD.2 c
    have hiso : IsIso ((enrichedRestriction 𝒜 p).map ((extensionLeft T R p).obj QRF.obj) G ≫
        eHomWhiskerRight S (adj.unit.app QRF.obj) ((enrichedRestriction 𝒜 p).obj G)) :=
      isIso_restrictionAdjunctionHom T R p QRF.obj G
    have hfac : eHomWhiskerRight S c G ≫
        ((enrichedRestriction 𝒜 p).map ((extensionLeft T R p).obj QRF.obj) G ≫
          eHomWhiskerRight S (adj.unit.app QRF.obj) ((enrichedRestriction 𝒜 p).obj G)) =
        (enrichedRestriction 𝒜 p).map F G ≫ eHomWhiskerRight S εF RGf.obj := by
      have h1 : eHomWhiskerRight S c G ≫
            (enrichedRestriction 𝒜 p).map ((extensionLeft T R p).obj QRF.obj) G =
          (enrichedRestriction 𝒜 p).map F G ≫
            eHomWhiskerRight S ((restriction 𝒜 p).map c) ((enrichedRestriction 𝒜 p).obj G) := by
        apply diagramEnrichedHom_ext
        intro x
        rw [Category.assoc, Category.assoc]
        erw [enrichedRestriction_map_projection, diagram_whiskerRight_π,
          diagram_whiskerRight_π, enrichedRestriction_map_projection_assoc]
        rw [restriction_map_component]
        rfl
      rw [← Category.assoc, h1, Category.assoc, ← eHomWhiskerRight_comp, hc_adj]
    rw [← hfac]
    infer_instance
  · -- (5b) Essential surjectivity on homotopy categories.
    refine ⟨fun z ↦ ?_⟩
    let X : (bifibrantPart (diagramsIn S B U)).FullSubcategory :=
      originalObject S _ (ForgetEnrichment.to _
        (C := TransportEnrichment (homotopyBase S) (bifibrantChunk S (diagramsIn S B U))) z)
    obtain ⟨Y, ⟨eY⟩⟩ := hKan X
    let y : bifibrantChunk S (diagramsIn S D U) := equivShrink _ Y
    let Yf : (fibrantPart (diagramsIn S B U)).FullSubcategory :=
      ⟨(enrichedRestriction 𝒜 p).obj Y.obj,
        enrichedRestriction_mem_fibrantPart hAe U hPD hPB p Y.obj ⟨Y.property.1, Y.property.2.2⟩⟩
    let QY : (bifibrantPart (diagramsIn S B U)).FullSubcategory := Q0.obj Yf
    let εY : QY.obj ⟶ Yf.obj := (eHomEquiv S).symm (unitApp εB Yf)
    have hεY : weakEquivalences _ εY :=
      (trivialFibration_chunkCofibrantReplacementCounit KB Yf).2
    let Qloc := (weakEquivalences (EnrichedFunctorCategory S B 𝒜)).Q
    let isoQ : Qloc.obj QY.obj ≅ Qloc.obj X.obj :=
      Localization.isoOfHom Qloc _ εY hεY ≪≫ eY
    refine ⟨ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase S) (bifibrantChunk S (diagramsIn S D U))) y, ⟨?_⟩⟩
    let G := toOriginal S (bifibrantPart (diagramsIn S B U)).FullSubcategory
    have hG : ∀ a b, IsIso ((enrichedFunctorTransport (homotopyBase S) G).map a b) :=
      fun a b ↦ by
        change IsIso ((homotopyBase S).map (𝟙 _))
        rw [(homotopyBase S).map_id]
        infer_instance
    let ff := underlyingFullyFaithful (enrichedFunctorTransport (homotopyBase S) G) hG
    apply ff.preimageIso
    have hΦy : G.obj (Φ.obj y) = QY := by
      change (equivShrink _).symm (equivShrink _ (Φ0.obj ((equivShrink _).symm (equivShrink _ Y)))) =
        QY
      simp only [Equiv.symm_apply_apply]
      rfl
    have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
    exact eqToIso (congrArg (ForgetEnrichment.of _
        (C := TransportEnrichment (homotopyBase S)
          (bifibrantPart (diagramsIn S B U)).FullSubcategory)) hΦy) ≪≫
      bifibrantFullSubcategoryIsoOfLocalizedIso S (hCB.2.modelTensors hCB.2.tensored.some) QY X isoQ

end Comparison

/-! ### Kan-closed simultaneous chunks -/

section KanClosed

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  {A : Type w} [PartialOrder A]
  (C C' : A ⥤ EnrichedCat.{w, u, w} S) (f : C' ⟶ C)
  [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
  [∀ a, ModelCategory (EnrichedFunctorCategory S (C'.obj a) 𝒜)]

/-- The small full subcategories of `𝒜` which are chunks, `C_a`-chunks, `C'_a`-chunks, and
Kan-closed for `f.app a : C'_a ⟶ C_a` for every `a ∈ A`, ordered by inclusion. -/
def KanClosedChunk : Type a :=
  {V : ObjectProperty 𝒜 // ObjectProperty.Small.{w} V ∧ IsChunk S V ∧
    (∀ a, IsDiagramChunk S (C.obj a) V) ∧
    (∀ a, IsDiagramChunk S (C'.obj a) V) ∧
    (∀ a, IsKanClosedFor (S := S) (𝒜 := 𝒜) (f.app a) V)}

instance : PartialOrder (KanClosedChunk 𝒜 C C' f) :=
  Subtype.partialOrder _

variable {𝒜 C C' f}

instance (V : KanClosedChunk 𝒜 C C' f) : ObjectProperty.Small.{w} V.1 := V.2.1

omit [IsMonoidalModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem KanClosedChunk.isChunk (V : KanClosedChunk 𝒜 C C' f) : IsChunk S V.1 := V.2.2.1

omit [IsMonoidalModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem KanClosedChunk.isDiagramChunk (V : KanClosedChunk 𝒜 C C' f) (a : A) :
    IsDiagramChunk S (C.obj a) V.1 := V.2.2.2.1 a

omit [IsMonoidalModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem KanClosedChunk.isDiagramChunk_left (V : KanClosedChunk 𝒜 C C' f) (a : A) :
    IsDiagramChunk S (C'.obj a) V.1 := V.2.2.2.2.1 a

omit [IsMonoidalModelCategory S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
theorem KanClosedChunk.isKanClosedFor (V : KanClosedChunk 𝒜 C C' f) (a : A) :
    IsKanClosedFor (S := S) (𝒜 := 𝒜) (f.app a) V.1 := V.2.2.2.2.2 a

/-- The forgetful monotone embedding of `KanClosedChunk` into `SimultaneousChunk S 𝒜 (fun a ↦ C.obj a)`. -/
def KanClosedChunk.toSimultaneousChunk :
    KanClosedChunk 𝒜 C C' f ⥤ SimultaneousChunk S 𝒜 (fun a : A ↦ (C.obj a : Type w)) where
  obj V := ⟨V.1, V.2.1, V.2.2.1, V.2.2.2.1⟩
  map g := homOfLE (leOfHom g)

omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
/-- Every small full subcategory of `𝒜` is contained in a Kan-closed simultaneous chunk for a
componentwise weak equivalence `f : C' ⟶ C`. -/
theorem KanClosedChunk.exists_le (hS : IsExcellentModelCategory S)
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    (hP' : ∀ a, IsProjectiveModel S (C'.obj a) 𝒜)
    (hf : ∀ a, enrichedWeakEquivalences S (f.app a))
    (U : ObjectProperty 𝒜) [ObjectProperty.Small.{w} U] :
    ∃ V : KanClosedChunk 𝒜 C C' f, U ≤ V.1 := by
  classical
  have := hA.isLocallyPresentable
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hA.exists_generators
  -- Factorizations on `𝒜`, `𝒜^{C_a}`, `𝒜^{C'_a}`.
  let hTopA : IsChunk S (⊤ : ObjectProperty 𝒜) := isChunk_top hS hA hAe
  let hTopC (a : A) : IsChunk S (⊤ : ObjectProperty (EnrichedFunctorCategory S (C.obj a) 𝒜)) :=
    isChunk_top_of_isProjectiveModel hS hA hAe (C.obj a) (hP a)
  let hTopC' (a : A) : IsChunk S (⊤ : ObjectProperty (EnrichedFunctorCategory S (C'.obj a) 𝒜)) :=
    isChunk_top_of_isProjectiveModel hS hA hAe (C'.obj a) (hP' a)
  let fan (n : ℕ) := (hTopA.fan n).some
  let cofan (n : ℕ) := (hTopA.cofan n).some
  let fanC (a : A) (n : ℕ) := ((hTopC a).fan n).some
  let cofanC (a : A) (n : ℕ) := ((hTopC a).cofan n).some
  let fanC' (a : A) (n : ℕ) := ((hTopC' a).fan n).some
  let cofanC' (a : A) (n : ℕ) := ((hTopC' a).cofan n).some
  -- Fibrant replacement of left Kan extension along `f.app a`.
  let fibRep (a : A) (X : EnrichedFunctorCategory S (C'.obj a) 𝒜) :=
    MorphismProperty.factorizationData
      (trivialCofibrations (EnrichedFunctorCategory S (C.obj a) 𝒜))
      (fibrations (EnrichedFunctorCategory S (C.obj a) 𝒜))
      (terminal.from ((extensionLeft T R (f.app a)).obj X))
  -- Diagrams with values in `W`.
  let dgC (a : A) (W : Set 𝒜) : ObjectProperty (EnrichedFunctorCategory S (C.obj a) 𝒜) :=
    fun F ↦ ∀ x, F.toEnrichedFunctor.obj x ∈ W
  let dgC' (a : A) (W : Set 𝒜) : ObjectProperty (EnrichedFunctorCategory S (C'.obj a) 𝒜) :=
    fun F ↦ ∀ x, F.toEnrichedFunctor.obj x ∈ W
  -- Combined closure operator `G`.
  let G : Set 𝒜 → Set 𝒜 := fun W ↦
    ((⋃ n : ℕ, Set.range fun D : Families (· ∈ W) (FanShape n) ↦
        (fan n).middle.obj (includeFamily le_top D)) ∪
      ⋃ n : ℕ, Set.range fun D : Families (· ∈ W) (CofanShape n) ↦
        (cofan n).middle.obj (includeFamily le_top D)) ∪
    (((⋃ (a : A) (n : ℕ), Set.range fun p : Families (dgC a W) (FanShape n) × C.obj a ↦
        ((fanC a n).middle.obj (includeFamily le_top p.1)).toEnrichedFunctor.obj p.2) ∪
      ⋃ (a : A) (n : ℕ), Set.range fun p : Families (dgC a W) (CofanShape n) × C.obj a ↦
        ((cofanC a n).middle.obj (includeFamily le_top p.1)).toEnrichedFunctor.obj p.2) ∪
    (((⋃ (a : A) (n : ℕ), Set.range fun p : Families (dgC' a W) (FanShape n) × C'.obj a ↦
        ((fanC' a n).middle.obj (includeFamily le_top p.1)).toEnrichedFunctor.obj p.2) ∪
      ⋃ (a : A) (n : ℕ), Set.range fun p : Families (dgC' a W) (CofanShape n) × C'.obj a ↦
        ((cofanC' a n).middle.obj (includeFamily le_top p.1)).toEnrichedFunctor.obj p.2) ∪
      ⋃ (a : A), Set.range fun p : (dgC' a W).FullSubcategory × C.obj a ↦
        (fibRep a p.1.obj).Z.toEnrichedFunctor.obj p.2))
  -- Regular cardinal bounding all `C_a` and `C'_a`.
  let c0 : Cardinal.{w} :=
    max Cardinal.aleph0 (max (⨆ a : A, #(C.obj a : Type w)) (⨆ a : A, #(C'.obj a : Type w)))
  let κ : Cardinal.{w} := Order.succ c0
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hCκ (a : A) : #(C.obj a : Type w) < κ :=
    Order.lt_succ_of_le ((le_ciSup (Cardinal.bddAbove_of_small
      (s := Set.range fun a : A ↦ #(C.obj a : Type w))) a).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hC'κ (a : A) : #(C'.obj a : Type w) < κ :=
    Order.lt_succ_of_le ((le_ciSup (Cardinal.bddAbove_of_small
      (s := Set.range fun a : A ↦ #(C'.obj a : Type w))) a).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hG : Monotone G := by
    intro W W' h Y hY
    have hW : (· ∈ W) ≤ (· ∈ W') := fun _ hx ↦ h hx
    have hdC (a : A) : dgC a W ≤ dgC a W' := fun _ hF x ↦ h (hF x)
    have hdC' (a : A) : dgC' a W ≤ dgC' a W' := fun _ hF x ↦ h (hF x)
    simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hY ⊢
    rcases hY with ((⟨n, D, rfl⟩ | ⟨n, D, rfl⟩) |
      ((⟨a, n, p, rfl⟩ | ⟨a, n, p, rfl⟩) |
      ((⟨a, n, p, rfl⟩ | ⟨a, n, p, rfl⟩) | ⟨a, p, rfl⟩)))
    · exact Or.inl (Or.inl ⟨n, includeFamily hW D, rfl⟩)
    · exact Or.inl (Or.inr ⟨n, includeFamily hW D, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨a, n, (includeFamily (hdC a) p.1, p.2), rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨a, n, (includeFamily (hdC a) p.1, p.2), rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨a, n, (includeFamily (hdC' a) p.1, p.2), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨a, n, (includeFamily (hdC' a) p.1, p.2), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨a, (⟨p.1.obj, hdC' a _ p.1.property⟩, p.2), rfl⟩))
  have hsmall (W : Set 𝒜) (hW : Small.{w} W) : Small.{w} (G W) := by
    have : Small.{w} (Subtype (· ∈ W)) := hW
    have hdC (a : A) : Small.{w} (Subtype (dgC a W)) :=
      small_enrichedFunctors (V := S) (C.obj a) (B := 𝒜) (· ∈ W)
    have hdC' (a : A) : Small.{w} (Subtype (dgC' a W)) :=
      small_enrichedFunctors (V := S) (C'.obj a) (B := 𝒜) (· ∈ W)
    have hdC'f (a : A) : Small.{w} (dgC' a W).FullSubcategory :=
      small_of_injective (f := fun F : (dgC' a W).FullSubcategory ↦ (⟨F.obj, F.property⟩ :
        Subtype (dgC' a W))) (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext (congrArg Subtype.val h))
    have (n : ℕ) := small_families.{w} (· ∈ W) (FanShape n)
    have (n : ℕ) := small_families.{w} (· ∈ W) (CofanShape n)
    have (a : A) (n : ℕ) := small_families.{w} (dgC a W) (FanShape n)
    have (a : A) (n : ℕ) := small_families.{w} (dgC a W) (CofanShape n)
    have (a : A) (n : ℕ) := small_families.{w} (dgC' a W) (FanShape n)
    have (a : A) (n : ℕ) := small_families.{w} (dgC' a W) (CofanShape n)
    infer_instance
  have hfin (K : Type) [Finite K] : #(ULift.{w} K) < κ :=
    (Cardinal.mk_lt_aleph0 (α := ULift.{w} K)).trans_le hκ.aleph0_le
  have hbound (W : Set 𝒜) (Y : 𝒜) (hY : Y ∈ G W) : ∃ (K : Type w) (s : K → 𝒜),
      #K < κ ∧ Set.range s ⊆ W ∧ Y ∈ G (Set.range s) := by
    simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hY
    rcases hY with ((⟨n, D, rfl⟩ | ⟨n, D, rfl⟩) |
      ((⟨a, n, ⟨D, x⟩, rfl⟩ | ⟨a, n, ⟨D, x⟩, rfl⟩) |
      ((⟨a, n, ⟨D, x⟩, rfl⟩ | ⟨a, n, ⟨D, x⟩, rfl⟩) | ⟨a, ⟨X, x⟩, rfl⟩)))
    · refine ⟨ULift.{w} (FanShape n), fun k ↦ D.obj.obj k.down, hfin _, ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact D.property k.down
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inl (Or.inl ⟨n, ⟨D.obj, fun j ↦ ⟨⟨j⟩, rfl⟩⟩, rfl⟩)
    · refine ⟨ULift.{w} (CofanShape n), fun k ↦ D.obj.obj k.down, hfin _, ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact D.property k.down
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inl (Or.inr ⟨n, ⟨D.obj, fun j ↦ ⟨⟨j⟩, rfl⟩⟩, rfl⟩)
    · refine ⟨ULift.{w} (FanShape n) × C.obj a,
        fun k ↦ (D.obj.obj k.1.down).toEnrichedFunctor.obj k.2,
        by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
           exact Cardinal.mul_lt_of_lt hκ.aleph0_le (hfin _) (hCκ a), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact D.property k.1.down k.2
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inl (Or.inl ⟨a, n, (⟨D.obj, fun j y ↦ ⟨(⟨j⟩, y), rfl⟩⟩, x), rfl⟩))
    · refine ⟨ULift.{w} (CofanShape n) × C.obj a,
        fun k ↦ (D.obj.obj k.1.down).toEnrichedFunctor.obj k.2,
        by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
           exact Cardinal.mul_lt_of_lt hκ.aleph0_le (hfin _) (hCκ a), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact D.property k.1.down k.2
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inl (Or.inr ⟨a, n, (⟨D.obj, fun j y ↦ ⟨(⟨j⟩, y), rfl⟩⟩, x), rfl⟩))
    · refine ⟨ULift.{w} (FanShape n) × C'.obj a,
        fun k ↦ (D.obj.obj k.1.down).toEnrichedFunctor.obj k.2,
        by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
           exact Cardinal.mul_lt_of_lt hκ.aleph0_le (hfin _) (hC'κ a), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact D.property k.1.down k.2
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inr (Or.inl (Or.inl ⟨a, n, (⟨D.obj, fun j y ↦ ⟨(⟨j⟩, y), rfl⟩⟩, x), rfl⟩)))
    · refine ⟨ULift.{w} (CofanShape n) × C'.obj a,
        fun k ↦ (D.obj.obj k.1.down).toEnrichedFunctor.obj k.2,
        by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
           exact Cardinal.mul_lt_of_lt hκ.aleph0_le (hfin _) (hC'κ a), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact D.property k.1.down k.2
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inr (Or.inl (Or.inr ⟨a, n, (⟨D.obj, fun j y ↦ ⟨(⟨j⟩, y), rfl⟩⟩, x), rfl⟩)))
    · refine ⟨C'.obj a, fun k ↦ X.obj.toEnrichedFunctor.obj k, hC'κ a, ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩; exact X.property k
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inr (Or.inr ⟨a, (⟨X.obj, fun k ↦ ⟨k, rfl⟩⟩, x), rfl⟩))
  have : Small.{w} ({Y | U Y} : Set 𝒜) := ‹Small.{w} (Subtype U)›
  obtain ⟨V, hUV, hVs, hGV, -⟩ :=
    exists_small_closure G hG hκ hsmall hbound {Y | U Y} Set.univ (fun _ _ ↦ trivial)
      (fun _ _ _ _ ↦ trivial)
  have hmem (Y : 𝒜) (hY : Y ∈ G V) : Y ∈ V := hGV hY
  have hVc : IsChunk S (· ∈ V : ObjectProperty 𝒜) :=
    ⟨fun n ↦ ⟨(fan n).restrictOfMem S le_top fun D ↦
        hmem _ (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨n, D, rfl⟩)))⟩,
     fun n ↦ ⟨(cofan n).restrictOfMem S le_top fun D ↦
        hmem _ (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, D, rfl⟩)))⟩⟩
  have hVC (a : A) : IsDiagramChunk S (C.obj a) (· ∈ V : ObjectProperty 𝒜) :=
    ⟨hVc, ⟨fun n ↦ ⟨(fanC a n).restrictOfMem S le_top fun D x ↦
        hmem _ (Or.inr (Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨a, n, (D, x), rfl⟩))))⟩,
     fun n ↦ ⟨(cofanC a n).restrictOfMem S le_top fun D x ↦
        hmem _ (Or.inr (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨a, n, (D, x), rfl⟩))))⟩⟩⟩
  have hVC' (a : A) : IsDiagramChunk S (C'.obj a) (· ∈ V : ObjectProperty 𝒜) :=
    ⟨hVc, ⟨fun n ↦ ⟨(fanC' a n).restrictOfMem S le_top fun D x ↦
        hmem _ (Or.inr (Or.inr (Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨a, n, (D, x), rfl⟩)))))⟩,
     fun n ↦ ⟨(cofanC' a n).restrictOfMem S le_top fun D x ↦
        hmem _ (Or.inr (Or.inr (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨a, n, (D, x), rfl⟩)))))⟩⟩⟩
  have hVKan (a : A) : IsKanClosedFor (S := S) (𝒜 := 𝒜) (f.app a) (· ∈ V : ObjectProperty 𝒜) := by
    intro X
    let fac := fibRep a X.obj
    have hZmem : diagramsIn S (C.obj a) (· ∈ V) fac.Z := fun x ↦
      hmem _ (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨a, ⟨(⟨X.obj, X.property.1⟩, x), rfl⟩⟩))))
    let : IsCofibrant X.obj := X.property.2.1
    let q := extensionLeft_isQuillen_projective T R (f.app a)
      (hP' a).fibrations_eq (hP a).fibrations_eq
      (hP' a).weakEquivalences_eq (hP a).weakEquivalences_eq
    have : IsCofibrant ((extensionLeft T R (f.app a)).obj X.obj) := q.isCofibrant_obj X.obj
    have : Cofibration fac.i := (cofibration_iff _).2 fac.hi.1
    have hZcof : IsCofibrant fac.Z := isCofibrant_of_cofibration fac.i
    have hZfib : IsFibrant fac.Z := by
      rw [isFibrant_iff, show terminal.from fac.Z = fac.p from terminal.hom_ext _ _, fibration_iff]
      exact fac.hp
    refine ⟨⟨fac.Z, hZmem, hZcof, hZfib⟩, ?_⟩
    have hQE := RestrictionEquivalence.extensionLeft_weakEquivalenceCriterion T R hS hT I J hI hJ
      (f.app a) (hf a) (hP' a).cofibrations_eq (hP a).cofibrations_eq
      (hP' a).fibrations_eq (hP a).fibrations_eq
      (hP' a).weakEquivalences_eq (hP a).weakEquivalences_eq
    let j := (extensionLeftAdjunction T R (f.app a)).homEquiv X.obj fac.Z fac.i
    have hj : WeakEquivalence j := (hQE X.obj fac.Z j).2 (by
      change WeakEquivalence (((extensionLeftAdjunction T R (f.app a)).homEquiv X.obj fac.Z).symm
        ((extensionLeftAdjunction T R (f.app a)).homEquiv X.obj fac.Z fac.i))
      rw [Equiv.symm_apply_apply]
      exact (weakEquivalence_iff _).2 fac.hi.2)
    have hwe : weakEquivalences (EnrichedFunctorCategory S (C'.obj a) 𝒜) j :=
      (weakEquivalence_iff _).1 hj
    exact ⟨(Localization.isoOfHom _ _ j hwe).symm⟩
  exact ⟨⟨(· ∈ V), hVs, hVc, hVC, hVC', hVKan⟩, fun Y hY ↦ hUV hY⟩

omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
/-- Every object of `𝒜` lies in a Kan-closed simultaneous chunk. -/
theorem KanClosedChunk.exists_mem (hS : IsExcellentModelCategory S)
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    (hP' : ∀ a, IsProjectiveModel S (C'.obj a) 𝒜)
    (hf : ∀ a, enrichedWeakEquivalences S (f.app a)) (X : 𝒜) :
    ∃ V : KanClosedChunk 𝒜 C C' f, V.1 X := by
  obtain ⟨V, hV⟩ := KanClosedChunk.exists_le hS hA hAe hP hP' hf
    (.ofObj fun _ : PUnit.{w + 1} ↦ X)
  exact ⟨V, hV _ ⟨PUnit.unit⟩⟩

omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
/-- The Kan-closed simultaneous chunks form a `κ`-filtered poset for every regular cardinal `κ`. -/
theorem isCardinalFiltered_kanClosedChunk (hS : IsExcellentModelCategory S)
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    (hP' : ∀ a, IsProjectiveModel S (C'.obj a) 𝒜)
    (hf : ∀ a, enrichedWeakEquivalences S (f.app a))
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalFiltered (KanClosedChunk 𝒜 C C' f) κ where
  nonempty_cocone {D} _ F hD := by
    have : Small.{w} D :=
      (hD.of_injective (fun d : D ↦ Arrow.mk (𝟙 d)) fun d d' h ↦
        congrArg Comma.left h).small
    obtain ⟨V, hV⟩ := KanClosedChunk.exists_le hS hA hAe hP hP' hf (⨆ d, (F.obj d).1)
    exact ⟨{ pt := V
             ι := { app d := homOfLE ((le_iSup (fun d ↦ (F.obj d).1) d).trans hV) } }⟩

end KanClosed

/-! ### Unconditional HTT Corollary A.3.6.18 below the universe enlargement -/

section UnconditionalCorollary

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

/-- **HTT Corollary A.3.6.18 without cofibrancy of `C_a`, below the universe enlargement**
(printed p. 905; Hub `#3707`). Let `S` be an excellent model category whose monoidal structure is
the Cartesian product, `𝒜` a combinatorial `S`-enriched model category, `A` a partially ordered set
with a largest element and `C : A ⥤ Cat_S` a diagram of small `S`-enriched categories (not assumed
cofibrant), each `𝒜^{C_a}` with its projective model structure, exhibiting `C_⊤` as a homotopy
colimit of its restriction to `A₀ = A \ {⊤}`.

Then there is a regular cardinal `κ₀`, depending only on `A` and `S`, and a cofinal subposet
`𝒦 : ObjectProperty (IndexChunk 𝒜 C)` of simultaneous chunks, such that for every regular
`κ ≥ κ₀`:

* `𝒦` is a `κ`-filtered poset,
* every simultaneous chunk (hence every small full subcategory and every object of `𝒜`) lies in
  some `U ∈ 𝒦`,
* for every `U ∈ 𝒦`, `{U_f^{C_a}[W_a⁻¹]}` exhibits `U_f^{C_⊤}[W_⊤⁻¹]` as a homotopy limit of its
  restriction to `A₀`,
* for every small `κ`-filtered family `D : J ⥤ 𝒦.FullSubcategory`, the colimit of the localized
  diagrams `j ↦ { (D j)_f^{C_a}[W_a⁻¹] }` exhibits its value at `⊤` as a homotopy limit of its
  restriction to `A₀`. -/
theorem IsExcellentModelCategory.localizedChunkLimits_unconditional
    (hS : IsExcellentModelCategory S)
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
    ∃ (κ₀ : Cardinal.{w}) (𝒦 : ObjectProperty (IndexChunk 𝒜 C)),
      (∀ U : IndexChunk 𝒜 C, ∃ V : IndexChunk 𝒜 C, 𝒦 V ∧ U ≤ V) ∧
      (∀ X : 𝒜, ∃ V : IndexChunk 𝒜 C, 𝒦 V ∧ V.1 X) ∧
      (∀ V : IndexChunk 𝒜 C, 𝒦 V →
        IsHomotopyLimit (topCone (chunkLocalizationDiagram hAe V.1 i C hP))) ∧
      ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
        IsCardinalFiltered 𝒦.FullSubcategory κ ∧
        ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ]
          (D : J ⥤ 𝒦.FullSubcategory)
          (c : Cocone (D ⋙ 𝒦.ι ⋙
            chunkLocalizationFunctor hAe i C hP Subtype.val (fun _ _ h ↦ h))),
          IsColimit c → IsHomotopyLimit (topCone c.pt) := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  let := hS.hasColimitsOfSize_enrichedCat
  obtain ⟨I, G, hIs, hGs, hI, hG⟩ := hS.enrichedModel_exists_rlpGenerators
  let := hIs
  let := hGs
  -- Step 1: Projectively cofibrant replacement `f : C' ⟶ C`.
  obtain ⟨C', f, hcof', hf_we, hiff⟩ := exists_cofibrantReplacement_indexDiagram hI hG C
  have hb' : IsHomotopyColimit (topCocone C') := hiff.2 hb
  have hf : ∀ a, enrichedWeakEquivalences S (f.app a) := fun a ↦
    hS.enrichedModel_weakEquivalences ▸ (weakEquivalence_iff _).1 (hf_we a)
  -- Projective model structures on `𝒜^{C'_a}`.
  choose M' hMc' hMw' hMf' _ using fun a ↦
    exists_projectiveEnrichedDiagramModel_of_combinatorial (C := C'.obj a) hS.allCofibrant hA hAe
  let _ : ∀ a, ModelCategory (EnrichedFunctorCategory S (C'.obj a) 𝒜) := M'
  have hP' : ∀ a, IsProjectiveModel S (C'.obj a) 𝒜 := fun a ↦ ⟨hMc' a, hMw' a, hMf' a⟩
  -- Step 2: Stability cardinal `κ₀` from `exists_isHomotopyLimit_topCone_stable`.
  obtain ⟨κ₀, hstab⟩ := exists_isHomotopyLimit_topCone_stable I G hI hG A
  -- Step 3: Define the cofinal subposet `𝒦` of Kan-closed simultaneous chunks.
  let 𝒦 : ObjectProperty (IndexChunk 𝒜 C) := fun U ↦
    (∀ a, IsDiagramChunk S (C'.obj a) U.1) ∧
    (∀ a, IsKanClosedFor (S := S) (𝒜 := 𝒜) (f.app a) U.1)
  have hlim : ∀ V : IndexChunk 𝒜 C, 𝒦 V →
      IsHomotopyLimit (topCone (chunkLocalizationDiagram hAe V.1 i C hP)) := by
    intro V hV
    have h16 : IsHomotopyLimit (topCone (chunkLocalizationDiagram hAe V.1 i C' hP')) :=
      hS.isHomotopyLimit_chunkLocalizationDiagram hA hAe C' hP' V.1
        (fun a ↦ ⟨hcof' a, hV.1 a⟩) hb' i e he hi hwe
    exact (isHomotopyLimit_topCone_iff hI hG (chunkLocalizationComparison hAe i V.1 f hP hP')
      (fun a ↦ weakEquivalence_chunkRestrictionLocalization hAe i hS hA V.1 (hP' a.unop)
        (hP a.unop) (f.app a.unop) (hf a.unop) (hV.1 a.unop) (V.isDiagramChunk a.unop)
        (hV.2 a.unop) e he hi hwe)).2 h16
  have hcofinal : ∀ U : IndexChunk 𝒜 C, ∃ V : IndexChunk 𝒜 C, 𝒦 V ∧ U ≤ V := by
    intro U
    obtain ⟨W, hUW⟩ := KanClosedChunk.exists_le hS hA hAe hP hP' hf U.1
    exact ⟨⟨W.1, W.2.1, W.2.2.1, W.2.2.2.1⟩, ⟨W.2.2.2.2.1, W.2.2.2.2.2⟩, hUW⟩
  have hexhaust : ∀ X : 𝒜, ∃ V : IndexChunk 𝒜 C, 𝒦 V ∧ V.1 X := by
    intro X
    obtain ⟨W, hWX⟩ := KanClosedChunk.exists_mem hS hA hAe hP hP' hf X
    exact ⟨⟨W.1, W.2.1, W.2.2.1, W.2.2.2.1⟩, ⟨W.2.2.2.2.1, W.2.2.2.2.2⟩, hWX⟩
  refine ⟨κ₀, 𝒦, hcofinal, hexhaust, hlim, fun κ _ hκ ↦ ⟨?_, ?_⟩⟩
  · refine ⟨fun {D} _ F hD ↦ ?_⟩
    have : Small.{w} D :=
      (hD.of_injective (fun d : D ↦ Arrow.mk (𝟙 d)) fun d d' h ↦
        congrArg Comma.left h).small
    obtain ⟨W, hW⟩ := KanClosedChunk.exists_le hS hA hAe hP hP' hf (⨆ d, (F.obj d).obj.1)
    let V : 𝒦.FullSubcategory :=
      ⟨⟨W.1, W.2.1, W.2.2.1, W.2.2.2.1⟩, ⟨W.2.2.2.2.1, W.2.2.2.2.2⟩⟩
    exact ⟨{ pt := V
             ι := { app := fun d ↦
               ObjectProperty.homMk (homOfLE ((le_iSup (fun d ↦ (F.obj d).obj.1) d).trans hW)) } }⟩
  · intro J _ _ D c hc
    exact (hstab κ hκ J).2 _ c hc (fun j ↦ hlim (D.obj j).obj (D.obj j).property)

end UnconditionalCorollary

end

end HigherToposTheory.EnrichedModel
