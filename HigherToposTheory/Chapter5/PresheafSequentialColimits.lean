module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter2.FiberInitialSections
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.InfinityColimitComparison
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryVertex
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Sequential colimits in presheaves

The constant-family case of
[HTT Proposition 5.1.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=336)
(April 9, 2017, printed pp. 318–319) gives colimits and their pointwise
criterion in functor quasicategories, as in Corollary 5.1.2.3. The fat
undercategory represents sections of the parametrized fat undercategory.
Fiberwise initial sections, transported back along this isomorphism and
the thin-to-fat comparison, are actual colimit cones.

For small-space values, the indexing simplicial set need only be
degreewise small in the value universe. In particular, sequential
colimits supply the presheaf input to the fully faithful enlargement in
the proof of Proposition 4.4.5.20.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open ParametrizedFatUndercategory

noncomputable section

variable {K S D A B : SSet.{u}}

private theorem sectionHomComparison_precomp (q : K ⟶ (ihom S).obj D)
    (f : A ⟶ B) (a : B ⟶ fatUndercategory q) :
    sectionSpaceHomComparison q A (f ≫ a) = f ≫ sectionSpaceHomComparison q B a := by
  apply (sectionSpaceHomEquiv _ _ A).injective
  apply Subtype.ext
  rw [sectionSpaceHomComparison_family,
    LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
    sectionSpaceHomComparison_family, sectionHomEquiv_precomp]
  have h : (β_ S A).hom ≫ f ▷ S = (S ◁ f) ≫ (β_ S B).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simp only [Over.comp_left, constantShapeMap_left, ← Category.assoc, h]

/-- The fat undercategory of a diagram in a functor simplicial set represents
the sections of the corresponding parametrized fat undercategory. -/
def functorFatUndercategorySectionIso (q : K ⟶ (ihom S).obj D) :
    fatUndercategory q ≅ sectionSpace (obj (parameterHomEquiv S K D q)).hom (𝟙 S) where
  hom := sectionSpaceHomComparison q _ (𝟙 _)
  inv := (sectionSpaceHomComparison q _).symm (𝟙 _)
  hom_inv_id := by
    apply (sectionSpaceHomComparison q _).injective
    rw [sectionHomComparison_precomp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sectionHomComparison_precomp, Category.comp_id, Equiv.apply_symm_apply]

private theorem comp_functorFatUndercategorySectionIso_hom (q : K ⟶ (ihom S).obj D)
    (a : A ⟶ fatUndercategory q) :
    a ≫ (functorFatUndercategorySectionIso q).hom = sectionSpaceHomComparison q A a := by
  change a ≫ sectionSpaceHomComparison q _ (𝟙 _) = _
  rw [← sectionHomComparison_precomp, Category.comp_id]

private theorem constantShapeDiagramAtVertex_parameterHomEquiv
    (q : K ⟶ (ihom S).obj D) (s : S _⦋0⦌) :
    constantShapeDiagramAtVertex (parameterHomEquiv S K D q) (SSet.const s) =
      q ≫ evalAtVertex s D := by
  rw [constantShapeDiagramAtVertex_eq, parameterHomEquiv_left_fst, comp_evalAtVertex,
    ← Category.assoc]
  congr 1

private abbrev fatConeSection (q : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q) :
    S ⟶ (obj (parameterHomEquiv S K D q)).left :=
  lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫ (sectionHomEquiv q Δ[0] a).left

private theorem fatConeSection_comp (q : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q) :
    fatConeSection q a ≫ (obj (parameterHomEquiv S K D q)).hom = 𝟙 S := by
  rw [Category.assoc, Over.w]
  exact lift_snd _ _

private theorem functorFatUndercategorySectionIso_vertex (q : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q) :
    (functorFatUndercategorySectionIso q).hom.app (op ⦋0⦌) (SSet.yonedaEquiv a) =
      sectionVertex _ (fatConeSection q a) (fatConeSection_comp q a) := by
  rw [← SSet.yonedaEquiv_comp, comp_functorFatUndercategorySectionIso_hom]
  unfold sectionVertex
  congr 1
  apply (sectionSpaceHomEquiv _ _ _).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [sectionSpaceHomComparison_family]
  change (β_ S (Δ[0] : SSet.{u})).hom ≫ (sectionHomEquiv q Δ[0] a).left =
    fst S Δ[0] ≫ fatConeSection q a
  have h : (β_ S (Δ[0] : SSet.{u})).hom =
      fst S Δ[0] ≫ lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [h, Category.assoc]

open PointwiseKanExtension in
private theorem fatConeSection_fiberCone (q : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q) {T : SSet.{u}}
    (j : T ⟶ S) (t : (Δ[0] : SSet.{u}) ⟶ T) :
    let p := parameterHomEquiv S K D q
    ∃ v : (Δ[0] : SSet.{u}) ⟶ pullback (obj p).hom (t ≫ j),
      v ≫ pullback.fst (obj p).hom (t ≫ j) = (t ≫ j) ≫ fatConeSection q a ∧
      (fatUndercategoryHomEquiv (constantShapeDiagramAtVertex p (t ≫ j)) Δ[0]
        (v ≫ (constantShapeVertexUndercategoryIso p (t ≫ j)).hom)).val =
        constantShapeDiagramAtVertex (parameterHomEquiv S (fatJoin K Δ[0]) D
          (fatUndercategoryHomEquiv q Δ[0] a).val) (t ≫ j) := by
  dsimp only
  refine ⟨sectionProbeVertexInFiber q j
    (a ≫ fatUndercategoryPostcomp q ((pre j).app D)) (𝟙 Δ[0]) t, ?_, ?_⟩
  · rw [sectionProbeVertexInFiber_fst, sectionHomEquivOver_restrict]
    simp only [Over.comp_left, probeRestriction_left, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  · rw [sectionHomEquivOver_vertexCone, Category.id_comp, fatUndercategoryHomEquiv_postcomp,
      constantShapeDiagramAtVertex_parameterHomEquiv_restrict]

private theorem fatConeSection_fiberVertex (q : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q) (s : S _⦋0⦌) :
    let p := parameterHomEquiv S K D q
    let z := (fatConeSection q a).app (op ⦋0⦌) s
    let hz : (obj p).hom.app (op ⦋0⦌) z = s :=
      ConcreteCategory.congr_hom (congr_app (fatConeSection_comp q a) (op ⦋0⦌)) s
    (fatUndercategoryVertexEquiv (constantShapeDiagramAtVertex p (SSet.const s))
      ((constantShapeVertexUndercategoryIso p (SSet.const s)).hom.app (op ⦋0⦌)
        (strictFiberVertex (obj p).hom z hz))).val =
      (fatUndercategoryHomEquiv q Δ[0] a).val ≫ evalAtVertex s D := by
  let p := parameterHomEquiv S K D q
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let P (w : (Δ[0] : SSet.{u}) ⟶ S) :=
    ∃ v : (Δ[0] : SSet.{u}) ⟶ pullback (obj p).hom w,
      v ≫ pullback.fst (obj p).hom w = w ≫ fatConeSection q a ∧
        (fatUndercategoryHomEquiv (constantShapeDiagramAtVertex p w) Δ[0]
          (v ≫ (constantShapeVertexUndercategoryIso p w).hom)).val =
          (fatUndercategoryHomEquiv q Δ[0] a).val ≫ evalAtVertex s D
  have hw : P (t ≫ 𝟙 S) := by
    obtain ⟨v, hv, hc⟩ := fatConeSection_fiberCone q a (𝟙 S) t
    refine ⟨v, hv, hc.trans ?_⟩
    rw [Category.comp_id]
    exact constantShapeDiagramAtVertex_parameterHomEquiv _ s
  obtain ⟨v, hv, hc⟩ : P t := (Category.comp_id t) ▸ hw
  dsimp only
  have he : strictFiberVertex (obj p).hom ((fatConeSection q a).app (op ⦋0⦌) s)
      (ConcreteCategory.congr_hom (congr_app (fatConeSection_comp q a) (op ⦋0⦌)) s) =
      SSet.yonedaEquiv v := by
    let : Mono t := stdSimplex.isTerminalObj₀.mono_from _
    apply (mono_iff_injective ((pullback.fst (obj p).hom t).app (op ⦋0⦌))).1 inferInstance
    rw [strictFiberVertex_fst, ← SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  rw [he]
  simpa only [fatUndercategoryVertexEquiv, Equiv.trans_apply, ← SSet.yonedaEquiv_comp,
    Equiv.symm_apply_apply] using hc

private theorem exists_initial_functorDiagram_fiber [D.Quasicategory]
    (q : K ⟶ (ihom S).obj D)
    (h : ∀ s : S _⦋0⦌, ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = q ≫ evalAtVertex s D ∧ IsColimitDiagram c)
    (s : S _⦋0⦌) :
    ∃ a : (pullback (obj (parameterHomEquiv S K D q)).hom
      (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌, SimplicialMap.IsHInitial a := by
  let p := parameterHomEquiv S K D q
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let e := constantShapeVertexUndercategoryIso p t
  obtain ⟨c, hc, hcolim⟩ := h s
  have heval : simplicialRightConeDiagram.app K ≫ c = constantShapeDiagramAtVertex p t :=
    hc.trans (constantShapeDiagramAtVertex_parameterHomEquiv q s).symm
  let a := (simplicialUndercategoryVertexEquiv (constantShapeDiagramAtVertex p t)).symm ⟨c, heval⟩
  have ha : IsInfinityColimit (constantShapeDiagramAtVertex p t) a :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [a, Equiv.apply_symm_apply] using hcolim)
  have hb := (isHInitial_fatUndercategoryComparison_iff _ a).2
    ((isInfinityColimit_iff_isHInitial _ _).1 ha)
  exact ⟨_, (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) _).2 hb⟩

private theorem isFiberInitial_fatConeSection_iff [D.Quasicategory]
    (q : K ⟶ (ihom S).obj D) (c : simplicialRightCone K ⟶ (ihom S).obj D)
    (hc : simplicialRightConeDiagram.app K ≫ c = q)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q)
    (ha : (fatUndercategoryHomEquiv q Δ[0] a).val = fatJoinComparison K Δ[0] ≫ c)
    (s : S _⦋0⦌) :
    IsFiberInitial (obj (parameterHomEquiv S K D q)).hom
      ((fatConeSection q a).app (op ⦋0⦌) s) ↔ IsColimitDiagram (c ≫ evalAtVertex s D) := by
  change simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom S).obj D at c
  change simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = q at hc
  let p := parameterHomEquiv S K D q
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let z := (fatConeSection q a).app (op ⦋0⦌) s
  have hz : (obj p).hom.app (op ⦋0⦌) z = s :=
    ConcreteCategory.congr_hom (congr_app (fatConeSection_comp q a) (op ⦋0⦌)) s
  let v := strictFiberVertex (obj p).hom z hz
  let e := constantShapeVertexUndercategoryIso p t
  let d := constantShapeDiagramAtVertex p t
  let w := (simplicialUndercategoryVertexEquiv d).symm
    ⟨c ≫ evalAtVertex s D, by
      rw [← Category.assoc, hc]
      exact (constantShapeDiagramAtVertex_parameterHomEquiv q s).symm⟩
  have hw : (simplicialUndercategoryVertexEquiv d w).val = c ≫ evalAtVertex s D :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcone : e.hom.app (op ⦋0⦌) v = (fatUndercategoryComparison d).app (op ⦋0⦌) w := by
    apply (fatUndercategoryVertexEquiv d).injective
    apply Subtype.ext
    change (fatUndercategoryVertexEquiv d (e.hom.app (op ⦋0⦌) v)).val = _
    rw [fatUndercategoryVertexEquiv_comparison, hw, ← Category.assoc]
    exact (fatConeSection_fiberVertex q a s).trans (congrArg (· ≫ evalAtVertex s D) ha)
  let : InnerFibration (obj p).hom := (isCartesianFibration_parametrizedProductProjection K p).innerFibration
  let : (pullback (obj p).hom t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (obj p).hom t)
  calc
    _ ↔ SimplicialMap.IsHInitial v :=
      (isFiberInitial_iff _ hz).trans (SimplicialMap.isHInitial_iff_isInitial v).symm
    _ ↔ SimplicialMap.IsHInitial (e.hom.app (op ⦋0⦌) v) :=
      (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) v).symm
    _ ↔ SimplicialMap.IsHInitial w := hcone ▸ isHInitial_fatUndercategoryComparison_iff d w
    _ ↔ IsColimitDiagram (c ≫ evalAtVertex s D) := hw ▸
      (isInfinityColimit_iff_isHInitial d w).symm.trans (isInfinityColimit_iff_isColimitDiagram d w)

/-- Constant-family form of HTT Proposition 5.1.2.2(2). When all evaluated
diagrams admit colimits, a cone in the functor quasicategory is a colimit
diagram exactly when all of its evaluations are colimit diagrams. -/
theorem isColimitDiagram_functorSimplicialSet_iff [D.Quasicategory]
    (c : simplicialRightCone K ⟶ functorSimplicialSet S D)
    (h : ∀ s : S _⦋0⦌, ∃ c' : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c' =
        (simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex s D ∧ IsColimitDiagram c') :
    IsColimitDiagram c ↔ ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s D) := by
  change simplicialRightCone K ⟶ (ihom S).obj D at c
  let q : K ⟶ (ihom S).obj D := simplicialRightConeDiagram.app K ≫ c
  let p := parameterHomEquiv S K D q
  let hp := isCartesianFibration_parametrizedProductProjection K p
  let v := (simplicialUndercategoryVertexEquiv q).symm ⟨c, rfl⟩
  let w := (fatUndercategoryComparison q).app (op ⦋0⦌) v
  let a := SSet.yonedaEquiv.symm w
  have hcone : (fatUndercategoryHomEquiv q Δ[0] a).val = fatJoinComparison K Δ[0] ≫ c := by
    change (fatUndercategoryVertexEquiv q w).val = _
    rw [fatUndercategoryVertexEquiv_comparison]
    simp only [v, Equiv.apply_symm_apply]
  have hv : (simplicialUndercategoryVertexEquiv q v).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  calc
    IsColimitDiagram c ↔ SimplicialMap.IsHInitial v := by
      rw [← hv, ← isInfinityColimit_iff_isColimitDiagram, isInfinityColimit_iff_isHInitial]
    _ ↔ SimplicialMap.IsHInitial (SSet.yonedaEquiv a) := by
      simpa only [a, Equiv.apply_symm_apply] using (isHInitial_fatUndercategoryComparison_iff q v).symm
    _ ↔ SimplicialMap.IsHInitial (sectionVertex _ (fatConeSection q a) (fatConeSection_comp q a)) := by
      rw [← functorFatUndercategorySectionIso_vertex,
        SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso (functorFatUndercategorySectionIso q).hom)]
    _ ↔ ∀ s, IsFiberInitial (obj p).hom ((fatConeSection q a).app (op ⦋0⦌) s) :=
      (hp.isHInitial_sectionVertex_iff (exists_initial_functorDiagram_fiber q h) _ _).trans
        (exists_factor_fiberInitial_iff _ _)
    _ ↔ _ := forall_congr' (isFiberInitial_fatConeSection_iff q c rfl a hcone)

/-- If all evaluations of a diagram admit colimits, the original diagram in
the functor quasicategory admits a colimit. The cone restricts strictly to
the given diagram. -/
theorem exists_colimitDiagram_functorSimplicialSet [D.Quasicategory]
    (q : K ⟶ functorSimplicialSet S D)
    (h : ∀ s : S _⦋0⦌, ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = q ≫ evalAtVertex s D ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ functorSimplicialSet S D,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c := by
  let p := parameterHomEquiv S K D q
  let hp := isCartesianFibration_parametrizedProductProjection K p
  have hfib := exists_initial_functorDiagram_fiber q h
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations
    (hp.trivialKanFibrations_fiberInitialProjection hfib)
  let a := r ≫ (fiberInitialSubcomplex (obj p).hom).ι
  have ha : a ≫ (obj p).hom = 𝟙 S := hr
  have hinit := (hp.isHInitial_sectionVertex_iff hfib a ha).2 ⟨r, rfl⟩
  let e := functorFatUndercategorySectionIso q
  have hfat := (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) _).2 hinit
  let : (functorSimplicialSet S D).Quasicategory := functorSimplicialSet_quasicategory S D
  obtain ⟨v, hv⟩ := (exists_isHInitial_simplicialUndercategory_iff q).2 ⟨_, hfat⟩
  exact ⟨_, (simplicialUndercategoryVertexEquiv q v).property,
    (isInfinityColimit_iff_isColimitDiagram _ _).1 ((isInfinityColimit_iff_isHInitial _ _).2 hv)⟩

/-- Functors into small spaces admit all colimits of degreewise-small shape,
even if their domain is large. -/
theorem exists_colimitDiagram_functorSpaces {K S : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : K ⟶ functorSimplicialSet S spaces.{u}) :
    ∃ c : simplicialRightCone K ⟶ functorSimplicialSet S spaces.{u},
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c :=
  exists_colimitDiagram_functorSimplicialSet q
    (fun s ↦ exists_colimitDiagram_spaces (q ≫ evalAtVertex s spaces.{u}))

/-- Evaluation detects and preserves colimit cones of degreewise-small shape
in functor quasicategories with small-space values. -/
theorem isColimitDiagram_functorSpaces_iff {K S : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ functorSimplicialSet S spaces.{u}) :
    IsColimitDiagram c ↔ ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex s spaces.{u}) :=
  isColimitDiagram_functorSimplicialSet_iff c
    (fun s ↦ exists_colimitDiagram_spaces (K := K) ((simplicialRightConeDiagram.app K ≫ c) ≫
      evalAtVertex s spaces.{u}))

/-- Each degree of the nerve of the lifted natural number order is small
in any universe, since a simplex is determined by its finite vertex list. -/
theorem small_nerve_uliftNat : FunctorToTypes.Small.{u} (nerve (ULift.{v} ℕ)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (ULift.{v} ℕ) n)
    apply small_of_injective.{u} (f := fun (x : ComposableArrows (ULift.{v} ℕ) n) (i : Fin (n + 1)) ↦
      (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

/-- Small-space-valued presheaves admit sequential colimits on any base in
the universe of the quasicategory of small spaces. -/
theorem exists_sequentialColimit_presheavesWith {C : SSet.{u + 1}}
    (q : nerve (ULift.{u + 1} ℕ) ⟶ presheavesWith.{u + 1, u + 1} spaces.{u} C) :
    ∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        presheavesWith.{u + 1, u + 1} spaces.{u} C,
      simplicialRightConeDiagram.app _ ≫ c = q ∧ IsColimitDiagram c := by
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := small_nerve_uliftNat
  exact exists_colimitDiagram_functorSpaces q

/-- Every original sequential diagram of Book presheaves on C extends to a
colimit diagram. The presheaves take values in spaces of the universe of C. -/
theorem exists_sequentialColimit_presheaves {C : SSet.{u}}
    (q : nerve (ULift.{u + 1} ℕ) ⟶ presheaves C) :
    ∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶ presheaves C,
      simplicialRightConeDiagram.app _ ≫ c = q ∧ IsColimitDiagram c := by
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := small_nerve_uliftNat
  exact exists_colimitDiagram_functorSpaces q

end

end HigherToposTheory
