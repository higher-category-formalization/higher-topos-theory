module

public import HigherToposTheory.Chapter3.CatInfinityLimitDetection
public import HigherToposTheory.Chapter3.SmallUniversalCartesianPullback
public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter3.LeftCofinalCartesianBaseChange
public import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import Mathlib.CategoryTheory.Localization.Predicate
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import all HigherToposTheory.Chapter3.MarkedMappingOverPoint
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter3.MarkedDerivedUnit

/-!
# Colimits in `Cat∞` as total spaces of classified Cartesian fibrations (HTT Corollary 3.3.4.3)

[HTT Corollary 3.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237)
(April 9, 2017, printed p. 219). Let `p : Kᵒᵖ ⟶ Cat∞` be a diagram classifying a Cartesian
fibration `X ⟶ K`. Then there is a natural isomorphism `colim(p) ≃ X♮` in the homotopy
category `hCat∞`.

In this library a diagram `Kᵒᵖ ⟶ Cat∞` is a map `χ₀ : K↑ ⟶ Cat∞ᵒᵖ` on the universe lift
of `K` (Definition 3.3.2.2, `ClassifiesCartesianFibration`), and a colimit `p̄` of `p` is a map
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` that is a limit diagram in `Cat∞ᵒᵖ` (`ClassifierLeftConeIsLimit χ`)
and restricts to `χ₀` on `K↑` (up to homotopy). The value of `χ` at the cone point is the
small quasicategory `classifierLeftConeApex χ`, and `colim(p)` is this quasicategory with its
natural marking, the model object `CatInfinityMarkedModel.markedValue` of `Cat∞`. The
homotopy category `hCat∞` is identified with the homotopy category of `Set⁺_Δ`, i.e. the
localization of marked simplicial sets at the Cartesian equivalences over the point
(`MarkedSSet.absoluteCartesianEquivalences`); in it the non-fibrant object `X♮`
(Warning 3.3.4.4) also lives.

## Main results

- `exists_small_classifiesCartesianFibration`: every functor `χ : S↑ ⟶ Cat∞ᵒᵖ` on a small
  simplicial set classifies a small Cartesian fibration over `S` (the strict pullback of the
  universal fibration is degreewise small, Remark 3.3.2.1); this is the step
  "`p̄` classifies a Cartesian fibration `X̄ ⟶ K◁`" of the printed proof.
- `leftConeApexBaseIso`, `leftConeApexBaseIso_hom_comp`, `leftConeApexBaseIso_naturality`:
  for a Cartesian fibration `X̄ ⟶ K◁` satisfying condition (3) of Proposition 3.3.4.2, the
  isomorphism `X̄_v♮ ≅ (X̄ ×_{K◁} K)♮` in the homotopy category of `Set⁺_Δ` given by the two
  inclusions into `X̄♮`, and its naturality in maps of Cartesian fibrations over `K◁`.
- `classifiedColimitApexIso` (**HTT Corollary 3.3.4.3**, the canonical isomorphism): for the
  data of the printed proof (`X̄ ⟶ K◁` classified by `χ`, an equivalence `colim(p) ≃ X̄_v`, and a
  Cartesian equivalence `X♮ ≃ (X̄ ×_{K◁} K)♮`), the isomorphism `colim(p)♮ ≅ X♮`, with
  `classifiedColimitApexIso_hom_comp` identifying its cospan legs with the inclusions into
  `X̄♮`, `classifiedColimitApexIso_naturality` its naturality in `X`, and
  `classifiedColimitApexIso_eq_of_map` its invariance along maps of the chosen `X̄` over `K◁`.
- `exists_classifiedColimitApexIso_data`: these data exist whenever `χ` restricts to a
  classifier of `X ⟶ K`.
- `exists_cospan_classifiedColimitApex`: the printed proof. The value of `χ` at the cone point
  `v` is equivalent to the fiber `X̄_v`, and the inclusions `X̄_v♮ ⊆ X̄♮ ⊇ X♮` are Cartesian
  equivalences by Lemma 3.3.4.1 and Proposition 3.3.4.2; the given `X` is compared with
  `X̄ ×_{K◁} K` since both are classified by `χ₀`.
- `nonempty_iso_classifiedColimitApex` (**HTT Corollary 3.3.4.3**, existence form): the
  resulting isomorphism `colim(p) ≅ X♮` in the homotopy category of `Set⁺_Δ`.

Naturality is stated, as for HTT Corollaries 3.3.3.2 and 3.3.4.6, in maps of classified
fibrations (over `K` and over `K◁`), not in maps of diagrams `p ⟶ p'`.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Universe lifts of Cartesian fibrations -/

section UniverseLift

/-- The one-step universe lift reflects inner fibrations. -/
theorem innerFibration_of_uliftFunctor_map {E S : SSet.{u}} (p : E ⟶ S)
    [InnerFibration ((SSet.uliftFunctor.{u + 1, u}).map p)] : InnerFibration p := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  apply (innerFibration_iff p).2
  intro A B i hi
  simp only [innerHornInclusions_eq_iSup, iSup_iff] at hi
  obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hi
  let e : Arrow.mk (L.map (horn.{u} (n + 2) k).ι) ≅ Arrow.mk (horn.{u + 1} (n + 2) k).ι :=
    Arrow.isoMk (uliftHornIso.{u, u + 1} (n + 2) k) (uliftStdIso.{u, u + 1} ⦋n + 2⦌)
      (uliftHornIso_ι (n + 2) k).symm
  have h := (HasLiftingProperty.iff_of_arrow_iso_left e (L.map p)).2
    (((innerFibration_iff (L.map p)).1 inferInstance) _
      (SSet.horn_ι_mem_innerHornInclusions hk0 hkn))
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l⟩ := (h.sq_hasLift (sq.map L)).exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_left
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_right

/-- The one-step universe lift reflects Cartesian fibrations. -/
theorem isCartesianFibration_of_uliftFunctor_map {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsCartesianFibration ((SSet.uliftFunctor.{u + 1, u}).map p)) :
    IsCartesianFibration p := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let : InnerFibration (L.map p) := hp.1
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ (0 : Fin 2)) := rfl
  refine ⟨innerFibration_of_uliftFunctor_map p, fun f y hy ↦ ?_⟩
  let f' : (Δ[1] : SSet.{u + 1}) ⟶ L.obj S := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map f
  let y' : (Δ[0] : SSet.{u + 1}) ⟶ L.obj E := (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map y
  have hy' : y' ≫ L.map p = stdSimplex.δ (0 : Fin 2) ≫ f' := by
    simp only [y', f', Category.assoc, ← L.map_comp, hy]
    rw [L.map_comp, ← Category.assoc, ← hδ, Category.assoc]
  obtain ⟨e', he'0, he'p, he'Cart⟩ := hp.2 f' y' hy'
  let e : (Δ[1] : SSet.{u}) ⟶ E := ff.preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ e')
  have he : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e = e' :=
    (congrArg ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ ·)
      (ff.map_preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ e'))).trans (Iso.inv_hom_id_assoc _ _)
  refine ⟨e, ?_, ?_, isCartesianEdge_of_uliftFunctor_map (he ▸ he'Cart)⟩
  · apply ff.map_injective
    apply (cancel_epi (uliftStdIso.{u, u + 1} ⦋0⦌).inv).1
    rw [L.map_comp, ← Category.assoc, ← hδ, Category.assoc, he, he'0]
  · apply ff.map_injective
    apply (cancel_epi (uliftStdIso.{u, u + 1} ⦋1⦌).inv).1
    rw [L.map_comp, ← Category.assoc, he, he'p]

/-- Equivalences of Cartesian fibrations descend along the one-step universe lift. -/
theorem CartesianFibrationsEquivalent.of_uliftFunctor_map {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S}
    (h : CartesianFibrationsEquivalent ((SSet.uliftFunctor.{u + 1, u}).map p)
      ((SSet.uliftFunctor.{u + 1, u}).map q)) :
    CartesianFibrationsEquivalent p q := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨F, hF, hFcart, hFcat⟩ := h
  let f : X ⟶ Y := ff.preimage F
  have hf : L.map f = F := ff.map_preimage F
  refine ⟨f, ff.map_injective (by rw [L.map_comp, hf, hF]), fun e he ↦ ?_, ?_⟩
  · apply isCartesianEdge_of_uliftFunctor_map
    have h' := hFcart _ (isCartesianEdge_uliftFunctor_map he)
    rwa [L.map_comp, hf, ← Category.assoc]
  · refine .of_categoricalEquivalences _ ((categoricalEquivalences_uliftFunctor_map_iff f).1 ?_)
    rw [hf]
    exact hFcat.categoricalEquivalences

/-- **Existence of small classified Cartesian fibrations.** Every functor
`χ : S↑ ⟶ Cat∞ᵒᵖ` on the universe lift of a small simplicial set `S` classifies (HTT
Definition 3.3.2.2) a Cartesian fibration `p : E ⟶ S` between small simplicial sets: the
strict pullback of the universal Cartesian fibration along `χ` is degreewise small (HTT
Remark 3.3.2.1, `small_ambientUniversalPullback`), so it is the universe lift of a small
Cartesian fibration. -/
theorem exists_small_classifiesCartesianFibration {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}) :
    ∃ (E : SSet.{u}) (p : E ⟶ S), ClassifiesCartesianFibration p χ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let q := ambientUniversalProjection.{u}.hom
  have hS : FunctorToTypes.Small.{u} (L.obj S) := IndAmbient.small_lift.{u, u + 1, u} S
  let : FunctorToTypes.Small.{u} (pullback q χ) := small_ambientUniversalPullback χ hS
  let E : SSet.{u} := FunctorToTypes.shrink.{u} (pullback q χ)
  let eE : L.obj E ≅ pullback q χ := IndAmbient.shrinkLiftIso.{u, u + 1} (pullback q χ)
  let p : E ⟶ S := fullyFaithfulSSetULift.preimage (eE.hom ≫ pullback.snd q χ)
  have hpL : L.map p = eE.hom ≫ pullback.snd q χ := fullyFaithfulSSetULift.map_preimage _
  have hsnd : IsCartesianFibration (pullback.snd q χ) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q χ)
      isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback eE.hom (L.map p) (pullback.snd q χ) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hpL, Category.comp_id]⟩
  have hpb' : IsPullback eE.inv (pullback.snd q χ) (L.map p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hpL, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  refine ⟨E, p, isCartesianFibration_of_uliftFunctor_map (isCartesianFibration_of_isPullback hpb hsnd),
    eE.hom, hpL.symm, fun e he ↦ isCartesianEdge_of_isPullback hpb' _ ?_,
    .of_isIso _⟩
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end UniverseLift

/-! ### Relative and absolute Cartesian equivalences -/

/-- A Cartesian equivalence in `(Set⁺_Δ)/S` is a Cartesian equivalence in `Set⁺_Δ`: push
forward along `S ⟶ Δ⁰` (`MarkedSSet.isCartesianEquivalence_overMap`). -/
theorem MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence {S : SSet.{u}}
    {A B : MarkedSSetOver S} {f : A ⟶ B} (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSSet.absoluteCartesianEquivalences f.left := by
  let g : S ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from S
  have h := MarkedSSet.isCartesianEquivalence_overMap g hf
  let F := Over.map (MarkedSSet.sharp.map g)
  let eA : MarkedSSet.overPointFunctor.obj A.left ≅ F.obj A :=
    Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let eB : MarkedSSet.overPointFunctor.obj B.left ≅ F.obj B :=
    Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  have comm : MarkedSSet.overPointFunctor.map f.left ≫ eB.hom = eA.hom ≫ F.map f :=
    Over.OverMorphism.ext (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      rw [Category.comp_id, Category.id_comp])
  let W := MarkedSSet.cartesianEquivalences (Δ[0] : SSet.{u})
  exact W.of_postcomp _ _ (MarkedSSet.isCartesianEquivalence_of_isIso eB.hom)
    (comm.symm ▸ W.comp_mem _ _ (MarkedSSet.isCartesianEquivalence_of_isIso eA.hom) h)

/-! ### Maps of naturally marked fibrations and their base changes -/

/-- A map `F : X ⟶ Y` taking `p`-Cartesian edges to `p'`-Cartesian edges, as a map of
naturally marked simplicial sets `X♮ ⟶ Y♮`. -/
@[expose, simps]
def MarkedSSet.naturalMap {X Y S : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
    (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p') (F : X ⟶ Y)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F)) :
    MarkedSSet.natural p hp ⟶ MarkedSSet.natural p' hp' where
  hom := F
  map_mem {e} he := hFc e he

/-- A map of pullbacks along `g` covering a map `F` of Cartesian fibrations that takes Cartesian
edges to Cartesian edges also takes Cartesian edges to Cartesian edges. -/
theorem isCartesianEdge_comp_pullbackLift {X Y S T : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
    (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p') (F : X ⟶ Y)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F))
    (g : T ⟶ S) (φ : pullback p g ⟶ pullback p' g)
    (hφ : φ ≫ pullback.fst p' g = pullback.fst p g ≫ F)
    (e : (Δ[1] : SSet.{u}) ⟶ pullback p g) (he : IsCartesianEdge (pullback.snd p g) e) :
    IsCartesianEdge (pullback.snd p' g) (e ≫ φ) := by
  have h1 := (MarkedSSet.mem_natural_baseChange_iff (IsPullback.of_hasPullback p g) hp e).1 he
  have h2 : IsCartesianEdge p' ((e ≫ pullback.fst p g) ≫ F) := hFc _ h1
  rw [Category.assoc, ← hφ, ← Category.assoc] at h2
  exact (MarkedSSet.mem_natural_baseChange_iff (IsPullback.of_hasPullback p' g) hp' _).2 h2

/-- For a map `F : X ⟶ Y` over `S` taking Cartesian edges to Cartesian edges, the induced map
`(X ×_S T)♮ ⟶ (Y ×_S T)♮` of base changes along `g : T ⟶ S`. -/
@[expose]
noncomputable def MarkedSSet.naturalPullbackMap {X Y S T : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
    (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p') (F : X ⟶ Y) (hF : F ≫ p' = p)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F))
    (g : T ⟶ S) :
    MarkedSSet.natural (pullback.snd p g)
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hp) ⟶
      MarkedSSet.natural (pullback.snd p' g)
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p' g) hp') where
  hom := pullback.lift (pullback.fst p g ≫ F) (pullback.snd p g)
    ((Category.assoc _ _ _).trans (hF.symm ▸ pullback.condition))
  map_mem {e} he :=
    isCartesianEdge_comp_pullbackLift hp hp' F hFc g _ (pullback.lift_fst _ _ _) e he

@[simp]
theorem MarkedSSet.naturalPullbackMap_hom {X Y S T : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
    (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p') (F : X ⟶ Y) (hF : F ≫ p' = p)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F))
    (g : T ⟶ S) :
    (MarkedSSet.naturalPullbackMap hp hp' F hF hFc g).hom =
      pullback.lift (pullback.fst p g ≫ F) (pullback.snd p g)
        ((Category.assoc _ _ _).trans (hF.symm ▸ pullback.condition)) := rfl

/-- The map of base changes covers `F` along the two total-space projections. -/
@[reassoc]
theorem MarkedSSet.naturalPullbackMap_comp_naturalBaseChangeMap {X Y S T : SSet.{u}}
    {p : X ⟶ S} {p' : Y ⟶ S}
    (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p') (F : X ⟶ Y) (hF : F ≫ p' = p)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F))
    (g : T ⟶ S) :
    MarkedSSet.naturalPullbackMap hp hp' F hF hFc g ≫
        MarkedSSet.naturalBaseChangeMap (IsPullback.of_hasPullback p' g) hp' =
      MarkedSSet.naturalBaseChangeMap (IsPullback.of_hasPullback p g) hp ≫
        MarkedSSet.naturalMap hp hp' F hFc :=
  MarkedSSet.hom_ext (by
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.naturalPullbackMap_hom,
      MarkedSSet.naturalBaseChangeMap_hom, MarkedSSet.naturalBaseChangeMap_hom,
      MarkedSSet.naturalMap_hom]
    exact pullback.lift_fst _ _ _)

/-! ### The cone-point fiber and the restriction over a left cone -/

section LeftConeComparison

variable {K Xb : SSet.{u}}

/-- **HTT Lemma 3.3.4.1 at the cone point.** For a Cartesian fibration `p : X̄ ⟶ K◁`, the
inclusion `X̄_v♮ ⊆ X̄♮` of the fiber over the cone point `v` is a Cartesian equivalence: the
inclusion of the cone point is left cofinal. -/
theorem MarkedSSet.absoluteCartesianEquivalences_leftConeFiberInclusion
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.naturalBaseChangeMap
        (IsPullback.of_hasPullback p (simplicialLeftConePoint.app K)) hp) :=
  MarkedSSet.absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal _ hp
    (isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point K))

/-- For a Cartesian fibration `p : X̄ ⟶ K◁` whose restriction `(X̄ ×_{K◁} K)♮ ⊆ X̄♮` is a
Cartesian equivalence (condition (3) of HTT Proposition 3.3.4.2, which holds whenever `p` is
classified by a colimit diagram in `Cat∞`), the isomorphism `X̄_v♮ ≅ (X̄ ×_{K◁} K)♮` in the
homotopy category of `Set⁺_Δ` given by the two inclusions into `X̄♮` (the comparison in the proof
of HTT Corollary 3.3.4.3). -/
noncomputable def leftConeApexBaseIso (p : Xb ⟶ simplicialLeftCone K)
    (hp : IsCartesianFibration p)
    (h : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.naturalBaseChangeMap
        (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp)) :
    (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (MarkedSSet.natural (pullback.snd p (simplicialLeftConePoint.app K))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)) ≅
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)) :=
  Localization.isoOfHom _ MarkedSSet.absoluteCartesianEquivalences _
      (MarkedSSet.absoluteCartesianEquivalences_leftConeFiberInclusion p hp) ≪≫
    (Localization.isoOfHom _ MarkedSSet.absoluteCartesianEquivalences _ h).symm

/-- The comparison `X̄_v♮ ≅ (X̄ ×_{K◁} K)♮` identifies the two inclusions into `X̄♮`. -/
@[reassoc (attr := simp)]
theorem leftConeApexBaseIso_hom_comp (p : Xb ⟶ simplicialLeftCone K)
    (hp : IsCartesianFibration p)
    (h : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.naturalBaseChangeMap
        (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp)) :
    (leftConeApexBaseIso p hp h).hom ≫
        (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
          (MarkedSSet.naturalBaseChangeMap
            (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp) =
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
        (MarkedSSet.naturalBaseChangeMap
          (IsPullback.of_hasPullback p (simplicialLeftConePoint.app K)) hp) := by
  simp only [leftConeApexBaseIso, Iso.trans_hom, Iso.symm_hom, Localization.isoOfHom_hom,
    Category.assoc, Localization.isoOfHom_inv_hom_id, Category.comp_id]

/-- **Naturality of the comparison over `K◁`.** For a map `F : X̄ ⟶ X̄'` of Cartesian fibrations
over `K◁` (a map over `K◁` taking Cartesian edges to Cartesian edges), the comparisons
`X̄_v♮ ≅ (X̄ ×_{K◁} K)♮` and `X̄'_v♮ ≅ (X̄' ×_{K◁} K)♮` commute with the maps induced by `F` on
the cone-point fibers and on the restrictions to `K`. -/
theorem leftConeApexBaseIso_naturality {Xb' : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (p' : Xb' ⟶ simplicialLeftCone K)
    (hp : IsCartesianFibration p) (hp' : IsCartesianFibration p')
    (h : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.naturalBaseChangeMap
        (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp))
    (h' : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.naturalBaseChangeMap
        (IsPullback.of_hasPullback p' (simplicialLeftConeDiagram.app K)) hp'))
    (F : Xb ⟶ Xb') (hF : F ≫ p' = p)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ Xb, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F)) :
    (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
        (MarkedSSet.naturalPullbackMap hp hp' F hF hFc (simplicialLeftConePoint.app K)) ≫
      (leftConeApexBaseIso p' hp' h').hom =
    (leftConeApexBaseIso p hp h).hom ≫
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
        (MarkedSSet.naturalPullbackMap hp hp' F hF hFc (simplicialLeftConeDiagram.app K)) := by
  have : IsIso ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
      (MarkedSSet.naturalBaseChangeMap
        (IsPullback.of_hasPullback p' (simplicialLeftConeDiagram.app K)) hp')) :=
    Localization.inverts _ _ _ h'
  apply (cancel_mono ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
    (MarkedSSet.naturalBaseChangeMap
      (IsPullback.of_hasPullback p' (simplicialLeftConeDiagram.app K)) hp'))).1
  rw [Category.assoc, leftConeApexBaseIso_hom_comp, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, MarkedSSet.naturalPullbackMap_comp_naturalBaseChangeMap,
    MarkedSSet.naturalPullbackMap_comp_naturalBaseChangeMap, Functor.map_comp, Functor.map_comp,
    leftConeApexBaseIso_hom_comp_assoc]

end LeftConeComparison

/-! ### HTT Corollary 3.3.4.3 -/

/-- The value at the cone point of a diagram `χ : (K◁)↑ ⟶ Cat∞ᵒᵖ`: for a colimit diagram
`p̄` in `Cat∞` this is the colimit `colim(p)` of its restriction. -/
noncomputable abbrev classifierLeftConeApex {K : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u}) : SmallQuasicategory.{u} :=
  ambientOppositeVertex ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app K) ≫ χ)

/-- The fiber of a Cartesian fibration over a vertex is a quasicategory. -/
theorem quasicategory_pullbackPoint {S E : SSet.{u}} (p : E ⟶ S) (hp : IsCartesianFibration p)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : (pullback p s).Quasicategory := by
  let : InnerFibration (pullback.snd p s) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp).1
  exact SSet.quasicategory_of_innerFibration (pullback.snd p s)

/-- A map `f : colim(p) ⟶ X̄_v` from the cone-point value of `χ` to the fiber over the cone
point of a Cartesian fibration `p : X̄ ⟶ K◁`, as a map of naturally marked simplicial sets
`colim(p)♮ ⟶ X̄_v♮` (both markings consist of the equivalences). -/
noncomputable def classifierLeftConeApexToFiber {K Xb : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K)) :
    CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ) ⟶
      MarkedSSet.natural (pullback.snd p (simplicialLeftConePoint.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp) :=
  { hom := show (CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ)).obj ⟶
        pullback p (simplicialLeftConePoint.app K) from f
    map_mem := fun {e} he ↦ by
      let : (classifierLeftConeApex χ).1.Quasicategory := (classifierLeftConeApex χ).2
      let : (pullback p (simplicialLeftConePoint.app K)).Quasicategory :=
        quasicategory_pullbackPoint p hp _
      have h1 := MarkedSSet.comp_mem_naturalOverPoint f he
      have hsnd_v : pullback.snd p (simplicialLeftConePoint.app K) =
          stdSimplex.isTerminalObj₀.from (pullback p (simplicialLeftConePoint.app K)) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      change IsCartesianEdge (stdSimplex.isTerminalObj₀.from _) (e ≫ f) at h1
      change IsCartesianEdge (pullback.snd p (simplicialLeftConePoint.app K)) (e ≫ f)
      rwa [hsnd_v] }

/-- A categorical equivalence `colim(p) ⟶ X̄_v` gives a Cartesian equivalence
`colim(p)♮ ⟶ X̄_v♮` of `Set⁺_Δ`. -/
theorem absoluteCartesianEquivalences_classifierLeftConeApexToFiber {K Xb : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K))
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    MarkedSSet.absoluteCartesianEquivalences (classifierLeftConeApexToFiber χ p hp f) := by
  let C := classifierLeftConeApex χ
  let : C.1.Quasicategory := C.2
  have hsv : IsCartesianFibration (pullback.snd p (simplicialLeftConePoint.app K)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp
  exact (MarkedSSet.absoluteCartesianEquivalences_naturalPoint_iff
    (MarkedSSet.isCartesianFibration_toPoint C.1) hsv
    (Over.homMk (classifierLeftConeApexToFiber χ p hp f)
      (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))).2 hf

/-- **HTT Corollary 3.3.4.3, the canonical isomorphism.** Let `q : X ⟶ K` be a Cartesian
fibration and let `χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` be a colimit diagram in `Cat∞` (a limit diagram in
`Cat∞ᵒᵖ`). The data of the printed proof are a Cartesian fibration `p : X̄ ⟶ K◁` classified
by `χ`, a categorical equivalence `f : colim(p) ⟶ X̄_v` onto the fiber over the cone point,
and a Cartesian equivalence `m : X♮ ⟶ (X̄ ×_{K◁} K)♮` (one over `K` exists when the restriction
of `χ` to `K↑` classifies `q`, `exists_classifiedColimitApexIso_data`). The resulting
isomorphism `colim(p)♮ ≅ X♮` in the homotopy category of `Set⁺_Δ` is `f`, followed by the
comparison `X̄_v♮ ≅ (X̄ ×_{K◁} K)♮` of the inclusions into `X̄♮` (`leftConeApexBaseIso`,
Lemma 3.3.4.1 and Proposition 3.3.4.2), followed by the inverse of `m`. -/
noncomputable def classifiedColimitApexIso {K X Xb : SSet.{u}} {q : X ⟶ K}
    (hq : IsCartesianFibration q)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (p : Xb ⟶ simplicialLeftCone K) (hp : ClassifiesCartesianFibration p χ)
    (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K))
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (m : MarkedSSet.natural q hq ⟶
      MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp.1))
    (hm : MarkedSSet.absoluteCartesianEquivalences m) :
    (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ)) ≅
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (MarkedSSet.natural q hq) :=
  Localization.isoOfHom _ MarkedSSet.absoluteCartesianEquivalences _
      (absoluteCartesianEquivalences_classifierLeftConeApexToFiber χ p hp.1 f hf) ≪≫
    leftConeApexBaseIso p hp.1
      ((classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction
        p hp.1 χ hp).1 hχ) ≪≫
    (Localization.isoOfHom _ MarkedSSet.absoluteCartesianEquivalences m hm).symm

/-- **The cospan of HTT Corollary 3.3.4.3.** The isomorphism `classifiedColimitApexIso`
identifies the two legs `colim(p)♮ ≃ X̄_v♮ ⊆ X̄♮` and `X♮ ≃ (X̄ ×_{K◁} K)♮ ⊆ X̄♮` of the printed
proof, which are Cartesian equivalences into `X̄♮`. -/
@[reassoc]
theorem classifiedColimitApexIso_hom_comp {K X Xb : SSet.{u}} {q : X ⟶ K}
    (hq : IsCartesianFibration q)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (p : Xb ⟶ simplicialLeftCone K) (hp : ClassifiesCartesianFibration p χ)
    (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K))
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (m : MarkedSSet.natural q hq ⟶
      MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp.1))
    (hm : MarkedSSet.absoluteCartesianEquivalences m) :
    (classifiedColimitApexIso hq χ hχ p hp f hf m hm).hom ≫
        (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
          (m ≫ MarkedSSet.naturalBaseChangeMap
            (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app K)) hp.1) =
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map
        (classifierLeftConeApexToFiber χ p hp.1 f ≫ MarkedSSet.naturalBaseChangeMap
          (IsPullback.of_hasPullback p (simplicialLeftConePoint.app K)) hp.1) := by
  simp only [classifiedColimitApexIso, Iso.trans_hom, Iso.symm_hom, Localization.isoOfHom_hom,
    Functor.map_comp, Category.assoc, Localization.isoOfHom_inv_hom_id_assoc,
    leftConeApexBaseIso_hom_comp]

/-- **Naturality of HTT Corollary 3.3.4.3 in the classified fibration.** For a map
`g : X♮ ⟶ X'♮` (for instance a map of Cartesian fibrations over `K`) compatible with the
comparisons `m` and `m'` into `(X̄ ×_{K◁} K)♮`, the isomorphisms `colim(p)♮ ≅ X♮` and
`colim(p)♮ ≅ X'♮` commute with `g`. -/
theorem classifiedColimitApexIso_naturality {K X X' Xb : SSet.{u}} {q : X ⟶ K} {q' : X' ⟶ K}
    (hq : IsCartesianFibration q) (hq' : IsCartesianFibration q')
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (p : Xb ⟶ simplicialLeftCone K) (hp : ClassifiesCartesianFibration p χ)
    (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K))
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    {m : MarkedSSet.natural q hq ⟶
      MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp.1)}
    {m' : MarkedSSet.natural q' hq' ⟶
      MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp.1)}
    (hm : MarkedSSet.absoluteCartesianEquivalences m)
    (hm' : MarkedSSet.absoluteCartesianEquivalences m')
    (g : MarkedSSet.natural q hq ⟶ MarkedSSet.natural q' hq') (hg : g ≫ m' = m) :
    (classifiedColimitApexIso hq χ hχ p hp f hf m hm).hom ≫
        (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map g =
      (classifiedColimitApexIso hq' χ hχ p hp f hf m' hm').hom := by
  have : IsIso ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map m') :=
    Localization.inverts _ _ _ hm'
  apply (cancel_mono ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map m')).1
  simp only [classifiedColimitApexIso, Iso.trans_hom, Iso.symm_hom, Localization.isoOfHom_hom,
    Category.assoc, Localization.isoOfHom_inv_hom_id, Category.comp_id]
  rw [← Functor.map_comp, hg, Localization.isoOfHom_inv_hom_id, Category.comp_id]

/-- **Naturality of HTT Corollary 3.3.4.3 in the classified fibration over `K◁`.** The
isomorphism `colim(p)♮ ≅ X♮` does not depend on the choice of the Cartesian fibration
`X̄ ⟶ K◁` classified by `χ`, along maps: for a map `F : X̄ ⟶ X̄'` of Cartesian fibrations over
`K◁` carrying the comparison data `(f, m)` for `X̄` to the data `(f', m')` for `X̄'`, the two
isomorphisms agree. -/
theorem classifiedColimitApexIso_eq_of_map {K X Xb Xb' : SSet.{u}} {q : X ⟶ K}
    (hq : IsCartesianFibration q)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (p : Xb ⟶ simplicialLeftCone K) (hp : ClassifiesCartesianFibration p χ)
    (p' : Xb' ⟶ simplicialLeftCone K) (hp' : ClassifiesCartesianFibration p' χ)
    (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K))
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (f' : (classifierLeftConeApex χ).1 ⟶ pullback p' (simplicialLeftConePoint.app K))
    (hf' : SimplicialMap.IsCategoricalEquivalence f')
    (m : MarkedSSet.natural q hq ⟶
      MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp.1))
    (hm : MarkedSSet.absoluteCartesianEquivalences m)
    (m' : MarkedSSet.natural q hq ⟶
      MarkedSSet.natural (pullback.snd p' (simplicialLeftConeDiagram.app K))
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp'.1))
    (hm' : MarkedSSet.absoluteCartesianEquivalences m')
    (F : Xb ⟶ Xb') (hF : F ≫ p' = p)
    (hFc : ∀ e : (Δ[1] : SSet.{u}) ⟶ Xb, IsCartesianEdge p e → IsCartesianEdge p' (e ≫ F))
    (hff' : classifierLeftConeApexToFiber χ p hp.1 f ≫
        MarkedSSet.naturalPullbackMap hp.1 hp'.1 F hF hFc (simplicialLeftConePoint.app K) =
      classifierLeftConeApexToFiber χ p' hp'.1 f')
    (hmm' : m ≫
        MarkedSSet.naturalPullbackMap hp.1 hp'.1 F hF hFc (simplicialLeftConeDiagram.app K) =
      m') :
    classifiedColimitApexIso hq χ hχ p hp f hf m hm =
      classifiedColimitApexIso hq χ hχ p' hp' f' hf' m' hm' := by
  have : IsIso ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map m') :=
    Localization.inverts _ _ _ hm'
  have hnat := leftConeApexBaseIso_naturality p p' hp.1 hp'.1
    ((classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction
      p hp.1 χ hp).1 hχ)
    ((classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction
      p' hp'.1 χ hp').1 hχ) F hF hFc
  ext
  apply (cancel_mono ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).map m')).1
  simp only [classifiedColimitApexIso, Iso.trans_hom, Iso.symm_hom, Localization.isoOfHom_hom,
    Category.assoc, Localization.isoOfHom_inv_hom_id, Category.comp_id]
  rw [← hff', ← hmm', Functor.map_comp, Functor.map_comp, Localization.isoOfHom_inv_hom_id_assoc,
    Category.assoc, hnat]

/-- The data of the printed proof of HTT Corollary 3.3.4.3 exist: for `q : X ⟶ K` classified
by `χ₀` and a colimit `χ` of `χ₀`, there are a small Cartesian fibration `p : X̄ ⟶ K◁`
classified by `χ` (`exists_small_classifiesCartesianFibration`), a categorical equivalence
`colim(p) ⟶ X̄_v`, and a Cartesian equivalence `X♮ ⟶ (X̄ ×_{K◁} K)♮` over `K` (`X` and
`X̄ ×_{K◁} K` are both classified by `χ₀`, `CartesianFibrationsEquivalent.of_uliftFunctor_map`). -/
theorem exists_classifiedColimitApexIso_data {K X : SSet.{u}} {q : X ⟶ K}
    {χ₀ : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ ambientOppositeCatInfinity.{u}}
    (hq : ClassifiesCartesianFibration q χ₀)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hres : AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K) ≫ χ) χ₀) :
    ∃ (Xb : SSet.{u}) (p : Xb ⟶ simplicialLeftCone K) (hp : ClassifiesCartesianFibration p χ)
      (f : (classifierLeftConeApex χ).1 ⟶ pullback p (simplicialLeftConePoint.app K))
      (_ : SimplicialMap.IsCategoricalEquivalence f)
      (m : MarkedSSetOver.mk (MarkedSSet.natural q hq.1) q ⟶
        MarkedSSetOver.mk (MarkedSSet.natural (pullback.snd p (simplicialLeftConeDiagram.app K))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp.1))
          (pullback.snd p (simplicialLeftConeDiagram.app K))),
      MarkedSSet.IsCartesianEquivalence m := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ι := simplicialLeftConeDiagram.app K
  -- `p̄` classifies a Cartesian fibration `X̄ ⟶ K◁`.
  obtain ⟨Xb, p, hp⟩ := exists_small_classifiesCartesianFibration χ
  have hpbK := IsPullback.of_hasPullback p ι
  -- `X` and `X̄ ×_{K◁} K` are both classified by `χ₀`, hence equivalent over `K`.
  have hq' : ClassifiesCartesianFibration (pullback.snd p ι) χ₀ :=
    (hp.of_isPullback hpbK).of_areHomotopic hres
  have hsnd : IsCartesianFibration (pullback.snd ambientUniversalProjection.{u}.hom χ₀) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ χ₀)
      isCartesianFibration_ambientUniversalProjection
  have hEqL : CartesianFibrationsEquivalent (L.map q) (L.map (pullback.snd p ι)) :=
    CartesianFibrationsEquivalent.trans hq.2
      (CartesianFibrationsEquivalent.symm (isCartesianFibration_uliftFunctor_map hq'.1) hsnd hq'.2)
  obtain ⟨h, hh, hhcart, hhcat⟩ := CartesianFibrationsEquivalent.of_uliftFunctor_map hEqL
  let m := (MarkedSSet.naturalOverHomEquiv hq.1 hq'.1).symm ⟨Over.homMk h hh, hhcart⟩
  have hm : MarkedSSet.IsCartesianEquivalence m :=
    ((cartesianFibrationEquivalence_tfae hq.1 hq'.1 h hh hhcart).out 1 3).1 hhcat
  -- The cone-point value is equivalent to the fiber `X̄_v`.
  obtain ⟨f, hf⟩ := hp.exists_fiber_equivalence_vertex (simplicialLeftConePoint.app K)
  exact ⟨Xb, p, hp, f, hf, m, hm⟩

/-- **HTT Corollary 3.3.4.3, the printed proof.** Let `q : X ⟶ K` be a Cartesian fibration
classified by `χ₀ : K↑ ⟶ Cat∞ᵒᵖ` (a diagram `p : Kᵒᵖ ⟶ Cat∞`), and let
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` be a colimit of `p` in `Cat∞` (a limit diagram in `Cat∞ᵒᵖ` whose
restriction to `K↑` is homotopic to `χ₀`). Then the naturally marked cone-point value
`colim(p)♮` and `X♮` both map by Cartesian equivalences of `Set⁺_Δ` to a common object, namely
`X̄♮` for a Cartesian fibration `X̄ ⟶ K◁` classified by `χ`: the maps are
`colim(p)♮ ≃ X̄_v♮ ⊆ X̄♮` (Lemma 3.3.4.1) and `X♮ ≃ (X̄ ×_{K◁} K)♮ ⊆ X̄♮`
(Proposition 3.3.4.2). The explicit cospan and the isomorphism it induces are
`classifiedColimitApexIso` and `classifiedColimitApexIso_hom_comp`. -/
theorem exists_cospan_classifiedColimitApex {K X : SSet.{u}} {q : X ⟶ K}
    {χ₀ : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ ambientOppositeCatInfinity.{u}}
    (hq : ClassifiesCartesianFibration q χ₀)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (hres : AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K) ≫ χ) χ₀) :
    ∃ (Y : MarkedSSet.{u})
      (a : CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ) ⟶ Y)
      (b : MarkedSSet.natural q hq.1 ⟶ Y),
      MarkedSSet.absoluteCartesianEquivalences a ∧ MarkedSSet.absoluteCartesianEquivalences b := by
  obtain ⟨Xb, p, hp, f, hf, m, hm⟩ := exists_classifiedColimitApexIso_data hq χ hres
  let W := MarkedSSet.absoluteCartesianEquivalences.{u}
  exact ⟨MarkedSSet.natural p hp.1,
    classifierLeftConeApexToFiber χ p hp.1 f ≫ MarkedSSet.naturalBaseChangeMap _ hp.1,
    m.left ≫ MarkedSSet.naturalBaseChangeMap _ hp.1,
    W.comp_mem _ _ (absoluteCartesianEquivalences_classifierLeftConeApexToFiber χ p hp.1 f hf)
      (MarkedSSet.absoluteCartesianEquivalences_leftConeFiberInclusion p hp.1),
    W.comp_mem _ _ (MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence hm)
      ((classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction
        p hp.1 χ hp).1 hχ)⟩

/-- **HTT Corollary 3.3.4.3.** Let `p : Kᵒᵖ ⟶ Cat∞` be a diagram, given as
`χ₀ : K↑ ⟶ Cat∞ᵒᵖ`, classifying a Cartesian fibration `q : X ⟶ K`, and let
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` be a colimit of `p` (a limit diagram in `Cat∞ᵒᵖ` restricting to `χ₀`
up to homotopy). Then `colim(p) ≃ X♮` in the homotopy category: the naturally marked
cone-point value `colim(p)♮` and `X♮` are isomorphic in the localization of `Set⁺_Δ` at the
Cartesian equivalences over the point, which is the homotopy category `hCat∞`. The isomorphism
is `classifiedColimitApexIso` for the data of `exists_classifiedColimitApexIso_data`. -/
theorem nonempty_iso_classifiedColimitApex {K X : SSet.{u}} {q : X ⟶ K}
    {χ₀ : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ ambientOppositeCatInfinity.{u}}
    (hq : ClassifiesCartesianFibration q χ₀)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u})
    (hχ : ClassifierLeftConeIsLimit χ)
    (hres : AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K) ≫ χ) χ₀) :
    Nonempty ((MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (CatInfinityMarkedModel.markedValue (classifierLeftConeApex χ)) ≅
      (MorphismProperty.Q MarkedSSet.absoluteCartesianEquivalences.{u}).obj
        (MarkedSSet.natural q hq.1)) := by
  obtain ⟨Xb, p, hp, f, hf, m, hm⟩ := exists_classifiedColimitApexIso_data hq χ hres
  exact ⟨classifiedColimitApexIso hq.1 χ hχ p hp f hf m.left
    (MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence hm)⟩

end HigherToposTheory
