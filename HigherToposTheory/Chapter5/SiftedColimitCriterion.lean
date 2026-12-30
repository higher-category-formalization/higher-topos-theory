module

public import HigherToposTheory.Chapter5.SiftedCocompletion
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import all HigherToposTheory.Chapter5.PresheafSimplicialResolution
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Filtered colimits and geometric realizations detect sifted colimits

[HTT Corollary 5.5.8.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=529), April 2017,
printed p. 511: a functor on an ∞-category with small colimits preserves small sifted colimits if
and only if it preserves small filtered colimits and geometric realizations
(`preservesSmallSiftedColimits_iff`).

As in HTT, a small sifted diagram `q : I ⟶ C` is written as a composite `I ⟶ P_Σ(J) ⟶ C`, where `J`
is a small ∞-category with finite coproducts and the second functor `g` preserves filtered colimits
and geometric realizations. For a functor `f` on `C` which preserves such colimits, HTT Proposition
5.5.8.15 (2) applies to `g` and to `g ≫ f`. We do not need that `g` preserves all small colimits.

For `J` we take a small model of the full subcategory of the presheaves on `I` whose objects are the
iterated finite coproducts of representable presheaves
(`SiftedColimitCriterion.exists_small_admitsFiniteCoproducts`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet

universe u v

namespace HigherToposTheory.SiftedColimitCriterion

/-- Iterated finite coproducts of the elements of `V`. -/
private inductive CoproductTree (V : Type u) : Type u where
  | leaf (v : V) : CoproductTree V
  | node (n : ℕ) (t : Fin n → CoproductTree V) : CoproductTree V

end HigherToposTheory.SiftedColimitCriterion

open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

noncomputable section

open IndAmbient ProductPreservingLocalization

set_option backward.isDefEq.respectTransparency false

namespace SiftedColimitCriterion

/-! ### A small ∞-category with finite coproducts -/

/-- The shapes of finite coproducts, indexed by the finite ordinals. -/
private abbrev Fam (n : ℕ) : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} (Fin n)))

/-- The vertex of the nerve of a set given by an element. -/
private abbrev pt {T : Type v} (t : T) : (nerve (Discrete T)) _⦋0⦌ :=
  (Functor.const _).obj ⟨t⟩

variable (I : SSet.{u})

private theorem exists_coproduct {n : ℕ} (x : Fin n → (printedPresheaves I) _⦋0⦌) :
    ∃ q : simplicialRightCone (Fam n) ⟶ printedPresheaves I,
      simplicialRightConeDiagram.app _ ≫ q = discreteDiagram (fun i ↦ x i.down) ∧
        IsColimitDiagram q :=
  have : FunctorToTypes.Small.{u} (Fam.{u} n) :=
    @small_nerve_of_thin (Discrete (ULift.{u + 1} (Fin n))) _ _ (Countable.toSmall _)
  admitsSmallColimits (C := I) (K := Fam n) _

/-- The presheaf given by an iterated finite coproduct of representable presheaves. -/
private def CoproductTree.eval (t : CoproductTree (I _⦋0⦌)) : (printedPresheaves I) _⦋0⦌ :=
  t.rec (fun v ↦ (printedYonedaEmbedding I).app (op ⦋0⦌) (ULift.up v))
    fun _ _ x ↦ colimitConeApex (exists_coproduct I x).choose

/-- The iterated finite coproducts of representable presheaves. -/
private def finiteCoproductObjects : ObjectProperty (printedPresheaves I).HomotopyCategory :=
  fun x ↦ HomotopyCategory.objEquiv x ∈ Set.range (CoproductTree.eval I)

private abbrev Y : SSet.{u + 1} := fullSubcategory (printedPresheaves I) (finiteCoproductObjects I)

private theorem isEssentiallySmall_Y : IsEssentiallySmallQuasicategory.{u} (Y I) := by
  let : (printedPresheaves I).Quasicategory := quasicategory_ihom _ _
  exact (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall _).1
    (locallySmall_printedPresheaves I) (Set.range (CoproductTree.eval I)) inferInstance

private def famShapes : ObjectProperty SSet.{u + 1} := fun K ↦ ∃ n, K = Fam n

private theorem admitsColimits_Y : AdmitsColimitsIndexedBy famShapes.{u} (Y I) := by
  rintro _ ⟨n, rfl⟩ d
  let i := (fullSubcategory (printedPresheaves I) (finiteCoproductObjects I)).ι
  have hd (k : Fin n) : ∃ t : CoproductTree (I _⦋0⦌),
      t.eval I = (d.app (op ⦋0⦌) (pt (ULift.up k))).val :=
    (mem_fullSubcategory_obj_zero (finiteCoproductObjects I) _).1
      (d.app (op ⦋0⦌) (pt (ULift.up k))).property
  choose t ht using hd
  have hq := (exists_coproduct I fun i ↦ (t i).eval I).choose_spec
  have hb : simplicialRightConeDiagram.app _ ≫ (exists_coproduct I fun i ↦ (t i).eval I).choose =
      d ≫ i := by
    refine hq.1.trans ((isConstant_nerve_discrete _).hom_ext fun y ↦ ?_)
    obtain ⟨⟨k⟩, rfl⟩ : ∃ a, pt a = y := ⟨_, point_eq y⟩
    exact (discreteDiagram_app_zero _ _).trans (ht k)
  obtain ⟨q, hqi, hqc⟩ := hq.2.exists_lift_fullSubcategory (Q := finiteCoproductObjects I)
    (fun k ↦ by
      rw [hb]
      exact (mem_fullSubcategory_obj_zero (finiteCoproductObjects I) _).1
        (d.app (op ⦋0⦌) k).property)
    ⟨.node n t, rfl⟩
  refine ⟨q, ?_, hqc⟩
  apply (cancel_mono i).1
  rw [Category.assoc, hqi, hb]

/-- An ∞-category has finite coproducts when its universe lift has them. -/
private theorem admitsKappaSmallCoproducts_of_lift {J : SSet.{u}} [J.Quasicategory]
    (h : AdmitsColimitsIndexedBy famShapes.{u} (lift.{u, u + 1}.obj J)) :
    AdmitsKappaSmallCoproducts J Cardinal.aleph0.{u} := by
  intro A hA X
  have : Finite A := (hasCardinalLT_aleph0_iff A).1 hA
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin A
  let L := lift.{u, u + 1}
  let : (L.obj J).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff J).2 inferInstance
  let w : ULift.{u + 1} (Fin n) ≃ (L.obj (nerve (Discrete A))) _⦋0⦌ :=
    { toFun := fun k ↦ ULift.up (pt (a.symm k.down))
      invFun := fun v ↦ ULift.up (a (v.down.obj 0).as)
      left_inv := fun k ↦ ULift.down_injective (a.apply_symm_apply _)
      right_inv := fun v ↦ by
        refine congrArg ULift.up ?_
        change pt (a.symm (a (v.down.obj 0).as)) = v.down
        rw [Equiv.symm_apply_apply]
        exact point_eq v.down }
  let e := discreteIso (isConstant_nerve_discrete A).lift w
  obtain ⟨c, hc, hcol⟩ := h ⟨n, rfl⟩ (e.hom ≫ L.map (discreteDiagram X))
  let c' := simplicialRightConeFunctor.map e.inv ≫ c
  have hc'col : IsColimitDiagram c' :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) c).1 hcol
  have hn : simplicialRightConeDiagram.app (L.obj (nerve (Discrete A))) ≫
      simplicialRightConeFunctor.map e.inv = e.inv ≫ simplicialRightConeDiagram.app _ :=
    (simplicialRightConeDiagram.naturality e.inv).symm
  have hc' : simplicialRightConeDiagram.app _ ≫ c' = L.map (discreteDiagram X) := by
    refine ((reassoc_of% hn) c).trans ?_
    refine (congrArg (e.inv ≫ ·) hc).trans ?_
    exact Iso.inv_hom_id_assoc _ _
  let d := descendCone.{u, u + 1} c'
  have hd : simplicialRightConeDiagram.app _ ≫ d = discreteDiagram X := by
    apply (LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}).map_injective
    refine (liftCone_diagram.{u, u + 1} d).symm.trans ?_
    rw [liftCone_descendCone]
    exact hc'
  have hdcol : IsColimitDiagram d := (isColimitDiagram_liftCone_iff.{u, u + 1} d).1 (by
    rwa [liftCone_descendCone])
  refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨d, hd⟩, ?_⟩
  refine (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_
  rwa [Equiv.apply_symm_apply]

/-- Every small simplicial set maps to a small ∞-category `J` with finite coproducts, in such a
way that its Yoneda embedding extends to `J` up to homotopy. One can take for `J` a small model of
the full subcategory of the presheaves on the iterated finite coproducts of representable
presheaves. -/
theorem exists_small_admitsFiniteCoproducts : ∃ (J : SSet.{u}) (_ : J.Quasicategory)
    (k : (SSet.uliftFunctor.{u + 1, u}).obj I ⟶ (SSet.uliftFunctor.{u + 1, u}).obj J)
    (l : (SSet.uliftFunctor.{u + 1, u}).obj J ⟶ printedPresheaves I),
      AdmitsKappaSmallCoproducts J Cardinal.aleph0.{u} ∧
        AreHomotopic (k ≫ l) (printedYonedaEmbedding I) := by
  let : (printedPresheaves I).Quasicategory := quasicategory_ihom _ _
  let : (Y I).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory (printedPresheaves I) (finiteCoproductObjects I)).ι
  obtain ⟨J', hs, _, φ, hφ⟩ := isEssentiallySmall_Y I
  let J : SSet.{u} := FunctorToTypes.shrink.{u} J'
  let s := shrinkLiftIso.{u, u + 1} J'
  let : (lift.{u, u + 1}.obj J).Quasicategory :=
    SplitUniverseQuillen.quasicategory_of_iso s inferInstance
  let : J.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff J).1 inferInstance
  let e := s.hom ≫ φ
  have he : categoricalEquivalences e :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hφ
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hr := (categoricalEquivalences_iff_exists_inverse r).2 ⟨e, hr₂, hr₁⟩
  let y : (SSet.uliftFunctor.{u + 1, u}).obj I ⟶ Y I := Subcomplex.lift (printedYonedaEmbedding I)
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ ⟨.leaf v.down, rfl⟩)
  refine ⟨J, inferInstance, y ≫ r, e ≫ i,
    admitsKappaSmallCoproducts_of_lift ((admitsColimits_Y I).of_categoricalEquivalences hr), ?_⟩
  have h := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₂).comp_right i).comp_left y
  rwa [Category.id_comp, Subcomplex.lift_ι, Category.assoc, ← Category.assoc] at h

end SiftedColimitCriterion

/-- **HTT Corollary 5.5.8.17.** Let `C` be an ∞-category with small colimits. A functor `f : C ⟶ D`
preserves small sifted colimits if and only if it preserves small filtered colimits and geometric
realizations. The target `D` need not have any colimits. -/
theorem preservesSmallSiftedColimits_iff {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) (f : C ⟶ D) :
    PreservesColimitsIndexedBy smallSiftedShapes.{u} f ↔
      PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} f := by
  refine ⟨fun h K hK ↦ h (filteredOrRealizationShapes_le K hK), fun h K hK q hq ↦ ?_⟩
  have := hK.1
  let I : SSet.{u} := FunctorToTypes.shrink.{u} K
  let s := shrinkLiftIso.{u, u + 1} K
  -- The base of `q` extends to the presheaves on `I`.
  obtain ⟨F, -, hF⟩ := (isFreeCocompletion_printedYonedaEmbedding I).exists_extension hC
    (g := s.hom ≫ simplicialRightConeDiagram.app K ≫ q) (fun _ _ h ↦ h.elim)
  obtain ⟨J, _, k, l, hJ, hkl⟩ := SiftedColimitCriterion.exists_small_admitsFiniteCoproducts I
  let P := productPreservingPresheaves J
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  -- The restriction of `F` to `J` extends to `P_Σ(J)`.
  obtain ⟨g, hg, hgF⟩ := (isGeneratedCocompletion_productPreservingYoneda hJ le_rfl
    filteredOrRealizationShapes_le).exists_extension
      (fun K hK ↦ hC (filteredOrRealizationShapes_le K hK).1) (l ≫ F)
  have hgf : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} (g ≫ f) := hg.comp h
  -- The diagram `K ⟶ P_Σ(J)` has a colimit, which `g` and `g ≫ f` preserve.
  obtain ⟨t, ht, htc⟩ := admitsColimitsIndexedBy_productPreservingPresheaves (C := J) hK
    (s.inv ≫ k ≫ productPreservingYoneda J)
  have h₁ := preservesSmallSiftedColimits_of_filtered_of_realization hJ hg hK t htc
  have h₂ := preservesSmallSiftedColimits_of_filtered_of_realization hJ hgf hK t htc
  refine (h₁.comp_iff_of_areHomotopic_base hq ?_ f).1 (by rwa [Category.assoc])
  rw [← Category.assoc, ht]
  have h₃ := hkl.comp_right F
  rw [Category.assoc] at h₃
  have h₄ := (((hgF.comp_left k).trans h₃).trans hF).comp_left s.inv
  rw [Iso.inv_hom_id_assoc] at h₄
  simpa only [Category.assoc] using h₄

end

end HigherToposTheory
